#!/usr/bin/env python3
"""
CouchPad: use your phone as a keyboard and trackpad for your Mac.

    python3 couchpad.py

A QR code opens on the Mac's screen. Scan it with a phone on the same Wi-Fi.
Needs nothing installed beyond Python 3. Press Ctrl+C to stop.
To update: on the phone, tap Options, then Update CouchPad.

Options:
    --port 8765     use another port
    --no-browser    don't open the QR page (the link is still printed)
    --new-code      forget paired phones and make a new pairing code
    --self-test     check that this file can start, then quit
    --dry-run       print events instead of sending them (works on any OS)
"""

import argparse
import asyncio
import base64
import ctypes
import ctypes.util
import hashlib
import hmac
import ipaddress
import json
import os
import secrets
import socket
import struct
import subprocess
import sys
import time

CONFIG = os.path.expanduser("~/.couchpad.json")
UPDATE_URL = "https://api.github.com/repos/robertsdkyle/couchpad/contents/couchpad.py"

# ---------------------------------------------------------------- key tables

# US layout key positions. Plain typing also carries the exact character, so
# text comes out right on other layouts. Only shortcuts depend on this table.
CHAR_KEYS = {
    "a": 0, "s": 1, "d": 2, "f": 3, "h": 4, "g": 5, "z": 6, "x": 7, "c": 8,
    "v": 9, "b": 11, "q": 12, "w": 13, "e": 14, "r": 15, "y": 16, "t": 17,
    "1": 18, "2": 19, "3": 20, "4": 21, "6": 22, "5": 23, "=": 24, "9": 25,
    "7": 26, "-": 27, "8": 28, "0": 29, "]": 30, "o": 31, "u": 32, "[": 33,
    "i": 34, "p": 35, "l": 37, "j": 38, "'": 39, "k": 40, ";": 41, "\\": 42,
    ",": 43, "/": 44, "n": 45, "m": 46, ".": 47, " ": 49, "`": 50,
}
SHIFTED = dict(zip('!@#$%^&*()_+{}|:"<>?~', "1234567890-=[]\\;',./`"))
NAMED_KEYS = {
    "return": 36, "tab": 48, "space": 49, "backspace": 51, "esc": 53,
    "left": 123, "right": 124, "down": 125, "up": 126,
}
ARROWS = {123, 124, 125, 126}
MODS = {  # name: (key code, event flag)
    "ctrl": (59, 0x40000), "alt": (58, 0x80000),
    "shift": (56, 0x20000), "cmd": (55, 0x100000), "fn": (63, 0x800000),
}
DOCK = {  # names the Dock listens for
    "mission": "com.apple.expose.awake",
    "expose": "com.apple.expose.front.awake",
    "desktop": "com.apple.showdesktop.awake",
    "apps": "com.apple.launchpad.toggle",
}
SHORTCUTS = {  # gestures that match a standard Mac shortcut
    "spaceleft": ("left", ["ctrl"]), "spaceright": ("right", ["ctrl"]),
    "notify": ("n", ["fn"]), "lookup": ("d", ["ctrl", "cmd"]),
}
HOTKEY_IDS = {"spaceleft": 79, "spaceright": 81, "lookup": 70, "notify": 163}
PHASES = {"began": 1, "changed": 2, "ended": 4}


def find_key(ch):
    """Return (key code, needs shift) for a character, or (None, False)."""
    if ch in CHAR_KEYS:
        return CHAR_KEYS[ch], False
    if ch in SHIFTED:
        return CHAR_KEYS[SHIFTED[ch]], True
    if ch.isascii() and ch.isupper():
        return CHAR_KEYS[ch.lower()], True
    return None, False


def clusters(text):
    """Split text so joined emoji and accents are typed as one piece."""
    out = []
    for ch in text:
        joins = ch in "\u200d\ufe0f\u20e3" or "\u0300" <= ch <= "\u036f" \
            or "\U0001f3fb" <= ch <= "\U0001f3ff"
        if out and (joins or out[-1].endswith("\u200d")):
            out[-1] += ch
        else:
            out.append(ch)
    return out


# ------------------------------------------------------------- input backends

class DryRun:
    """Prints events. For testing without a Mac."""
    def trusted(self, prompt=False):
        return True

    def key(self, code, down, flags=0, text=None):
        if down:
            print("KEY", code, hex(flags), repr(text), flush=True)

    def move(self, dx, dy, held):
        print("MOVE", round(dx, 1), round(dy, 1), held or "-", flush=True)

    def button(self, which, down, count):
        print("BUTTON", which, "down" if down else "up", count, flush=True)

    def scroll(self, dx, dy):
        print("SCROLL", dx, dy, flush=True)

    def gesture(self, kind, value=0.0, phase=None):
        print("GESTURE", kind, round(value, 3), phase, flush=True)

    def dock(self, action):
        print("DOCK", action, flush=True)

    def hotkey(self, action):
        return None

    def desktops(self):
        return None


class CGPoint(ctypes.Structure):
    _fields_ = [("x", ctypes.c_double), ("y", ctypes.c_double)]


class CGRect(ctypes.Structure):
    _fields_ = [("x", ctypes.c_double), ("y", ctypes.c_double),
                ("w", ctypes.c_double), ("h", ctypes.c_double)]


class MacInput:
    """Sends real keyboard and mouse events through macOS Core Graphics."""

    def __init__(self):
        fw = "/System/Library/Frameworks/%s.framework/%s"
        self.ax = ctypes.CDLL(fw % (("ApplicationServices",) * 2))
        self.cf = ctypes.CDLL(fw % (("CoreFoundation",) * 2))
        self.cg = ctypes.CDLL(fw % (("CoreGraphics",) * 2))
        ptr, u16, u32, i32 = (ctypes.c_void_p, ctypes.c_uint16,
                              ctypes.c_uint32, ctypes.c_int32)
        i64, u64, dbl, flag = (ctypes.c_int64, ctypes.c_uint64,
                               ctypes.c_double, ctypes.c_bool)

        def sig(lib, name, result, *args):
            fn = getattr(lib, name)
            fn.restype, fn.argtypes = result, list(args)

        cg = self.cg
        sig(cg, "CGEventSourceCreate", ptr, i32)
        sig(cg, "CGEventSourceSetLocalEventsSuppressionInterval", None, ptr, dbl)
        sig(cg, "CGEventCreate", ptr, ptr)
        sig(cg, "CGEventGetLocation", CGPoint, ptr)
        sig(cg, "CGEventCreateKeyboardEvent", ptr, ptr, u16, flag)
        sig(cg, "CGEventKeyboardSetUnicodeString", None, ptr, ctypes.c_ulong,
            ctypes.POINTER(u16))
        sig(cg, "CGEventCreateMouseEvent", ptr, ptr, u32, CGPoint, u32)
        sig(cg, "CGEventCreateScrollWheelEvent2", ptr, ptr, u32, u32, i32, i32, i32)
        sig(cg, "CGEventSetFlags", None, ptr, u64)
        sig(cg, "CGEventSetIntegerValueField", None, ptr, u32, i64)
        sig(cg, "CGEventSetDoubleValueField", None, ptr, u32, dbl)
        sig(cg, "CGEventSetType", None, ptr, u32)
        sig(cg, "CGEventPost", None, u32, ptr)
        sig(cg, "CGGetActiveDisplayList", i32, u32, ctypes.POINTER(u32),
            ctypes.POINTER(u32))
        sig(cg, "CGDisplayBounds", CGRect, u32)
        sig(self.cf, "CFRelease", None, ptr)
        sig(self.cf, "CFDictionaryCreate", ptr, ptr, ctypes.POINTER(ptr),
            ctypes.POINTER(ptr), ctypes.c_long, ptr, ptr)
        sig(self.cf, "CFStringCreateWithCString", ptr, ptr, ctypes.c_char_p, u32)
        sig(self.ax, "AXIsProcessTrusted", flag)
        sig(self.ax, "AXIsProcessTrustedWithOptions", flag, ptr)

        self.src = cg.CGEventSourceCreate(1)
        if self.src:
            # Don't freeze the real mouse for a moment after each event.
            cg.CGEventSourceSetLocalEventsSuppressionInterval(self.src, 0.0)

    def trusted(self, prompt=False):
        """Is this app allowed to control the Mac? Optionally ask."""
        if prompt:
            try:
                ptr = ctypes.c_void_p
                key = ptr.in_dll(self.ax, "kAXTrustedCheckOptionPrompt")
                yes = ptr.in_dll(self.cf, "kCFBooleanTrue")
                kcb = ctypes.addressof(ctypes.c_char.in_dll(
                    self.cf, "kCFTypeDictionaryKeyCallBacks"))
                vcb = ctypes.addressof(ctypes.c_char.in_dll(
                    self.cf, "kCFTypeDictionaryValueCallBacks"))
                opts = self.cf.CFDictionaryCreate(
                    None, (ptr * 1)(key.value), (ptr * 1)(yes.value), 1, kcb, vcb)
                ok = self.ax.AXIsProcessTrustedWithOptions(opts)
                self.cf.CFRelease(opts)
                return bool(ok)
            except (ValueError, AttributeError):
                pass
        return bool(self.ax.AXIsProcessTrusted())

    def _post(self, event):
        if event:
            self.cg.CGEventPost(0, event)
            self.cf.CFRelease(event)

    def key(self, code, down, flags=0, text=None):
        event = self.cg.CGEventCreateKeyboardEvent(self.src, code, down)
        if not event:
            return
        if text:
            raw = text.encode("utf-16-le")
            count = len(raw) // 2
            units = (ctypes.c_uint16 * count)(*struct.unpack("<%dH" % count, raw))
            self.cg.CGEventKeyboardSetUnicodeString(event, count, units)
        self.cg.CGEventSetFlags(event, flags)
        self._post(event)

    def _where(self):
        event = self.cg.CGEventCreate(None)
        point = self.cg.CGEventGetLocation(event)
        self.cf.CFRelease(event)
        return point

    def _keep_on_screen(self, old, x, y):
        ids, count = (ctypes.c_uint32 * 16)(), ctypes.c_uint32()
        self.cg.CGGetActiveDisplayList(16, ids, ctypes.byref(count))
        screens = [self.cg.CGDisplayBounds(ids[i]) for i in range(count.value)]

        def inside(r, px, py):
            return r.x <= px < r.x + r.w and r.y <= py < r.y + r.h
        if not screens or any(inside(r, x, y) for r in screens):
            return x, y
        r = next((r for r in screens if inside(r, old.x, old.y)), screens[0])
        return (min(max(x, r.x), r.x + r.w - 1), min(max(y, r.y), r.y + r.h - 1))

    def move(self, dx, dy, held):
        old = self._where()
        x, y = self._keep_on_screen(old, old.x + dx, old.y + dy)
        kind = {"left": 6, "right": 7}.get(held, 5)
        event = self.cg.CGEventCreateMouseEvent(
            self.src, kind, CGPoint(x, y), 1 if held == "right" else 0)
        if event:
            self.cg.CGEventSetIntegerValueField(event, 4, int(round(dx)))
            self.cg.CGEventSetIntegerValueField(event, 5, int(round(dy)))
        self._post(event)

    def button(self, which, down, count):
        kind = {("left", True): 1, ("left", False): 2,
                ("right", True): 3, ("right", False): 4}[(which, down)]
        event = self.cg.CGEventCreateMouseEvent(
            self.src, kind, self._where(), 1 if which == "right" else 0)
        if event:
            self.cg.CGEventSetIntegerValueField(event, 1, count)
        self._post(event)

    def scroll(self, dx, dy):
        self._post(self.cg.CGEventCreateScrollWheelEvent2(self.src, 0, 2, dy, dx, 0))

    # Trackpad gestures. Apple doesn't document these event fields. The
    # numbers were checked against the open-source Mac Mouse Fix project, and
    # the Dock messages against Hammerspoon.
    def _gesture_event(self, subtype, phase=None, whole=None, real=None):
        event = self.cg.CGEventCreate(None)
        if not event:
            return
        self.cg.CGEventSetType(event, 29)
        self.cg.CGEventSetIntegerValueField(event, 110, subtype)
        if phase is not None:
            self.cg.CGEventSetIntegerValueField(event, 132, phase)
        if whole:
            self.cg.CGEventSetIntegerValueField(event, *whole)
        if real:
            self.cg.CGEventSetDoubleValueField(event, *real)
        self._post(event)

    def gesture(self, kind, value=0.0, phase=None):
        if kind == "zoom":
            self._gesture_event(8, PHASES[phase], real=(113, value))
        elif kind == "rotate":
            self._gesture_event(5, PHASES[phase], real=(114, value))
        elif kind == "smartzoom":
            self._gesture_event(22)
        elif kind in ("back", "forward"):
            self._gesture_event(16, 1, whole=(115, 4 if kind == "back" else 8))
            self._gesture_event(16, 4, whole=(115, 0))

    def hotkey(self, action):
        """The keys this Mac really uses for an action: (code, flags),
        "off" when it's switched off, or None when that can't be read."""
        try:
            enabled = self.cg.CGSIsSymbolicHotKeyEnabled
            value = self.cg.CGSGetSymbolicHotKeyValue
        except AttributeError:
            return None
        ref = ctypes.c_void_p
        enabled.restype, enabled.argtypes = ctypes.c_bool, [ctypes.c_int]
        value.restype, value.argtypes = ctypes.c_int32, [ctypes.c_int, ref, ref, ref]
        number = HOTKEY_IDS[action]
        if not enabled(number):
            return "off"
        char, code, flags = ctypes.c_uint16(), ctypes.c_uint16(), ctypes.c_uint64()
        if value(number, ctypes.byref(char), ctypes.byref(code), ctypes.byref(flags)):
            return None
        return None if code.value == 65535 else (code.value, flags.value)

    def desktops(self):
        """Most desktops and full-screen apps on any one screen, or None."""
        cf, ptr, key = self.cf, ctypes.c_void_p, None
        try:
            sky = ctypes.CDLL("/System/Library/PrivateFrameworks/"
                              "SkyLight.framework/SkyLight")
            sky.SLSMainConnectionID.restype = ctypes.c_int
            copy = sky.SLSCopyManagedDisplaySpaces
            copy.restype, copy.argtypes = ptr, [ctypes.c_int]
            cf.CFArrayGetCount.restype = ctypes.c_long
            cf.CFArrayGetCount.argtypes = [ptr]
            cf.CFArrayGetValueAtIndex.restype = ptr
            cf.CFArrayGetValueAtIndex.argtypes = [ptr, ctypes.c_long]
            cf.CFDictionaryGetValue.restype = ptr
            cf.CFDictionaryGetValue.argtypes = [ptr, ptr]
            screens = copy(sky.SLSMainConnectionID())
        except (OSError, AttributeError):
            return None
        if not screens:
            return None
        key = cf.CFStringCreateWithCString(None, b"Spaces", 0x08000100)
        most = 0
        for i in range(cf.CFArrayGetCount(screens)):
            spaces = cf.CFDictionaryGetValue(cf.CFArrayGetValueAtIndex(screens, i), key)
            if spaces:
                most = max(most, cf.CFArrayGetCount(spaces))
        cf.CFRelease(key)
        cf.CFRelease(screens)
        return most or None

    def dock(self, action):
        apps = "/System/Applications/Apps.app"  # replaced Launchpad in macOS 26
        if action == "apps" and os.path.exists(apps):
            subprocess.Popen(["open", apps])
            return
        try:
            send = self.ax.CoreDockSendNotification
        except AttributeError:
            if action == "mission":
                subprocess.Popen(["open", "-a", "Mission Control"])
            return
        send.restype, send.argtypes = ctypes.c_int32, [ctypes.c_void_p, ctypes.c_int]
        name = self.cf.CFStringCreateWithCString(None, DOCK[action].encode(), 0x08000100)
        send(name, 0)
        self.cf.CFRelease(name)


# ---------------------------------------------------------- phone messages

class Controller:
    """Turns messages from the phone into keyboard and mouse events."""

    def __init__(self, device):
        self.dev = device
        self.held = None
        self.gesture = None  # "zoom" or "rotate" while one is under way
        self.last_click = (None, 0.0, 0)
        self.lock = asyncio.Lock()

    async def handle(self, msg):
        kind = msg.get("t")
        async with self.lock:
            if kind == "text":
                await self.type_text(str(msg.get("s", ""))[:20000])
            elif kind == "fix":  # autocorrect: remove some, then type some
                for _ in range(min(int(msg.get("del", 0)), 2000)):
                    await self.tap(NAMED_KEYS["backspace"])
                await self.type_text(str(msg.get("s", ""))[:20000])
            elif kind == "key":
                mods = [m for m in MODS if m in (msg.get("m") or [])]
                await self.combo(str(msg.get("k", "")), mods)
            elif kind == "move":
                self.dev.move(self.num(msg, "dx"), self.num(msg, "dy"), self.held)
            elif kind == "scroll":
                self.dev.scroll(int(self.num(msg, "dx")), int(self.num(msg, "dy")))
            elif kind == "click":
                which = "right" if msg.get("b") == "right" else "left"
                count = self.count_click(which)
                self.dev.button(which, True, count)
                await asyncio.sleep(0.012)
                self.dev.button(which, False, count)
            elif kind == "down" and not self.held:
                self.held = "right" if msg.get("b") == "right" else "left"
                self.dev.button(self.held, True, 1)
            elif kind == "up":
                self.release()
            elif kind in ("zoom", "rotate"):
                self.track(kind, self.num(msg, "v"), msg.get("p"))
            elif kind in ("smartzoom", "back", "forward"):
                self.dev.gesture(kind)
            elif kind == "act":
                name = msg.get("a")
                if name in DOCK:
                    self.dev.dock(name)
                elif name in SHORTCUTS:
                    return await self.shortcut(name)

    @staticmethod
    def num(msg, name):
        value = float(msg.get(name, 0))
        return max(-4000.0, min(4000.0, value)) if value == value else 0.0

    def count_click(self, which):
        button, when, count = self.last_click
        now = time.monotonic()
        count = count + 1 if button == which and now - when < 0.45 else 1
        self.last_click = (which, now, count)
        return count

    async def shortcut(self, name):
        """Press the Mac's own shortcut. Returns a note if it can't work."""
        keys = self.dev.hotkey(name)
        if name.startswith("space"):
            if self.dev.desktops() == 1:
                return "Only one desktop. Swipe up, then press + on the Mac to add one."
            if keys == "off":
                return ("Turn on Mission Control's \"Move left/right a space\" in the "
                        "Mac's Keyboard Shortcuts.")
        if isinstance(keys, tuple):
            self.dev.key(keys[0], True, keys[1])
            await asyncio.sleep(0.01)
            self.dev.key(keys[0], False, 0)
        else:
            key, mods = SHORTCUTS[name]
            await self.combo(key, list(mods))
        return None

    def track(self, kind, value, phase):
        """Pass on a pinch or twist, always as began, changed, ended."""
        if phase == "began":
            self.end_gesture()
            self.gesture = kind
            self.dev.gesture(kind, 0.0, "began")
        elif self.gesture == kind and phase == "changed":
            limit = 0.5 if kind == "zoom" else 45.0
            self.dev.gesture(kind, max(-limit, min(limit, value)), "changed")
        elif phase == "ended":
            self.end_gesture()

    def end_gesture(self):
        if self.gesture:
            self.dev.gesture(self.gesture, 0.0, "ended")
            self.gesture = None

    def release(self):
        if self.held:
            self.dev.button(self.held, False, 1)
            self.held = None

    async def tap(self, code, flags=0, text=None):
        self.dev.key(code, True, flags, text)
        self.dev.key(code, False, flags, text)
        await asyncio.sleep(0.003)

    async def type_text(self, text):
        for piece in clusters(text.replace("\r\n", "\n")):
            if piece in "\n\r":
                await self.tap(NAMED_KEYS["return"])
            elif piece == "\t":
                await self.tap(NAMED_KEYS["tab"])
            else:
                code, shift = find_key(piece)
                await self.tap(code or 0, MODS["shift"][1] if shift else 0, piece)

    async def combo(self, name, mods):
        if name in NAMED_KEYS:
            code = NAMED_KEYS[name]
        else:
            code, shift = find_key(name)
            if code is None:
                if name and not mods:
                    await self.type_text(name)
                return
            if shift and not name.isalpha() and "shift" not in mods:
                mods = mods + ["shift"]
        flags = 0
        for m in mods:
            flags |= MODS[m][1]
            self.dev.key(MODS[m][0], True, flags)
        if mods:
            await asyncio.sleep(0.01)
        await self.tap(code, flags | (0xA00000 if code in ARROWS else 0))
        if mods:
            await asyncio.sleep(0.01)
        for m in reversed(mods):
            flags &= ~MODS[m][1]
            self.dev.key(MODS[m][0], False, flags)


# ------------------------------------------------------------------ QR code

def qr_matrix(text):
    """Small QR encoder: version 4, level L, up to 78 bytes."""
    data = text.encode()
    if len(data) > 78:
        raise ValueError("link too long for the QR code")
    bits = "0100" + format(len(data), "08b") + "".join(format(b, "08b") for b in data)
    bits += "0" * min(4, 640 - len(bits))
    bits += "0" * (-len(bits) % 8)
    words = [int(bits[i:i + 8], 2) for i in range(0, len(bits), 8)]
    for i in range(80 - len(words)):
        words.append(0x11 if i % 2 else 0xEC)

    exp, log, x = [0] * 512, [0] * 256, 1
    for i in range(255):
        exp[i], log[x] = x, i
        x = (x << 1) ^ (0x11D if x & 0x80 else 0)
    for i in range(255, 512):
        exp[i] = exp[i - 255]

    def mul(a, b):
        return exp[log[a] + log[b]] if a and b else 0
    gen = [1]
    for i in range(20):
        nxt = [0] * (len(gen) + 1)
        for j, g in enumerate(gen):
            nxt[j] ^= g
            nxt[j + 1] ^= mul(g, exp[i])
        gen = nxt
    rem = words + [0] * 20
    for i in range(80):
        lead = rem[i]
        for j, g in enumerate(gen):
            rem[i + j] ^= mul(g, lead)
    stream = "".join(format(w, "08b") for w in words + rem[80:]) + "0" * 7

    n = 33
    grid = [[None] * n for _ in range(n)]

    def square(cy, cx, size, dark):
        for dy in range(-size, size + 1):
            for dx in range(-size, size + 1):
                if 0 <= cy + dy < n and 0 <= cx + dx < n:
                    grid[cy + dy][cx + dx] = max(abs(dy), abs(dx)) in dark
    for cy, cx in ((3, 3), (3, n - 4), (n - 4, 3)):
        square(cy, cx, 4, (0, 1, 3))
    square(26, 26, 2, (0, 2))
    for i in range(8, n - 8):
        grid[6][i] = grid[i][6] = i % 2 == 0

    fmt = 0b01000  # level L, mask 0
    r = fmt << 10
    for i in range(14, 9, -1):
        if r >> i & 1:
            r ^= 0b10100110111 << (i - 10)
    fmt = ((fmt << 10) | r) ^ 0b101010000010010
    bit = [bool(fmt >> i & 1) for i in range(15)]
    for i in range(6):
        grid[i][8] = bit[i]
    grid[7][8], grid[8][8], grid[8][7] = bit[6], bit[7], bit[8]
    for i in range(9, 15):
        grid[8][14 - i] = bit[i]
    for i in range(8):
        grid[8][n - 1 - i] = bit[i]
    for i in range(8, 15):
        grid[n - 15 + i][8] = bit[i]
    grid[n - 8][8] = True

    pos, col, up = 0, n - 1, True
    while col > 0:
        if col == 6:
            col -= 1
        for row in (range(n - 1, -1, -1) if up else range(n)):
            for c in (col, col - 1):
                if grid[row][c] is None:
                    grid[row][c] = (stream[pos] == "1") ^ ((row + c) % 2 == 0)
                    pos += 1
        col, up = col - 2, not up
    return grid


def qr_svg(text):
    grid = qr_matrix(text)
    n = len(grid)
    path = "".join("M%d %dh1v1h-1z" % (x + 4, y + 4)
                   for y in range(n) for x in range(n) if grid[y][x])
    return ('<svg viewBox="0 0 %d %d" shape-rendering="crispEdges" role="img" '
            'aria-label="QR code"><rect width="100%%" height="100%%" fill="#fff"/>'
            '<path d="%s" fill="#000"/></svg>') % (n + 8, n + 8, path)


# -------------------------------------------------------------------- pages

PAIR_PAGE = """<!doctype html><html lang="en"><meta charset="utf-8">
<title>CouchPad: scan to connect</title>
<style>
body{margin:0;min-height:100vh;display:grid;place-items:center;background:#1d2422;
color:#eef2ee;font:24px/1.45 -apple-system,system-ui,sans-serif;text-align:center}
svg{width:min(60vh,80vw);border-radius:16px;display:block;margin:0 auto 28px}
h1{font-size:44px;margin:0 0 10px;letter-spacing:-.02em}p{margin:0;color:#b4c0ba}
.ok svg{display:none}
</style><main id="m">__QR__<h1 id="h">Scan with your phone</h1>
<p id="p">Phone and Mac need to be on the same Wi-Fi.</p></main>
<script>
setInterval(async()=>{try{const s=await(await fetch('/status')).json();
m.className=s.connected?'ok':'';
h.textContent=s.connected?'Phone connected':'Scan with your phone';
p.textContent=!s.trusted?'One more step: allow Terminal in System Settings > Privacy & Security > Accessibility.':
s.connected?'You can close this tab.':'Phone and Mac need to be on the same Wi-Fi.';
}catch(e){h.textContent='CouchPad has stopped';p.textContent='Run it again in Terminal.'}},1000)
</script></html>"""

PHONE_PAGE = r"""<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1,user-scalable=no,interactive-widget=resizes-content,viewport-fit=cover">
<meta name="theme-color" content="#1d2422"><title>CouchPad</title>
<style>
:root{--bg:#1d2422;--pad:#27302d;--key:#35403c;--line:#46534e;--ink:#eef2ee;--dim:#b4c0ba;--hot:#ffc857;--hotink:#2b2005;--bad:#ff9d8a}
*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}
html,body{margin:0;height:100%;overflow:hidden;overscroll-behavior:none;background:var(--bg);color:var(--ink);font:16px/1.3 system-ui,-apple-system,sans-serif}
#app{position:fixed;top:0;left:0;right:0;height:100%;display:flex;flex-direction:column;gap:8px;padding:8px max(8px,env(safe-area-inset-right)) max(8px,env(safe-area-inset-bottom)) max(8px,env(safe-area-inset-left))}
button{font:inherit;color:inherit;background:var(--key);border:0;border-radius:9px;min-height:44px;padding:0;touch-action:none;user-select:none;-webkit-user-select:none}
button.down{background:var(--line)}
button:focus-visible,textarea:focus-visible,input:focus-visible{outline:2px solid var(--hot);outline-offset:1px}
header{display:flex;align-items:center;gap:10px;min-height:44px}
#status{flex:1;min-width:0;color:var(--dim);font-size:14px}#status.bad{color:var(--bad)}
header button{padding:0 14px;font-size:14px}
#pad{flex:1;min-height:90px;background:var(--pad);border-radius:14px;position:relative;touch-action:none;user-select:none;-webkit-user-select:none;display:grid;place-items:center}
#pad p{margin:0;color:var(--dim);font-size:14px;text-align:center;line-height:1.6;pointer-events:none;padding:8px}
#pad.used p{visibility:hidden}#pad.drag{box-shadow:inset 0 0 0 2px var(--hot)}
.row{display:grid;gap:6px;grid-auto-flow:column;grid-auto-columns:1fr}
.row button{font-size:14px}.arrow{font-size:20px!important}
.mod[data-s="1"]{box-shadow:inset 0 0 0 2px var(--hot);color:var(--hot)}
.mod[data-s="2"]{background:var(--hot);color:var(--hotink)}
#box{position:relative}
textarea{display:block;width:100%;height:52px;resize:none;border:1px solid var(--line);border-radius:10px;background:#141a18;color:var(--ink);font:inherit;font-size:17px;padding:13px 12px;caret-color:var(--hot)}
.compose textarea{height:96px}
#hint{position:absolute;left:22px;top:14px;color:var(--dim);pointer-events:none;font-size:17px}
#send{display:none}.compose #send{display:grid}
#send button:last-child{background:var(--hot);color:var(--hotink);font-weight:600}
#more{display:none;gap:12px;flex-direction:column;background:var(--pad);border-radius:14px;padding:14px}
.open #more{display:flex;flex:1;overflow:auto}.open #pad{display:none}header [aria-pressed=true],header [aria-expanded=true]{background:var(--hot);color:var(--hotink)}#more label{display:grid;grid-template-columns:110px 1fr;align-items:center;gap:10px;font-size:15px}
input[type=checkbox]{width:26px;height:26px;accent-color:var(--hot);margin:0}
input[type=range]{width:100%;height:32px;accent-color:var(--hot)}
@media (max-height:360px){#pad{min-height:60px}#more{min-height:60px}}
</style></head><body><div id="app">
<header><div id="status" role="status">Connecting</div>
<button id="mode" aria-pressed="false">Draft</button><button id="gear" aria-expanded="false">Options</button></header>
<div id="more">
<label>Pointer speed<input id="speed" type="range" min="0.4" max="3" step="0.1"></label>
<label>Scroll speed<input id="sspeed" type="range" min="0.4" max="3" step="0.1"></label>
<label>Flick for back<input id="flick" type="checkbox"></label>
<div class="row"><button data-combo="cmd+space">Spotlight</button><button data-combo="cmd+tab">Last app</button><button data-combo="cmd+z">Undo</button></div>
<div class="row"><button data-act="mission">All windows</button><button data-act="expose">App windows</button><button data-act="desktop">Desktop</button></div>
<div class="row"><button data-act="spaceleft">← Space</button><button data-act="spaceright">Space →</button><button data-act="apps">Apps</button><button data-act="notify">Alerts</button></div>
<div class="row"><button data-combo="cmd+a">Select all</button><button data-combo="cmd+c">Copy</button><button data-combo="cmd+v">Paste</button></div>
<div class="row"><button id="update">Update CouchPad</button></div>
</div>
<div id="pad" role="application" aria-label="Trackpad"><p>Tap to click, two fingers to right-click<br>Two fingers to scroll, pinch or twist<br>Three fingers up for all windows</p></div>
<div class="row"><button data-key="esc">esc</button><button data-key="tab">tab</button><button class="mod" data-mod="ctrl">ctrl</button><button class="mod" data-mod="alt">opt</button><button class="mod" data-mod="cmd">cmd</button><button class="mod" data-mod="shift">shift</button></div>
<div class="row"><button data-key="backspace" data-rep>delete</button><button class="arrow" data-key="left" data-rep aria-label="Left">←</button><button class="arrow" data-key="up" data-rep aria-label="Up">↑</button><button class="arrow" data-key="down" data-rep aria-label="Down">↓</button><button class="arrow" data-key="right" data-rep aria-label="Right">→</button><button data-key="return">return</button></div>
<div id="box"><textarea id="text" aria-label="Type here" autocomplete="off" autocorrect="off" autocapitalize="off" spellcheck="false"></textarea><span id="hint">Tap here to type</span></div>
<div id="send" class="row"><button data-send="">Type it</button><button data-send="&#10;">Type it + return</button></div>
</div><script>
'use strict';
const $=id=>document.getElementById(id),app=$('app'),text=$('text'),pad=$('pad'),statusEl=$('status');
const store={get(k,d){try{return localStorage.getItem(k)??d}catch(e){return d}},set(k,v){try{localStorage.setItem(k,v)}catch(e){}}};
const code=location.hash.slice(1)||store.get('code','');if(code)store.set('code',code);

/* connection */
let ws,host='',ready=false,timer,refused=false;
function say(msg,bad){statusEl.textContent=msg;statusEl.className=bad?'bad':''}
function connect(){
  clearTimeout(timer);if(ws&&ws.readyState<2)return;
  if(!code){say('Scan the QR code on your Mac to connect.',true);return}
  const w=ws=new WebSocket('ws://'+location.host+'/ws');
  w.onopen=()=>w.send(JSON.stringify({t:'hello',code}));
  w.onmessage=e=>{const m=JSON.parse(e.data);
    if(m.t==='ok'){if(m.v&&m.v!=='__V__'&&sessionStorage.fresh!==m.v){sessionStorage.fresh=m.v;location.reload();return}
      ready=true;host=m.name;say(m.trusted?'Connected to '+m.name:'Allow Terminal under Accessibility on the Mac.',!m.trusted)}
    if(m.t==='note')brief(m.s,m.bad);
    if(m.t==='no'){refused=true;say('Old code. Scan the QR code on your Mac again.',true)}};
  w.onclose=()=>{if(w!==ws)return;ready=false;if(refused)return;
    say('Not connected. Is CouchPad running on the Mac?',true);timer=setTimeout(connect,1500)};
}
let noteTimer;
function brief(msg,bad=true){say(msg,bad);clearTimeout(noteTimer);noteTimer=setTimeout(()=>{if(ready)say('Connected to '+host)},6000)}
function send(o){if(ready&&ws.readyState===1)ws.send(JSON.stringify(o))}
document.addEventListener('visibilitychange',()=>{if(!document.hidden&&!refused)connect()});
addEventListener('hashchange',()=>location.reload());

/* keep everything above the phone's keyboard */
const vv=window.visualViewport;
function fit(){if(vv){app.style.height=vv.height+'px';app.style.top=vv.offsetTop+'px'}}
/* Android's back button hides the keyboard but leaves the text box selected,
   so the next touch would bring it back. Once the page is full height again,
   let go of the box. A shorter keyboard, like voice typing, doesn't count. */
let full=vv?vv.height:0,wide=vv?vv.width:0,shrunk=false;
function keyboardGone(){
  if(Math.abs(vv.width-wide)>1){wide=vv.width;full=vv.height;shrunk=false;return}
  if(vv.height>=full-30){if(shrunk&&document.activeElement===text)text.blur();shrunk=false}
  else if(full-vv.height>100)shrunk=true;
  full=Math.max(full,vv.height)}
if(vv){vv.addEventListener('resize',fit);vv.addEventListener('resize',keyboardGone);vv.addEventListener('scroll',fit);fit()}

/* buttons that never steal focus from the text box */
function press(el,start,end){
  el.addEventListener('touchstart',e=>{e.preventDefault();el.classList.add('down');start()},{passive:false});
  const stop=()=>{el.classList.remove('down');end&&end()};
  el.addEventListener('touchend',e=>{e.preventDefault();stop()});el.addEventListener('touchcancel',stop);
  el.addEventListener('mousedown',e=>e.preventDefault());
  el.addEventListener('click',()=>{start();end&&end()});
}

/* modifiers: tap = next key only, tap again = stay on, again = off */
const mods={};
const modList=()=>Object.keys(mods).filter(k=>mods[k]);
function paint(){document.querySelectorAll('.mod').forEach(b=>{b.dataset.s=mods[b.dataset.mod]||0;b.setAttribute('aria-pressed',!!mods[b.dataset.mod])})}
document.querySelectorAll('.mod').forEach(b=>press(b,()=>{const k=b.dataset.mod;mods[k]=((mods[k]||0)+1)%3;paint()}));
function key(k){send({t:'key',k,m:modList()});for(const m in mods)if(mods[m]===1)mods[m]=0;paint()}

document.querySelectorAll('[data-key]').forEach(b=>{let a,r;press(b,()=>{
  const k=b.dataset.key;key(k);if(!composing())resetText();
  if('rep' in b.dataset){a=setTimeout(()=>{r=setInterval(()=>key(k),55)},380)}
},()=>{clearTimeout(a);clearInterval(r)})});
document.querySelectorAll('[data-combo]').forEach(b=>press(b,()=>{
  const p=b.dataset.combo.split('+'),k=p.pop();send({t:'key',k,m:p});if(!composing())resetText()}));

/* typing. Live mode compares the box before and after each change, so
   autocorrect, swipe typing and voice typing all reach the Mac correctly.
   Two spaces stay at the front so delete still works on an empty box. */
const BASE='  ';let before=BASE;
const seg=window.Intl&&Intl.Segmenter?new Intl.Segmenter():null;
const split=s=>seg?Array.from(seg.segment(s),x=>x.segment):Array.from(s);
const composing=()=>app.classList.contains('compose');
function resetText(){if(text.value!==BASE)text.value=BASE;before=BASE;if(document.activeElement===text)text.setSelectionRange(2,2);hint()}
function hint(){$('hint').style.visibility=text.value.trim()||document.activeElement===text?'hidden':'visible'}
text.addEventListener('input',()=>{
  hint();if(composing())return;
  const a=split(before),b=split(text.value);let i=0;
  while(i<a.length&&i<b.length&&a[i]===b[i])i++;
  const gone=a.length-i,added=b.slice(i).join('');before=text.value;
  if(modList().length&&added&&!gone){for(const c of split(added))key(c==='\n'?'return':c);resetText();return}
  if(gone)send({t:'fix',del:gone,s:added});else if(added)send({t:'text',s:added});
  if(added.includes('\n')||text.value.length<BASE.length)resetText();
});
text.addEventListener('focus',()=>{if(!composing()&&text.value.length<BASE.length)resetText();hint()});
text.addEventListener('blur',hint);

function setMode(draft){
  app.classList.toggle('compose',draft);
  $('mode').setAttribute('aria-pressed',draft);
  $('hint').textContent=draft?'Write it here, then send':'Tap here to type';
  text.spellcheck=draft;text.autocapitalize=draft?'sentences':'off';text.setAttribute('autocorrect',draft?'on':'off');
  if(draft){text.value='';hint()}else resetText();store.set('draft',draft?'1':'');
}
press($('mode'),()=>setMode(!composing()));
document.querySelectorAll('[data-send]').forEach(b=>press(b,()=>{
  if(!ready)return;const s=text.value+b.dataset.send;if(s)send({t:'text',s});text.value='';hint()}));
press($('gear'),()=>{const o=app.classList.toggle('open');$('gear').setAttribute('aria-expanded',o);if(o)text.blur()});
$('flick').checked=store.get('flick','1')==='1';$('flick').addEventListener('change',()=>store.set('flick',$('flick').checked?'1':'0'));
press($('update'),()=>{if(ready){clearTimeout(noteTimer);say('Checking for a new version');send({t:'update'})}});
document.querySelectorAll('[data-act]').forEach(b=>press(b,()=>act(b.dataset.act)));
for(const id of['speed','sspeed']){$(id).value=store.get(id,id==='speed'?'1.3':'1.2');$(id).addEventListener('input',()=>store.set(id,$(id).value))}

/* trackpad. One gesture is picked per touch (mode) and kept until every
   finger lifts, so a scroll never turns into a zoom halfway through. */
let fingers=new Map(),most=0,began=0,travel=0,lastTap=0,armed=false,drag=false,mode='',base=null,tapTimer=0,overlay='';
let mx=0,my=0,sx=0,sy=0,zv=0,rv=0,vx=0,vy=0,when=0,frame=0,glide=0;
function act(a){send({t:'act',a});overlay=overlay===a?'':['mission','expose','desktop','apps','notify'].includes(a)?a:''}
function flush(){frame=0;
  if(mx||my){send({t:'move',dx:+mx.toFixed(2),dy:+my.toFixed(2)});mx=my=0}
  if(zv){send({t:'zoom',p:'changed',v:+zv.toFixed(4)});zv=0}
  if(rv){send({t:'rotate',p:'changed',v:+rv.toFixed(3)});rv=0}
  const x=Math.trunc(sx),y=Math.trunc(sy);if(x||y){send({t:'scroll',dx:x,dy:y});sx-=x;sy-=y}}
function queue(){if(!frame)frame=requestAnimationFrame(flush)}
/* centre, spread and angle of the fingers on the pad */
function shape(){const p=[...fingers.values()],n=p.length;let x=0,y=0,d=0;
  for(const q of p){x+=q[0]/n;y+=q[1]/n}
  for(const q of p)d+=Math.hypot(q[0]-x,q[1]-y)/n;
  return{x,y,d,a:n>1?Math.atan2(p[1][1]-p[0][1],p[1][0]-p[0][0]):0}}
const turn=(a,b)=>{let d=a-b;while(d>Math.PI)d-=2*Math.PI;while(d<-Math.PI)d+=2*Math.PI;return d};
let prev=null;
/* Forget fingers the browser no longer reports. The page can miss a lift when
   the keyboard opens or closes, and a ghost finger would block every gesture. */
function letGo(){
  if(drag){drag=false;pad.classList.remove('drag');send({t:'up'})}
  if(mode==='zoom'||mode==='rotate')send({t:mode,p:'ended'});
  fingers.clear();mode='';mx=my=sx=sy=zv=rv=0}
function dropGhosts(touches){
  const live=new Set(Array.from(touches,t=>t.identifier));let gone=false;
  for(const id of [...fingers.keys()])if(!live.has(id)){fingers.delete(id);gone=true}
  if(gone&&!fingers.size)letGo()}
addEventListener('blur',letGo);document.addEventListener('visibilitychange',letGo);
pad.addEventListener('touchstart',e=>{e.preventDefault();cancelAnimationFrame(glide);
  const fresh=new Set(Array.from(e.changedTouches,t=>t.identifier));
  dropGhosts(Array.from(e.touches).filter(t=>!fresh.has(t.identifier)));
  const now=performance.now();
  if(!fingers.size){began=when=now;travel=0;most=0;vx=vy=0;mode='';armed=now-lastTap<260}
  for(const t of e.changedTouches)fingers.set(t.identifier,[t.clientX,t.clientY]);
  most=Math.max(most,fingers.size);base=prev=shape();
  if(drag)return;
  if(fingers.size===2&&mode==='move')mode='';
  if(fingers.size>=3&&(!mode||mode==='scroll'&&now-began<300)){mode='multi';sx=sy=vx=vy=0}},{passive:false});
pad.addEventListener('touchmove',e=>{e.preventDefault();
  const now=performance.now(),dt=Math.max(now-when,4);when=now;
  for(const t of e.changedTouches)if(fingers.has(t.identifier))fingers.set(t.identifier,[t.clientX,t.clientY]);
  if(!fingers.size)return;
  const s=shape(),n=fingers.size;let dx=s.x-prev.x,dy=s.y-prev.y;
  const px=s.x-base.x,py=s.y-base.y,pan=Math.hypot(px,py);travel+=Math.hypot(dx,dy);
  if(mode==='multi'){prev=s;if(n>=3)multi(px,py,pan,s);return}
  if(!mode){
    if(n===1){if(travel<7)return;if(most>1){prev=s;return}mode='move'}
    else if(n===2){
      const pinch=Math.abs(s.d-base.d),twist=Math.abs(turn(s.a,base.a))*base.d;
      if(Math.max(pan,pinch,twist)<9)return;
      pad.classList.add('used');
      if(pinch>pan&&pinch>=twist)mode='zoom';
      else if(twist>pan)mode='rotate';
      else{const r=pad.getBoundingClientRect(),flat=Math.abs(px)>2*Math.abs(py);
        if(flat&&px<0&&base.x>r.left+r.width*.78){mode='done';act('notify')}
        else if(flat&&px>0&&overlay==='notify'){mode='done';act('notify')}
        else mode='scroll'}
      if(mode==='zoom'||mode==='rotate'){send({t:mode,p:'began'});prev=s;return}
    }else return}
  pad.classList.add('used');
  if(mode==='move'||drag){
    if(n!==1&&!drag){prev=s;return}
    if(armed&&!drag){drag=true;pad.classList.add('drag');send({t:'down',b:'left'})}
    const k=+$('speed').value*(1+Math.min(Math.hypot(dx,dy)/dt*1.1,2.6));mx+=dx*k;my+=dy*k}
  else if(n===2&&mode==='zoom')zv+=prev.d>4?s.d/prev.d-1:0;
  else if(n===2&&mode==='rotate')rv-=turn(s.a,prev.a)*180/Math.PI;
  else if(n===2&&mode==='scroll'){const k=+$('sspeed').value;dx*=k;dy*=k;
    if(Math.abs(dy)>2*Math.abs(dx))dx=0;else if(Math.abs(dx)>2*Math.abs(dy))dy=0;
    sx+=dx;sy+=dy;vx=.7*vx+.3*dx/dt;vy=.7*vy+.3*dy/dt}
  prev=s;queue()},{passive:false});
/* three or four fingers. Doing the opposite closes whatever was opened. */
function multi(px,py,pan,s){
  const open=s.d-base.d,ratio=s.d/Math.max(base.d,1);let a='';
  if(Math.abs(open)>pan&&Math.abs(open)>14&&(ratio>1.3||ratio<.72))
    a=open>0?(overlay==='apps'?'apps':'desktop'):(overlay==='desktop'?'desktop':'apps');
  else if(pan>38&&pan>Math.abs(open)){
    if(Math.abs(px)>Math.abs(py))a=px<0?'spaceright':'spaceleft';
    else a=py<0?(overlay==='expose'?'expose':'mission'):(overlay==='mission'?'mission':'expose')}
  if(a){mode='done';pad.classList.add('used');act(a);if(navigator.vibrate)navigator.vibrate(8)}}
function lift(e){e.preventDefault();
  const width=pad.clientWidth,gx=prev?prev.x-base.x:0,gy=prev?prev.y-base.y:0;
  for(const t of e.changedTouches)fingers.delete(t.identifier);
  const live=new Set(Array.from(e.touches,t=>t.identifier));
  for(const id of [...fingers.keys()])if(!live.has(id))fingers.delete(id);
  if(fingers.size){
    if(mode==='zoom'||mode==='rotate'){flush();send({t:mode,p:'ended'});mode='done'}
    else if(mode==='scroll'){finishScroll(gx,gy,width);mode='done'}
    prev=base=shape();return}
  const now=performance.now();if(frame){cancelAnimationFrame(frame);flush()}
  if(drag){drag=false;pad.classList.remove('drag');send({t:'up'});return}
  if(e.type==='touchcancel'){
    if(mode==='zoom'||mode==='rotate')send({t:mode,p:'ended'});
    if(most>=3)brief('Your phone took that swipe. Try four fingers.');return}
  if(mode==='zoom'||mode==='rotate'){send({t:mode,p:'ended'});return}
  if(mode==='scroll'){finishScroll(gx,gy,width);return}
  if((!mode||mode==='multi')&&travel<9&&now-began<300)tap(now)}
function tap(now){
  if(navigator.vibrate)navigator.vibrate(8);
  if(!composing())resetText();
  if(most===1){send({t:'click',b:'left'});overlay='';lastTap=now}
  else if(most===2){  /* wait briefly: a second tap means smart zoom */
    if(tapTimer){clearTimeout(tapTimer);tapTimer=0;send({t:'smartzoom'})}
    else tapTimer=setTimeout(()=>{tapTimer=0;send({t:'click',b:'right'})},260)}
  else if(most===3)act('lookup')}
function finishScroll(gx,gy,width){
  const now=performance.now();flush();
  if($('flick').checked&&now-began<280&&Math.abs(gx)>width*.25&&Math.abs(gx)>3*Math.abs(gy)){
    vx=vy=0;send({t:gx>0?'back':'forward'});return}
  if(now-when<60&&Math.hypot(vx,vy)>.25){let last=now;
    const roll=t=>{const d=Math.max(0,Math.min(t-last,40));last=t;const f=Math.exp(-d/325);
      sx+=vx*d;sy+=vy*d;vx*=f;vy*=f;flush();if(Math.hypot(vx,vy)>.03)glide=requestAnimationFrame(roll)};
    glide=requestAnimationFrame(roll)}}
pad.addEventListener('touchend',lift,{passive:false});pad.addEventListener('touchcancel',lift,{passive:false});

setMode(!!store.get('draft',''));paint();connect();
</script></body></html>"""


PAGE_VERSION = hashlib.sha1(PHONE_PAGE.encode()).hexdigest()[:10]


# ------------------------------------------------------------------ updates

async def fetch_update(url):
    """Install the newest version over this file. Returns (result, message).

    Only runs when a paired phone asks. The new file has to start cleanly
    before it replaces this one, and the old one is kept as couchpad.py.bak.
    """
    here = os.path.realpath(__file__)
    fresh = here + ".new"

    async def output_of(*cmd):
        proc = await asyncio.create_subprocess_exec(
            *cmd, stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.DEVNULL)
        try:
            out, _ = await asyncio.wait_for(proc.communicate(), 40)
        except asyncio.TimeoutError:
            proc.kill()
            return 1, b""
        return proc.returncode, out
    try:
        code, data = await output_of(
            "curl", "-fsSL", "--max-time", "30",
            "-H", "Accept: application/vnd.github.raw", url)
        if code or b"CouchPad" not in data:
            return "failed", "Couldn't download the update. Try again in a minute."
        with open(here, "rb") as f:
            if f.read() == data:
                return "same", "You already have the newest version."
        with open(fresh, "wb") as f:
            f.write(data)
        code, out = await output_of(sys.executable, fresh, "--self-test")
        if code or b"self-test ok" not in out:
            return "failed", "The new version didn't start, so I kept this one."
        with open(here, "rb") as old, open(here + ".bak", "wb") as backup:
            backup.write(old.read())
        os.replace(fresh, here)
        return "updated", "Updated. Restarting."
    except OSError:
        return "failed", "Couldn't save the update on the Mac."
    finally:
        if os.path.exists(fresh):
            os.remove(fresh)


def restart():
    args = [a for a in sys.argv[1:] if a not in ("--new-code", "--no-browser")]
    os.environ["COUCHPAD_RESTARTED"] = "1"
    os.execv(sys.executable, [sys.executable, os.path.realpath(__file__)]
             + args + ["--no-browser"])


# ------------------------------------------------------------------- server

class Server:
    def __init__(self, control, code, link, port, source=UPDATE_URL):
        self.source, self.updating = source, False
        self.control, self.code, self.link, self.port = control, code, link, port
        self.phones = 0
        try:
            self.name = subprocess.check_output(
                ["scutil", "--get", "ComputerName"], text=True).strip()
        except (OSError, subprocess.CalledProcessError):
            self.name = socket.gethostname()

    async def client(self, reader, writer):
        try:
            await self.serve(reader, writer)
        except (ConnectionError, asyncio.IncompleteReadError, asyncio.TimeoutError,
                asyncio.LimitOverrunError, ValueError):
            pass
        finally:
            writer.close()

    async def serve(self, reader, writer):
        peer = ipaddress.ip_address(writer.get_extra_info("peername")[0])
        if not (peer.is_private or peer.is_loopback):
            return  # home network only
        raw = await asyncio.wait_for(reader.readuntil(b"\r\n\r\n"), 10)
        lines = raw.decode("latin-1").split("\r\n")
        method, path = (lines[0].split(" ") + ["", ""])[:2]
        head = {}
        for line in lines[1:]:
            name, _, value = line.partition(":")
            head[name.strip().lower()] = value.strip()
        path = path.split("?")[0]

        # The QR page holds the pairing code, so only this Mac may open it.
        local = peer.is_loopback and head.get("host") == "127.0.0.1:%d" % self.port
        if method != "GET":
            await self.reply(writer, "405 Method Not Allowed", "text/plain", "")
        elif path == "/ws" and head.get("upgrade", "").lower() == "websocket":
            await self.websocket(reader, writer, head)
        elif path == "/":
            await self.reply(writer, "200 OK", "text/html; charset=utf-8",
                             PHONE_PAGE.replace("__V__", PAGE_VERSION))
        elif path == "/pair" and local:
            await self.reply(writer, "200 OK", "text/html; charset=utf-8",
                             PAIR_PAGE.replace("__QR__", qr_svg(self.link)))
        elif path == "/status" and local:
            await self.reply(writer, "200 OK", "application/json", json.dumps(
                {"connected": self.phones > 0, "trusted": self.control.dev.trusted()}))
        else:
            await self.reply(writer, "404 Not Found", "text/plain", "Not found")

    @staticmethod
    async def reply(writer, status, kind, body):
        data = body.encode()
        writer.write(("HTTP/1.1 %s\r\nContent-Type: %s\r\nContent-Length: %d\r\n"
                      "Cache-Control: no-store\r\nX-Frame-Options: DENY\r\n"
                      "Referrer-Policy: no-referrer\r\nConnection: close\r\n\r\n"
                      % (status, kind, len(data))).encode() + data)
        await writer.drain()

    @staticmethod
    async def write_frame(writer, payload, op=1):
        size = len(payload)
        head = bytes([0x80 | op]) + (bytes([size]) if size < 126
                                     else b"\x7e" + struct.pack(">H", size))
        writer.write(head + payload)
        await writer.drain()

    async def read_message(self, reader, writer):
        """Return the next text message, or None when the phone hangs up."""
        whole = b""
        while True:
            first, second = await reader.readexactly(2)
            op, size = first & 15, second & 127
            if size == 126:
                size, = struct.unpack(">H", await reader.readexactly(2))
            elif size == 127:
                size, = struct.unpack(">Q", await reader.readexactly(8))
            if not second & 128 or size + len(whole) > 200000:
                return None
            mask = await reader.readexactly(4)
            data = bytes(b ^ mask[i & 3]
                         for i, b in enumerate(await reader.readexactly(size)))
            if op == 8:
                return None
            if op == 9:
                await self.write_frame(writer, data[:125], 10)
            elif op in (0, 1):
                whole += data
                if first & 128:
                    return json.loads(whole.decode())

    async def websocket(self, reader, writer, head):
        accept = base64.b64encode(hashlib.sha1(
            (head.get("sec-websocket-key", "") +
             "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").encode()).digest()).decode()
        writer.write(("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n"
                      "Connection: Upgrade\r\nSec-WebSocket-Accept: %s\r\n\r\n"
                      % accept).encode())
        sock = writer.get_extra_info("socket")
        if sock:
            sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)

        async def tell(obj):
            await self.write_frame(writer, json.dumps(obj).encode())

        hello = await asyncio.wait_for(self.read_message(reader, writer), 10)
        given = hello.get("code") if isinstance(hello, dict) else None
        if not hmac.compare_digest(str(given).encode(), self.code.encode()):
            await asyncio.sleep(1)  # slows down guessing
            await tell({"t": "no"})
            return

        trusted = self.control.dev.trusted()
        await tell({"t": "ok", "name": self.name, "trusted": trusted,
                    "v": PAGE_VERSION})
        self.phones += 1
        print("Phone connected.", flush=True)

        async def watch_permission():
            now = trusted
            while not now:
                await asyncio.sleep(1)
                now = self.control.dev.trusted()
            if not trusted:
                await tell({"t": "ok", "name": self.name, "trusted": True})
        watcher = asyncio.ensure_future(watch_permission())
        try:
            while True:
                msg = await self.read_message(reader, writer)
                if msg is None:
                    break
                if isinstance(msg, dict) and msg.get("t") == "update":
                    if not self.updating:
                        self.updating = True
                        result, text = await fetch_update(self.source)
                        self.updating = False
                        print(text, flush=True)
                        await tell({"t": "note", "s": text, "bad": result == "failed"})
                        if result == "updated":
                            self.control.release()
                            self.control.end_gesture()
                            await asyncio.sleep(0.3)
                            restart()
                elif isinstance(msg, dict):
                    try:
                        note = await self.control.handle(msg)
                        if note:
                            await tell({"t": "note", "s": note, "bad": True})
                    except (TypeError, ValueError, OverflowError):
                        pass  # ignore a malformed message
        finally:
            watcher.cancel()
            self.phones -= 1
            self.control.release()
            self.control.end_gesture()
            print("Phone disconnected.", flush=True)


# ------------------------------------------------------------------ startup

def pairing_code(new=False):
    if not new:
        try:
            with open(CONFIG) as f:
                saved = json.load(f)["code"]
            if isinstance(saved, str) and len(saved) >= 16:
                return saved
        except (OSError, ValueError, KeyError, TypeError):
            pass
    code = secrets.token_urlsafe(16)
    fd = os.open(CONFIG, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w") as f:
        json.dump({"code": code}, f)
    return code


def wifi_address():
    for port in ("en0", "en1"):
        try:
            out = subprocess.run(["ipconfig", "getifaddr", port],
                                 capture_output=True, text=True).stdout.strip()
            if out:
                return out
        except OSError:
            break
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("192.0.2.1", 9))  # picks a network card, sends nothing
        return s.getsockname()[0]
    except OSError:
        return "127.0.0.1"
    finally:
        s.close()


async def run(args):
    if args.dry_run:
        device = DryRun()
    elif sys.platform == "darwin":
        device = MacInput()
    else:
        sys.exit("CouchPad controls a Mac. Use --dry-run to try it elsewhere.")

    link = "http://%s:%d/#%s" % (wifi_address(), args.port, pairing_code(args.new_code))
    server = Server(Controller(device), link.split("#")[1], link, args.port,
                    args.source)
    try:
        listener = await asyncio.start_server(server.client, "0.0.0.0", args.port)
    except OSError:
        sys.exit("Port %d is busy. Is CouchPad already running? "
                 "If not, try --port 8766." % args.port)

    if not device.trusted(prompt=True):
        print("\nYour Mac needs to allow this. In System Settings > Privacy & Security >\n"
              "Accessibility, turn on the app you ran this from (Terminal, iTerm, VS Code).\n"
              "If typing still does nothing afterwards, quit that app and run this again.")
    print("\nCouchPad is running. Scan the QR code, or open this on your phone:\n\n   %s\n\n"
          "Treat that link like a password. Press Ctrl+C to stop.\n" % link, flush=True)

    if sys.platform == "darwin" and not args.dry_run:
        # Keep the Mac from dozing off for as long as this is running.
        if not os.environ.get("COUCHPAD_RESTARTED"):
            subprocess.Popen(["caffeinate", "-i", "-w", str(os.getpid())])
        if not args.no_browser:
            subprocess.Popen(["open", "http://127.0.0.1:%d/pair" % args.port])
    async with listener:
        await listener.serve_forever()


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Phone keyboard and trackpad for your Mac")
    ap.add_argument("--port", type=int, default=8765)
    ap.add_argument("--no-browser", action="store_true")
    ap.add_argument("--new-code", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--source", default=UPDATE_URL, help=argparse.SUPPRESS)
    options = ap.parse_args()
    if options.self_test:
        if sys.platform == "darwin":
            MacInput().trusted()
        qr_matrix("http://192.168.100.100:8765/#" + "x" * 22)
        print("self-test ok")
        sys.exit()
    try:
        asyncio.run(run(options))
    except KeyboardInterrupt:
        print("\nStopped.")
