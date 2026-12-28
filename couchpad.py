#!/usr/bin/env python3
"""
CouchPad: use your phone as a keyboard and trackpad for your Mac.

    python3 couchpad.py

A QR code opens on the Mac's screen. Scan it with a phone on the same Wi-Fi.
Needs nothing installed beyond Python 3. Press Ctrl+C to stop.
To update: on the phone, tap Options, then Update CouchPad.
To start it by itself: on the phone, turn on Options, then Start at login.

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
import math
import os
import plistlib
import re
import secrets
import shlex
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
# Apple apps that go back with Cmd+[ and ignore the swipe signal
BRACKET_APPS = ("com.apple.systempreferences", "com.apple.AppStore", "com.apple.Music",
                "com.apple.AddressBook", "com.apple.TV", "com.apple.iBooksX",
                "com.apple.Preview")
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

    def button(self, which, down, count, flags=0):
        print("BUTTON", which, "down" if down else "up", count,
              *([hex(flags)] if flags else []), flush=True)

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

        self.spot, self.spot_time = None, 0.0   # where we last put the pointer
        self.rest = [0.0, 0.0]
        self.press_number, self.press_count, self.press_flags = 1000, 1, 0
        try:  # carry on from the real mouse's own count, so none repeat
            counter = cg.CGEventSourceCounterForEventType
            counter.restype = ctypes.c_uint32
            counter.argtypes = [ctypes.c_int32, ctypes.c_uint32]
            self.press_number += counter(1, 1) + counter(1, 3)
        except AttributeError:
            pass
        self.screens, self.screens_time = [], 0.0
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

    def _here(self):
        """The pointer's exact spot. macOS is a moment late to report a move, and
        building on an old spot loses distance, so while the phone is moving the
        pointer this goes by where it was last put. After a pause it checks, in
        case the Mac's own trackpad or a mouse moved it."""
        now = time.monotonic()
        if self.spot is None or now - self.spot_time > 0.15:
            real, spot = self._where(), self.spot
            if not spot or abs(real.x - spot.x) > 1.5 or abs(real.y - spot.y) > 1.5:
                self.spot = real
        return self.spot

    def _keep_on_screen(self, old, x, y):
        now = time.monotonic()
        if not self.screens or now - self.screens_time > 2:
            ids, count = (ctypes.c_uint32 * 16)(), ctypes.c_uint32()
            self.cg.CGGetActiveDisplayList(16, ids, ctypes.byref(count))
            self.screens = [self.cg.CGDisplayBounds(ids[i])
                            for i in range(count.value)]
            self.screens_time = now
        screens = self.screens

        def inside(r, px, py):
            return r.x <= px < r.x + r.w and r.y <= py < r.y + r.h
        if not screens or any(inside(r, x, y) for r in screens):
            return x, y
        r = next((r for r in screens if inside(r, old.x, old.y)), screens[0])
        return (min(max(x, r.x), r.x + r.w - 1), min(max(y, r.y), r.y + r.h - 1))

    def move(self, dx, dy, held):
        old = self._here()
        x, y = self._keep_on_screen(old, old.x + dx, old.y + dy)
        self.spot, self.spot_time = CGPoint(x, y), time.monotonic()
        # Games read whole steps, so carry the fractions over to the next one.
        step_x, step_y = round(dx + self.rest[0]), round(dy + self.rest[1])
        self.rest = [dx + self.rest[0] - step_x, dy + self.rest[1] - step_y]
        kind = {"left": 6, "right": 7}.get(held, 5)
        event = self.cg.CGEventCreateMouseEvent(
            None if held else self.src, kind, CGPoint(x, y),
            1 if held == "right" else 0)
        if event:
            if held:
                self._same_press(event)
            self.cg.CGEventSetIntegerValueField(event, 4, step_x)
            self.cg.CGEventSetIntegerValueField(event, 5, step_y)
        self._post(event)

    def button(self, which, down, count, flags=0):
        kind = {("left", True): 1, ("left", False): 2,
                ("right", True): 3, ("right", False): 4}[(which, down)]
        event = self.cg.CGEventCreateMouseEvent(
            None, kind, self._here(), 1 if which == "right" else 0)
        if event:
            if down:
                self.press_number += 1
                self.press_count = count
                self.press_flags = flags
            self._same_press(event)
        self._post(event)

    def _same_press(self, event):
        """macOS 27 ignores a drag or a release unless it carries the number of
        the press that started it, the way a real mouse's do."""
        self.cg.CGEventSetIntegerValueField(event, 0, self.press_number)
        self.cg.CGEventSetIntegerValueField(event, 1, self.press_count)
        if self.press_flags:  # shift-click, cmd-click, opt-drag
            self.cg.CGEventSetFlags(event, self.press_flags)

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
            self._turn_page(kind == "back")

    @staticmethod
    def front_app():
        """Bundle id of the app in front, such as com.apple.Safari, or ""."""
        try:
            front = subprocess.run(["lsappinfo", "front"], capture_output=True,
                                   text=True, timeout=1).stdout.strip()
            info = subprocess.run(["lsappinfo", "info", "-only", "bundleid", front],
                                  capture_output=True, text=True, timeout=1).stdout
        except (OSError, subprocess.SubprocessError):
            return ""
        found = re.search(r'=\s*"([\w.-]+)"', info)
        return found.group(1) if found else ""

    def _turn_page(self, back):
        app = self.front_app()
        if app.startswith(BRACKET_APPS):
            code = CHAR_KEYS["["] if back else CHAR_KEYS["]"]
            self.key(code, True, MODS["cmd"][1])
            self.key(code, False, 0)
        elif app.startswith("com.apple."):
            self._gesture_event(16, 1, whole=(115, 4 if back else 8))
            self._gesture_event(16, 4, whole=(115, 0))
        else:  # the side buttons on a mouse, which other browsers and apps use
            number = 3 if back else 4
            for kind in (25, 26):
                event = self.cg.CGEventCreateMouseEvent(
                    self.src, kind, self._here(), number)
                if event:
                    self.cg.CGEventSetIntegerValueField(event, 3, number)
                    self.cg.CGEventSetIntegerValueField(event, 1, 1)
                self._post(event)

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

class Glide:
    """Plays pointer movement back evenly, and without falling behind.

    The phone reports about 60 times a second and Wi-Fi delivers those reports
    in clumps, so moving the pointer as they arrive makes it stop and jump.
    Each report says when the finger moved, so between reports this carries on
    at the finger's speed for a moment, then eases onto the true path when the
    next one lands.
    """
    STEP = 1 / 125      # finer than most screens refresh
    LEAD = 0.004        # play this far ahead of the best Wi-Fi delivery
    AHEAD = 0.026       # the longest guess, about one late report
    FAR = 45            # and never further than this many points
    EASE = 0.015        # how gently a wrong guess is corrected
    FAST = 400          # points a second. Above this it never backs up

    def __init__(self, move):
        self.move = move
        self.path = []        # (phone time, x, y): the last few reports
        self.offset = None    # Mac time minus phone time, on a good delivery
        self.speed, self.brake = (0.0, 0.0), 0.0
        self.shown = [0.0, 0.0]   # where the pointer is on the same path
        self.slip = [0.0, 0.0]    # correction still being eased away
        self.heard = self.eased = 0.0
        self.task = None

    def add(self, dx, dy, at):
        now = time.monotonic()
        away, quiet = now - at, now - self.heard
        if self.offset is None or abs(away - self.offset) > 1:
            self.offset = away
        # Clocks drift apart slowly, so let an old best delivery fade.
        self.offset = min(away, self.offset + min(quiet, 1.0) * 0.001)
        self.heard = now
        if not self.path or not 0 < at - self.path[-1][0] < 0.08:
            self.finish()
            self.path = [(at - 0.012, 0.0, 0.0)]
            self.eased = now
        before = self.target(now)
        last = self.path[-1]
        self.path.append((at, last[1] + dx, last[2] + dy))
        while len(self.path) > 3 and at - self.path[1][0] > 0.034:
            self.path.pop(0)
        self.speed, self.brake = self.pace()
        after = self.target(now)
        self.slip[0] += before[0] - after[0]
        self.slip[1] += before[1] - after[1]
        self.play(now)
        if self.task is None or self.task.done():
            self.task = asyncio.ensure_future(self.run())

    def pace(self):
        """Speed over the newest report, and how quickly it is dropping."""
        def between(a, b):
            took = max(b[0] - a[0], 0.004)
            return (b[1] - a[1]) / took, (b[2] - a[2]) / took
        if len(self.path) < 3:  # one report says how far, not how fast
            return (0.0, 0.0), 0.0
        new = between(self.path[-2], self.path[-1])
        old = between(self.path[-3], self.path[-2])
        fast, was = math.hypot(*new), math.hypot(*old)
        gap = max((self.path[-1][0] - self.path[-3][0]) / 2, 0.004)
        return new, max(0.0, (was - fast) / gap) / max(fast, 1.0)

    async def run(self):
        while self.path:
            await asyncio.sleep(self.STEP)
            self.play(time.monotonic())

    def target(self, now):
        """Where the finger is on its path by now, partly a guess."""
        when = now - self.offset + self.LEAD
        at, x, y = self.path[-1]
        if when >= at:
            # Slow, careful movement is never guessed.
            fast = math.hypot(*self.speed)
            sure = min(1.0, max(0.0, fast - 10) / 80)
            late = min(when - at, self.AHEAD) * sure
            if self.brake:  # slowing down: stop where the finger would
                late = min(late, 1 / self.brake)
                late -= self.brake * late * late / 2
            late = min(late, self.FAR / max(fast, 1.0))
            if fast < self.FAST:  # no news: the finger stopped, so settle back
                late *= max(0.0, 1 - max(0.0, when - at - self.AHEAD) / 0.05)
            return x + self.speed[0] * late, y + self.speed[1] * late
        for older, newer in zip(self.path[-2::-1], self.path[:0:-1]):
            if when >= older[0]:
                part = (when - older[0]) / (newer[0] - older[0])
                return (older[1] + (newer[1] - older[1]) * part,
                        older[2] + (newer[2] - older[2]) * part)
        return self.path[0][1:]

    def play(self, now):
        if not self.path:
            return
        x, y = self.target(now)
        fade = math.exp(-max(now - self.eased, 0.0) / self.EASE)
        self.eased = now
        self.slip = [self.slip[0] * fade, self.slip[1] * fade]
        dx, dy = x + self.slip[0] - self.shown[0], y + self.slip[1] - self.shown[1]
        if abs(dx) + abs(dy) > 0.05:
            self.shown = [self.shown[0] + dx, self.shown[1] + dy]
            self.move(dx, dy)
        if now - self.heard > 0.1:
            self.finish()

    def finish(self):
        """Go the rest of the way at once, say for a click."""
        if self.path:
            dx = self.path[-1][1] - self.shown[0]
            dy = self.path[-1][2] - self.shown[1]
            past = dx * self.speed[0] + dy * self.speed[1] < 0
            if past and math.hypot(*self.speed) > self.FAST:
                pass  # lifted in mid flick: stay where it looks to be
            elif abs(dx) + abs(dy) > 0.05:
                self.move(dx, dy)
        self.stop()

    def stop(self):
        self.path, self.speed = [], (0.0, 0.0)
        self.shown, self.slip = [0.0, 0.0], [0.0, 0.0]


class Controller:
    """Turns messages from the phone into keyboard and mouse events."""

    def __init__(self, device):
        self.dev = device
        self.held = None
        self.held_count = 1
        self.gesture = None  # "zoom" or "rotate" while one is under way
        self.last_click = (None, 0.0, 0)
        self.held_mods, self.mod_flags = [], 0
        self.lock = asyncio.Lock()
        self.glide = Glide(lambda dx, dy: self.dev.move(dx, dy, self.held))

    async def handle(self, msg):
        kind = msg.get("t")
        async with self.lock:
            if kind != "move":
                self.glide.finish()  # arrive before clicking or typing
            if kind == "text":
                await self.type_message(msg)
            elif kind == "fix":  # autocorrect: remove some, then type some
                for _ in range(min(int(msg.get("del", 0)), 2000)):
                    await self.tap(NAMED_KEYS["backspace"])
                await self.type_message(msg)
            elif kind == "key":
                mods = [m for m in MODS if m in (msg.get("m") or [])]
                await self.combo(str(msg.get("k", "")), mods)
            elif kind == "move":
                dx, dy = self.num(msg, "dx"), self.num(msg, "dy")
                if abs(dx) + abs(dy) > 3:
                    self.last_click = (None, 0.0, 0)  # not a double click any more
                self.glide.add(dx, dy, self.num(msg, "at", 1e12) / 1000)
            elif kind == "scroll":
                self.dev.scroll(int(self.num(msg, "dx")), int(self.num(msg, "dy")))
            elif kind == "click" and not self.held:
                which = "right" if msg.get("b") == "right" else "left"
                count = self.count_click(which)
                await self.hold_mods(msg)
                self.dev.button(which, True, count, self.mod_flags)
                await asyncio.sleep(0.012)
                self.dev.button(which, False, count, self.mod_flags)
                self.free_mods()
            elif kind == "down" and not self.held:
                await self.hold_mods(msg)
                self.held = "right" if msg.get("b") == "right" else "left"
                self.held_count = self.count_click(self.held) if msg.get("c") else 1
                self.dev.button(self.held, True, self.held_count, self.mod_flags)
            elif kind == "up" and msg.get("b", self.held) == self.held:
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
    def num(msg, name, limit=4000.0):
        value = float(msg.get(name, 0))
        return max(-limit, min(limit, value)) if value == value else 0.0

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
        self.glide.finish()
        if self.held:
            self.dev.button(self.held, False, self.held_count, self.mod_flags)
            self.held = None
        self.free_mods()

    async def hold_mods(self, msg):
        """Hold shift, cmd and so on down for a click or a whole drag."""
        self.free_mods()
        for m in MODS:
            if m in (msg.get("m") or []):
                self.mod_flags |= MODS[m][1]
                self.held_mods.append(m)
                self.dev.key(MODS[m][0], True, self.mod_flags)
        if self.held_mods:
            await asyncio.sleep(0.01)

    def free_mods(self):
        while self.held_mods:
            m = self.held_mods.pop()
            self.mod_flags &= ~MODS[m][1]
            self.dev.key(MODS[m][0], False, self.mod_flags)

    async def tap(self, code, flags=0, text=None):
        self.dev.key(code, True, flags, text)
        self.dev.key(code, False, flags, text)
        await asyncio.sleep(0.003)

    async def type_message(self, msg):
        """Text from the phone goes in as one message. Chat apps send on Return,
        so line breaks inside it are Shift+Return, and Return itself is only
        pressed at the end, when the phone asks for it."""
        await self.type_text(str(msg.get("s", ""))[:20000])
        if msg.get("end"):
            await self.tap(NAMED_KEYS["return"])

    async def type_text(self, text):
        for piece in clusters(text.replace("\r\n", "\n")):
            if piece in "\n\r":
                await self.combo("return", ["shift"])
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
#app{position:fixed;top:0;left:0;right:0;height:100%;display:flex;flex-direction:column;gap:8px;padding:max(8px,env(safe-area-inset-top)) max(8px,env(safe-area-inset-right)) max(8px,env(safe-area-inset-bottom)) max(8px,env(safe-area-inset-left))}
button{font:inherit;color:inherit;background:var(--key);border:0;border-radius:9px;min-height:44px;padding:0;touch-action:none;user-select:none;-webkit-user-select:none}
button.down{background:var(--line)}
button:focus-visible,textarea:focus-visible,input:focus-visible{outline:2px solid var(--hot);outline-offset:1px}
header{display:flex;align-items:center;gap:10px;min-height:44px}
#status{flex:1;min-width:0;color:var(--dim);font-size:14px}#status.bad{color:var(--bad)}
header button{flex:none;padding:0 14px;font-size:14px}#full{width:46px;padding:0}#full:not([hidden]){display:grid;place-items:center}#full svg{width:21px;height:21px;fill:none;stroke:currentColor;stroke-width:2.8;stroke-linecap:round;stroke-linejoin:round}
#padrow{flex:1;min-height:90px;display:flex;gap:8px}
#side{flex:none;width:50px;display:flex;flex-direction:column;gap:8px;container-type:size}
#side button{flex:none;height:46px;min-height:0;padding:0;display:grid;place-items:center}#side svg{width:24px;height:24px;fill:none;stroke:currentColor;stroke-width:3.2;stroke-linecap:round;stroke-linejoin:round}
@container (max-height:215px){#side button{height:36px}}@container (max-height:165px){#side button{height:34px}}
/* shorter still, the page buttons matter more: two fingers on the pad also scroll */
@container (max-height:125px){#side #wheel{display:none}#side button{flex:1;height:auto}}@container (max-height:80px){#side svg{width:16px;height:16px}}
#wheel{flex:1;min-height:0;border-radius:14px;touch-action:none;user-select:none;-webkit-user-select:none;background:repeating-linear-gradient(var(--line) 0 3px,var(--pad) 3px 16px);box-shadow:inset 0 0 0 1px var(--line),inset 0 26px 20px -12px var(--bg),inset 0 -26px 20px -12px var(--bg)}
#wheel.down{box-shadow:inset 0 0 0 2px var(--hot),inset 0 26px 20px -12px var(--bg),inset 0 -26px 20px -12px var(--bg)}
#clicks{grid-template-columns:1fr 68px 1fr}#clicks button{min-height:50px}#clicks #keys[aria-expanded=true]{background:var(--hot);color:var(--hotink)}
#keyrows{display:none;flex-direction:column;gap:8px}.keys #keyrows{display:flex}#app.open:not(.keys) #deck{display:none}
#clicks button.down{background:var(--hot);color:var(--hotink)}
#pad{flex:1;min-width:0;background:var(--pad);border-radius:14px;position:relative;touch-action:none;user-select:none;-webkit-user-select:none;display:grid;place-items:center}
#pad p{margin:0;color:var(--dim);font-size:14px;text-align:center;line-height:1.6;pointer-events:none;padding:8px}
#pad.used p{visibility:hidden}#pad.drag{box-shadow:inset 0 0 0 2px var(--hot)}
.row{display:grid;gap:6px;grid-auto-flow:column;grid-auto-columns:1fr}
.row button{font-size:14px}.arrow{font-size:20px!important}#keyrows button{padding:0;min-width:0}#keyrows .two{font-size:min(12px,3vw);line-height:1.15}#keyrows [data-key=backspace],#keyrows [data-key=return]{font-size:min(13px,3.15vw)}
[data-theme=arcade] #keyrows .two,[data-theme=arcade] #keyrows [data-rep]:first-child,[data-theme=arcade] #keyrows [data-key=return]{font-size:min(11px,2.6vw)}[data-theme=arcade] #keyrows .mod{font-size:min(14px,3.3vw)}[data-theme=synthwave] #keyrows .two{font-size:min(11px,2.6vw)}[data-theme=synthwave] #keyrows [data-key=return],[data-theme=synthwave] #keyrows [data-key=backspace]{font-size:min(12px,2.9vw)}
.mod[data-s="1"]{box-shadow:inset 0 0 0 2px var(--hot);color:var(--hot)}
.mod[data-s="2"]{background:var(--hot);color:var(--hotink)}
#box{position:relative}
textarea{display:block;width:100%;height:36px;resize:none;border:1px solid var(--line);border-radius:10px;background:#141a18;color:var(--ink);font:inherit;font-size:16px;line-height:22px;padding:6px 12px;caret-color:var(--hot)}

#hint{position:absolute;left:21px;top:7px;color:var(--dim);pointer-events:none;font-size:16px;line-height:22px}
#send{display:none}.compose.writing #send{display:grid}
#send button:last-child{background:var(--hot);color:var(--hotink);font-weight:600}
#more{display:none;gap:12px;flex-direction:column;background:var(--pad);border-radius:14px;padding:14px}
.open #more{display:flex;flex:1;overflow:auto}.open #padrow,.open #clicks{display:none}#more [aria-pressed=true],header [aria-pressed=true],header [aria-expanded=true]{background:var(--hot);color:var(--hotink)}#more label{display:grid;grid-template-columns:110px 1fr;align-items:center;gap:10px;font-size:15px}
input[type=checkbox]{width:26px;height:26px;accent-color:var(--hot);margin:0}
input[type=range]{width:100%;height:32px;accent-color:var(--hot)}
@media (max-height:619px){#pad p{display:none}}
/* writing with the phone keyboard up: give the draft the room */
@media (max-height:520px){.compose.writing #padrow{min-height:56px}.compose.writing #clicks button{min-height:42px}.compose.writing #keyrows button{min-height:38px}.compose.writing #side{gap:5px}}
@media (max-height:360px){#padrow{min-height:60px}#clicks button{min-height:44px}#more{min-height:60px}}

/* ---- cockpit theme ----
   Font: Chakra Petch, copyright 2018 The Chakra Petch Project Authors
   (github.com/m4rc1e/Chakra-Petch), SIL Open Font License 1.1, openfontlicense.org */
@font-face{font-family:Chakra;src:url(data:font/woff2;base64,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) format("woff2");font-weight:600}
#deck{display:contents}#sky{display:none}
[data-theme=cockpit]{--bg:#dcdfd9;--pad:#eef0ea;--key:#fff;--line:#a9b2ae;--ink:#1d2b45;--dim:#46546c;--hot:#f7892f;--hotink:#1d1206;--bad:#a3241b}
[data-theme=cockpit] body{background:linear-gradient(#f3f3ec,#bcc3bf);font-family:Chakra,system-ui,sans-serif;font-weight:600}
[data-theme=cockpit] button{border:2px solid #1d2b45;border-bottom-width:5px;border-radius:9px}
[data-theme=cockpit] button.down{background:#d5dad5;border-bottom-width:2px;border-top-width:5px}
[data-theme=cockpit] #padrow{gap:18px;padding:6px 6px 0}
[data-theme=cockpit] #pad{overflow:hidden;background:#0b1a4a;border-radius:26px 26px 44px 44px;box-shadow:0 0 0 5px #2b3650,0 0 0 10px #8b9591}
[data-theme=cockpit] #sky{display:block;position:absolute;inset:0;width:100%;height:100%;pointer-events:none}
[data-theme=cockpit] #pad::after{content:"";position:absolute;inset:0;pointer-events:none;border-radius:inherit;background:linear-gradient(112deg,transparent 12%,rgba(255,255,255,.1) 12% 24%,transparent 24% 28%,rgba(255,255,255,.07) 28% 32%,transparent 32%)}
[data-theme=cockpit] #pad p{position:absolute;left:0;right:0;bottom:22px;color:#d9ffe8;text-shadow:0 1px 4px #0b1a4a}
[data-theme=cockpit] #pad.drag{box-shadow:0 0 0 5px var(--hot),0 0 0 10px #8b9591}
[data-theme=cockpit] #side{gap:11px}[data-theme=cockpit] #side button{margin:0 -5px}
[data-theme=cockpit] #wheel{background:repeating-linear-gradient(#6b7a86 0 3px,#2b3650 3px 16px);box-shadow:0 0 0 5px #8b9591,inset 0 30px 22px -10px #0c1526,inset 0 -30px 22px -10px #0c1526}
[data-theme=cockpit] #wheel.down{box-shadow:0 0 0 5px var(--hot),inset 0 30px 22px -10px #0c1526,inset 0 -30px 22px -10px #0c1526}
[data-theme=cockpit] #deck{display:flex;flex-direction:column;gap:8px;margin:6px -8px 0;padding:10px 8px;background:#1d2b45;border-bottom:7px solid #f26a1b}
[data-theme=cockpit] #deck button{border-color:#0c1526}
[data-theme=cockpit] #clicks button{background:#c9d0d6}[data-theme=cockpit] #clicks button.down{background:var(--hot)}
[data-theme=cockpit] .mod::before{content:"";display:block;width:12px;height:12px;margin:0 auto 1px;border:2px solid #1d2b45;border-radius:50%;background:#9aa5ad}
[data-theme=cockpit] .mod[data-s="1"]{color:var(--ink);box-shadow:none}[data-theme=cockpit] .mod[data-s="1"]::before{background:#ffc42e}
[data-theme=cockpit] .mod[data-s="2"]{background:#fff;color:var(--ink)}[data-theme=cockpit] .mod[data-s="2"]::before{background:#1fa65a}
[data-theme=cockpit] [data-key=backspace]{background:#c92a22;color:#fff}[data-theme=cockpit] [data-key=return]{background:#f79a2b}
[data-theme=cockpit] textarea{background:#06281c;color:#b6ffd2;border:3px solid #2b3650;padding:4px 10px;font-weight:600;caret-color:#b6ffd2}
[data-theme=cockpit] #hint{color:#8df0b6}
[data-theme=cockpit] #more{border:2px solid #1d2b45}
@media (max-height:619px){[data-theme=cockpit] #deck{gap:6px;padding:6px 8px}[data-theme=cockpit] #clicks button{min-height:44px}}
@media (min-height:620px){[data-theme=cockpit] #deck button{min-height:54px}}

/* ---- neon theme ----
   Font: Tilt Neon, copyright 2019 The Tilt Project Authors
   (github.com/googlefonts/Tilt-Fonts), SIL Open Font License 1.1, openfontlicense.org */
@font-face{font-family:Tilt;src:url(data:font/woff2;base64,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) format("woff2")}
[data-theme=neon]{--bg:#170c1f;--pad:#1d0f27;--key:rgba(20,8,26,.72);--line:#6d4585;--ink:#fff;--dim:#e6d2f2;--hot:#ffd65c;--hotink:#2a1500;--bad:#ffb9a6;
 --c:255,61,154;--t:#ffeaf4}
[data-theme=neon] body{font-family:Tilt,system-ui,sans-serif;background:
 radial-gradient(90% 34% at 50% 34%,rgba(255,61,154,.3),transparent),radial-gradient(80% 26% at 10% 88%,rgba(34,228,255,.3),transparent),radial-gradient(80% 26% at 92% 94%,rgba(255,201,40,.24),transparent),
 url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='64' height='40'%3E%3Cpath fill='%23150b1c' d='M0 0h64v40H0z'/%3E%3Crect x='1' y='1' width='62' height='18' rx='2' fill='%232a1734'/%3E%3Crect x='-31' y='21' width='62' height='18' rx='2' fill='%2325142f'/%3E%3Crect x='33' y='21' width='62' height='18' rx='2' fill='%232d1938'/%3E%3C/svg%3E")}
[data-theme=neon] button{color:var(--t);background:var(--key);border:2px solid rgb(var(--c));border-radius:14px;
 text-shadow:0 0 8px rgb(var(--c)),0 0 18px rgb(var(--c));box-shadow:0 0 14px rgba(var(--c),.55),inset 0 0 12px rgba(var(--c),.32)}
[data-theme=neon] button.down,[data-theme=neon] #clicks button.down,[data-theme=neon] button[aria-pressed=true]:not(.mod),[data-theme=neon] button[aria-expanded=true]{background:rgb(var(--c));color:#1c0a26;text-shadow:none;box-shadow:0 0 26px rgba(var(--c),.95)}
[data-theme=neon] header button,[data-theme=neon] #keys,[data-theme=neon] #send button{--c:255,201,40;--t:#fff3cc}
[data-theme=neon] #clicks [data-click],[data-theme=neon] #side button{--c:34,228,255;--t:#e6fdff}
[data-theme=neon] #status{color:#dffcff;font-size:15px;text-shadow:0 0 10px #22e4ff,0 0 20px #22e4ff}
[data-theme=neon] #status.bad{color:var(--bad);font-size:14px;text-shadow:0 0 10px #ff5a3c}
[data-theme=neon] #padrow{gap:13px;padding:4px 4px 2px}
[data-theme=neon] #pad{overflow:hidden;background:#1a0e23;border-radius:28px;box-shadow:0 0 0 2px #22e4ff,0 0 0 4px #dcfdff,0 0 0 6px #22e4ff,0 0 24px 6px rgba(34,228,255,.55)}
[data-theme=neon] #pad.drag{box-shadow:0 0 0 2px #ffc928,0 0 0 4px #fff8df,0 0 0 6px #ffc928,0 0 24px 6px rgba(255,201,40,.6)}
[data-theme=neon] #sky{display:block;position:absolute;inset:0;width:100%;height:100%;pointer-events:none}
[data-theme=neon] #pad p{position:absolute;left:0;right:0;bottom:14px;color:#ffe0ee;text-shadow:0 0 10px #ff3d9a}
[data-theme=neon] #side{gap:11px}[data-theme=neon] #side button{margin:0 -2px}
[data-theme=neon] #wheel{background:repeating-linear-gradient(#ff77b9 0 2px,rgba(255,61,154,.28) 2px 5px,transparent 5px 13px,rgba(255,61,154,.28) 13px 16px) #170b1f;border-radius:25px;box-shadow:0 0 0 2px #ff77b9,0 0 18px rgba(255,61,154,.6),inset 0 34px 22px -12px #170b1f,inset 0 -34px 22px -12px #170b1f}
[data-theme=neon] #wheel.down{box-shadow:0 0 0 3px #fff,0 0 30px rgba(255,61,154,1),inset 0 34px 22px -12px #170b1f,inset 0 -34px 22px -12px #170b1f}
[data-theme=neon] .mod[data-s="0"]{border-color:rgba(var(--c),.6)}
[data-theme=neon] .mod[data-s="1"]{--c:255,201,40;color:#fff3cc;box-shadow:0 0 22px rgba(var(--c),.9),inset 0 0 16px rgba(var(--c),.5)}
[data-theme=neon] .mod[data-s="2"]{--c:255,201,40;background:rgb(var(--c));color:#2a1500;text-shadow:none;box-shadow:0 0 26px rgba(var(--c),.95)}
[data-theme=neon] textarea{background:rgba(20,8,26,.86);border:2px solid #ffd65c;border-radius:18px;padding:5px 15px;color:#fff8df;box-shadow:0 0 16px rgba(255,201,40,.55),inset 0 0 12px rgba(255,201,40,.25);outline:0}
[data-theme=neon] textarea:focus{box-shadow:0 0 28px rgba(255,201,40,.95),inset 0 0 14px rgba(255,201,40,.35)}
[data-theme=neon] #hint{left:25px;color:#fff1c2;text-shadow:0 0 10px #ffc928}
[data-theme=neon] #more{border:2px solid #ff77b9;box-shadow:0 0 20px rgba(255,61,154,.5);background:rgba(26,13,35,.95)}
</style><link rel="stylesheet" href="/looks.css?v=__V__"></head><body><div id="app">
<header><div id="status" role="status">Connecting</div>
<button id="full" aria-label="Full screen" aria-pressed="false" hidden><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 9V4h5M15 4h5v5M20 15v5h-5M9 20H4v-5"/></svg></button><button id="mode" aria-pressed="false">Draft</button><button id="gear" aria-expanded="false">Options</button></header>
<div id="gallery" aria-label="Looks"></div>
<div id="more">
<label>Pointer speed<input id="speed" type="range" min="0.4" max="3" step="0.1"></label>
<label>Scroll speed<input id="sspeed" type="range" min="0.4" max="3" step="0.1"></label>
<label>Flick for back<input id="flick" type="checkbox"></label>
<label>Flip scroll bar<input id="flip" type="checkbox"></label>
<label>Start at login<input id="login" type="checkbox"></label>
<div class="row"><button data-combo="cmd+space">Spotlight</button><button data-combo="cmd+tab">Last app</button><button data-combo="cmd+z">Undo</button></div>
<div class="row"><button data-act="mission">All windows</button><button data-act="expose">App windows</button><button data-act="desktop">Desktop</button></div>
<div class="row"><button data-act="spaceleft">← Space</button><button data-act="spaceright">Space →</button><button data-act="apps">Apps</button><button data-act="notify">Alerts</button></div>
<div class="row"><button data-combo="cmd+a">Select all</button><button data-combo="cmd+c">Copy</button><button data-combo="cmd+v">Paste</button></div>
<p id="trip" role="status">Wi-Fi delay: checking</p>
<div class="row"><button id="dress">Change look</button></div>
<div class="row"><button id="update">Update CouchPad</button></div>
</div>
<div id="padrow"><div id="pad" role="application" aria-label="Trackpad"><canvas id="sky" aria-hidden="true"></canvas><p>Tap to click, two fingers to right-click<br>Two fingers to scroll, pinch or twist<br>Three fingers up for all windows</p></div><div id="side"><div id="wheel" role="application" aria-label="Scroll bar"></div><button data-page="back" aria-label="Back a page"><svg viewBox="0 0 24 24"><path d="M15 4l-8 8 8 8"/></svg></button><button data-page="forward" aria-label="Forward a page"><svg viewBox="0 0 24 24"><path d="M9 4l8 8-8 8"/></svg></button></div></div>
<div id="deck"><div id="clicks" class="row"><button data-click="left">Left click</button><button id="keys" aria-expanded="false" aria-controls="keyrows">Keys</button><button data-click="right">Right click</button></div>
<div id="keyrows"><div class="row"><button data-key="esc">esc</button><button data-key="tab">tab</button><button class="mod" data-mod="ctrl">ctrl</button><button class="mod" data-mod="alt">opt</button><button class="mod" data-mod="cmd">cmd</button><button class="mod" data-mod="shift">shift</button><button class="two" data-combo="cmd+shift+4" id="shot">screen<br>shot</button></div>
<div class="row"><button data-key="backspace" data-rep>delete</button><button class="arrow" data-key="left" data-rep aria-label="Left">←</button><button class="arrow" data-key="up" data-rep aria-label="Up">↑</button><button class="arrow" data-key="down" data-rep aria-label="Down">↓</button><button class="arrow" data-key="right" data-rep aria-label="Right">→</button><button data-key="return">return</button><button class="two" data-combo="shift+return">shift<br>return</button></div></div></div>
<div id="box"><textarea id="text" aria-label="Type here" autocomplete="off" autocorrect="off" autocapitalize="off" spellcheck="false"></textarea><span id="hint">Tap here to type</span></div>
<div id="send" class="row"><button data-send="">Type it</button><button data-send="&#10;">Type it + return</button></div>
</div><script>
'use strict';
const $=id=>document.getElementById(id),app=$('app'),text=$('text'),pad=$('pad'),statusEl=$('status');
const store={get(k,d){try{return localStorage.getItem(k)??d}catch(e){return d}},set(k,v){try{localStorage.setItem(k,v)}catch(e){}}};
/* look: neon, cockpit or classic. Neon is new, so everyone sees it once */
if(store.get('neon','')!=='1'){store.set('neon','1');store.set('look','neon')}
let look=store.get('look','neon');
const BARS={neon:'#170c1f',cockpit:'#f3f3ec',arcade:'#1a0f3c',synthwave:'#1a0a3c',tv:'#e59a45',mission:'#dfe3d3',mars:'#f0b27c',amazon:'#0e4a33',hawaii:'#ff8f6b',ufo:'#0b1230',cat:'#f7c9c4',dragon:'#1b0d11',pinball:'#0d0638',hole:'#2a1233',couch:'#6d1f3a',sea:'#17b3b8',aurora:'#050b26',classic:'#1d2422'};
function wear(name){if(!BARS[name])name='neon';look=name;const R=document.documentElement;R.dataset.theme=name;store.set('look',name);
  if(['neon','cockpit','classic'].includes(name))delete R.dataset.skin;else R.dataset.skin='1';
  document.querySelector('meta[name=theme-color]').content=BARS[name];
  document.querySelectorAll('[data-look]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.look===name))}
wear(look);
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
      ready=true;power(true);host=m.name;if('login' in m)$('login').checked=m.login;say(m.trusted?'Connected to '+m.name:'Allow Terminal under Accessibility on the Mac.',!m.trusted)}
    if(m.t==='login'){$('login').checked=m.on;brief(m.s,m.bad)}
    if(m.t==='pong')pong(m.n);
    if(m.t==='note')brief(m.s,m.bad);
    if(m.t==='no'){refused=true;say('Old code. Scan the QR code on your Mac again.',true)}};
  w.onclose=()=>{if(w!==ws)return;ready=false;power(false);if(refused)return;
    say('Not connected. Is CouchPad running on the Mac?',true);timer=setTimeout(connect,1500)};
}
let noteTimer;
function brief(msg,bad=true){say(msg,bad);clearTimeout(noteTimer);noteTimer=setTimeout(()=>{if(ready)say('Connected to '+host)},6000)}
function send(o){react(o);if(ready&&ws.readyState===1){ws.send(JSON.stringify(o));sent=performance.now()}}
/* Wi-Fi dozes off when it goes quiet, and the next swipe then starts late. While
   the pad is in use, and for two seconds after, small pings keep it awake. They
   also time the trip to the Mac and back, which Options shows. */
let sent=0,pinged=0,beat=0,trips=[];
function keepAwake(){if(beat)return;beat=setInterval(()=>{const now=performance.now(),open=app.classList.contains('open');
  if(!ready||document.hidden||!open&&!fingers.size&&now-when>2000){clearInterval(beat);beat=0;return}
  if(now-Math.max(sent,pinged)>45||now-pinged>400){pinged=now;ws.send(JSON.stringify({t:'ping',n:now}))}},25)}
function pong(n){trips.push(performance.now()-n);if(trips.length>60)trips.shift();
  if(!app.classList.contains('open')||trips.length<8)return;
  const q=[...trips].sort((a,b)=>a-b),ms=i=>Math.max(1,Math.round(q[i]));
  $('trip').textContent='Wi-Fi delay: usually '+ms(q.length>>1)+' ms, worst '+ms(q.length-1)+' ms'}
document.addEventListener('visibilitychange',()=>{if(!document.hidden&&!refused)connect()});
addEventListener('hashchange',()=>location.reload());

/* keep everything above the phone's keyboard */
const vv=window.visualViewport;
function fit(){if(vv){app.style.height=vv.height+'px';app.style.top=vv.offsetTop+'px';if(text.value&&composing())sizeBox()}}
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

/* full screen. Browsers only allow it right after a touch, so when it has to
   come back (after an update, or after typing) it waits for the next one. */
const root=document.documentElement,isFull=()=>!!document.fullscreenElement;
let comeBack=store.get('full','')==='1',ownExit=false;const tallest={};
function goFull(){comeBack=false;const p=root.requestFullscreen({navigationUI:'hide'});if(p)p.catch(()=>{})}
function leaveFull(){if(isFull()){const p=document.exitFullscreen();if(p)p.catch(()=>{})}}
function refull(){if(comeBack&&!isFull()&&document.activeElement!==text&&document.fullscreenEnabled)goFull()}
if(document.fullscreenEnabled){$('full').hidden=false;
  $('full').addEventListener('mousedown',e=>e.preventDefault());
  $('full').addEventListener('click',()=>{if(isFull()){store.set('full','');leaveFull()}else{store.set('full','1');goFull()}});
  document.addEventListener('fullscreenchange',()=>{const on=isFull();$('full').setAttribute('aria-pressed',on);
    if(on)ownExit=false;else if(ownExit){ownExit=false;comeBack=true}else if(!document.hidden)store.set('full','');
    /* the page has a different height now, so relearn what "no keyboard" means */
    tallest[!on]=full;full=tallest[on]||(vv?vv.height:0);shrunk=false;
    setTimeout(()=>{if(vv&&document.activeElement!==text){full=vv.height;shrunk=false}fit()},450)});
  /* some phones let the keyboard cover a full-screen page. If the page didn't
     shrink for it, step out while typing and remember that for next time */
  text.addEventListener('focus',()=>{if(!isFull())return;
    const out=()=>{if(isFull()&&document.activeElement===text){ownExit=true;leaveFull()}};
    if(store.get('covers','')==='1'){out();return}
    const was=vv?vv.height:innerHeight;
    setTimeout(()=>{if(isFull()&&document.activeElement===text&&(vv?vv.height:innerHeight)>was-100){store.set('covers','1');out()}},900)})}

/* buttons that never steal focus from the text box */
function press(el,start,end){
  /* in Options, plain taps, so a finger that lands on a button can still scroll */
  if(el.closest('#more')){el.style.touchAction='pan-y';el.addEventListener('mousedown',e=>e.preventDefault());el.addEventListener('click',()=>{start();end&&end()});return}
  el.addEventListener('touchstart',e=>{e.preventDefault();el.classList.add('down');start()},{passive:false});
  const stop=()=>{el.classList.remove('down');end&&end()};
  el.addEventListener('touchend',e=>{e.preventDefault();stop()});el.addEventListener('touchcancel',stop);
  el.addEventListener('mousedown',e=>e.preventDefault());
  el.addEventListener('click',()=>{start();end&&end()});
}

/* modifiers: tap = next key only, tap again = stay on, again = off. Clicking with
   one keeps it on, to pick several files. Or hold it down and click, like a real one */
const mods={};
const modList=()=>Object.keys(mods).filter(k=>mods[k]);
function paint(){document.querySelectorAll('.mod').forEach(b=>{b.dataset.s=mods[b.dataset.mod]||0;b.setAttribute('aria-pressed',!!mods[b.dataset.mod])})}
document.querySelectorAll('.mod').forEach(b=>press(b,()=>{const k=b.dataset.mod;mods[k]=((mods[k]||0)+1)%3;gripped[k]=1;if(!mods[k])dropMods();paint()},
  ()=>{const k=b.dataset.mod;if(gripped[k]===2){mods[k]=0;dropMods();paint()}gripped[k]=0}));
const gripped={},modName={ctrl:'ctrl',alt:'opt',cmd:'cmd',shift:'shift'};let holding=false;
function dropMods(){if(holding&&!modList().length){holding=false;if(ready)say('Connected to '+host)}}
/* the modifiers a click should carry */
function clickMods(){const on=modList();if(!on.length)return{};
  for(const k of on){mods[k]=2;if(gripped[k])gripped[k]=2}paint();
  holding=true;clearTimeout(noteTimer);say('Holding '+on.map(k=>modName[k]).join(' + ')+'. Tap it to let go.');return{m:on}}
function key(k){send({t:'key',k,m:modList()});for(const m in mods)if(mods[m]===1)mods[m]=0;paint()}

document.querySelectorAll('[data-key]').forEach(b=>{let a,r;press(b,()=>{
  const k=b.dataset.key;key(k);if(!composing())resetText();
  if('rep' in b.dataset){a=setTimeout(()=>{r=setInterval(()=>key(k),55)},380)}
},()=>{clearTimeout(a);clearInterval(r)})});
document.querySelectorAll('[data-combo]').forEach(b=>press(b,()=>{
  const p=b.dataset.combo.split('+'),k=p.pop();send({t:'key',k,m:p});if(!composing())resetText();
  /* the Mac now shows a crosshair. Make room to drag it */
  if(b.id==='shot'){text.blur();brief('Hold Left click, then drag',false)}}));

/* typing. Live mode compares the box before and after each change, so
   autocorrect, swipe typing and voice typing all reach the Mac correctly.
   Two spaces stay at the front so delete still works on an empty box. */
const BASE='  ';let before=BASE;
const seg=window.Intl&&Intl.Segmenter?new Intl.Segmenter():null;
const split=s=>seg?Array.from(seg.segment(s),x=>x.segment):Array.from(s);
const composing=()=>app.classList.contains('compose');
function resetText(){if(text.value!==BASE)text.value=BASE;before=BASE;if(document.activeElement===text)text.setSelectionRange(2,2);hint()}
/* the draft box is one line until you write, then grows to four. The send
   buttons only show while there's something to send or the keyboard is up */
function sizeBox(){const draft=composing();
  app.classList.toggle('writing',draft&&(!!text.value||document.activeElement===text));
  text.style.height='';if(!draft||!text.value)return;
  const edge=text.offsetHeight-text.clientHeight,one=text.offsetHeight;text.style.height='0';
  text.style.height=Math.max(one,Math.min(text.scrollHeight+edge,one+66))+'px';
  /* never so tall that the send buttons slide under the phone keyboard */
  const over=$('send').getBoundingClientRect().bottom-app.getBoundingClientRect().bottom+8;
  if(over>0)text.style.height=Math.max(one,text.offsetHeight-over)+'px';
  text.scrollTop=text.scrollHeight}
function hint(){sizeBox();$('hint').style.visibility=text.value.trim()||document.activeElement===text?'hidden':'visible'}
text.addEventListener('input',()=>{
  hint();if(composing())return;
  const a=split(before),b=split(text.value);let i=0;
  while(i<a.length&&i<b.length&&a[i]===b[i])i++;
  const gone=a.length-i,added=b.slice(i).join('');before=text.value;
  if(modList().length&&added&&!gone){for(const c of split(added))key(c==='\n'?'return':c);resetText();return}
  /* Return ends the message, but line breaks inside pasted text don't */
  const end=added.endsWith('\n'),s=end?added.slice(0,-1):added;
  if(gone)send({t:'fix',del:gone,s,end});else if(added)send({t:'text',s,end});
  if(added.includes('\n')||text.value.length<BASE.length)resetText();
});
text.addEventListener('focus',()=>{if(!composing()&&text.value.length<BASE.length)resetText();hint()});
text.addEventListener('blur',hint);

function setMode(draft){
  app.classList.toggle('compose',draft);
  $('mode').setAttribute('aria-pressed',draft);
  $('hint').textContent=draft?'Write it here, then send':'Tap here to type';
  text.wrap=draft?'soft':'off';text.style.overflow=draft?'auto':'hidden';
  text.spellcheck=draft;text.autocapitalize=draft?'sentences':'off';text.setAttribute('autocorrect',draft?'on':'off');
  if(draft){text.value='';hint()}else resetText();store.set('draft',draft?'1':'');
}
press($('mode'),()=>setMode(!composing()));
document.querySelectorAll('[data-send]').forEach(b=>press(b,()=>{
  if(!ready)return;const end=!!b.dataset.send,s=end?text.value.replace(/\n+$/,''):text.value;if(s||end)send({t:'text',s,end});text.value='';hint();
  /* return means you're done, so put the keyboard away */
  if(b.dataset.send)text.blur()}));
press($('gear'),()=>{if(app.classList.contains('looks')){app.classList.remove('looks');return}const o=app.classList.toggle('open');$('gear').setAttribute('aria-expanded',o);if(o){text.blur();keepAwake()}});
$('login').addEventListener('change',()=>{const on=$('login').checked;if(ready)send({t:'login',on});else $('login').checked=!on});
$('flip').checked=store.get('flip','')==='1';$('flip').addEventListener('change',()=>store.set('flip',$('flip').checked?'1':''));
$('flick').checked=store.get('flick','1')==='1';$('flick').addEventListener('change',()=>store.set('flick',$('flick').checked?'1':'0'));
press($('update'),()=>{if(ready){clearTimeout(noteTimer);say('Checking for a new version');send({t:'update'})}});
document.querySelectorAll('[data-act]').forEach(b=>press(b,()=>act(b.dataset.act)));
for(const id of['speed','sspeed']){$(id).value=store.get(id,id==='speed'?'1.3':'1.2');$(id).addEventListener('input',()=>store.set(id,$(id).value))}

/* trackpad. One gesture is picked per touch (mode) and kept until every
   finger lifts, so a scroll never turns into a zoom halfway through. */
let fingers=new Map(),most=0,began=0,travel=0,lastTap=0,armed=false,drag=false,mode='',base=null,tapTimer=0,overlay='';
let mx=0,my=0,sx=0,sy=0,zv=0,rv=0,vx=0,vy=0,when=0,frame=0,glide=0;
function act(a){send({t:'act',a});overlay=overlay===a?'':['mission','expose','desktop','apps','notify'].includes(a)?a:''}
/* the pointer. Speed is read over the last few samples instead of just one, or
   every uneven step would change how far the pointer goes. Slow fingers move it
   less than 1:1 for small targets, quick ones cover the screen. */
let track=[],moved=[0,0],stamp=0,rest=0;
function pace(s,at){track.push([s.x,s.y,at]);while(track.length>2&&at-track[1][2]>=20)track.shift();
  const a=track[0];return Math.hypot(s.x-a[0],s.y-a[1])/Math.max(at-a[2],12)}
const gain=v=>$('speed').value*(1+Math.min(1.1*v,2.6))*(1-.45*Math.exp(-v/.18));
/* sent straight away, not with the next drawing. The time goes with it so the
   Mac can play the movement back evenly when Wi-Fi delivers it in clumps */
function point(){if(!mx&&!my)return;
  send({t:'move',dx:+mx.toFixed(2),dy:+my.toFixed(2),at:+stamp.toFixed(1)});moved[0]+=mx;moved[1]+=my;steer(mx,my,0);mx=my=0}
/* on a phone that can't draw a look at full speed, the drawing holds up the
   finger too. Then, while you're touching the pad, draw every other frame */
let ticked=0,rate=16,sparse=0,skip=false;
function crowded(t){const d=t-ticked;ticked=t;if(d>0&&d<120)rate+=(d-rate)*.1;
  if(rate>21)sparse=t+4000;
  if(!fingers.size||t>sparse)return false;return skip=!skip}
function flush(){frame=0;point();
  if(zv){send({t:'zoom',p:'changed',v:+zv.toFixed(4)});zv=0}
  if(rv){send({t:'rotate',p:'changed',v:+rv.toFixed(3)});rv=0}
  const x=Math.trunc(sx),y=Math.trunc(sy);if(x||y){send({t:'scroll',dx:x,dy:y});steer(0,0,Math.abs(x)+Math.abs(y));sx-=x;sy-=y}}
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
  if(drag){drag=false;pad.classList.remove('drag');send({t:'up',b:'left'})}
  if(mode==='zoom'||mode==='rotate')send({t:mode,p:'ended'});
  fingers.clear();mode='';track=[];mx=my=sx=sy=zv=rv=0}
function dropGhosts(touches){
  const live=new Set(Array.from(touches,t=>t.identifier));let gone=false;
  for(const id of [...fingers.keys()])if(!live.has(id)){fingers.delete(id);gone=true}
  if(gone&&!fingers.size)letGo()}
addEventListener('blur',letGo);document.addEventListener('visibilitychange',letGo);
pad.addEventListener('touchstart',e=>{e.preventDefault();cancelAnimationFrame(glide);
  freeClicks(e.touches);
  const fresh=new Set(Array.from(e.changedTouches,t=>t.identifier));
  dropGhosts(Array.from(e.touches).filter(t=>!fresh.has(t.identifier)));
  const now=performance.now();
  if(!fingers.size){began=when=now;travel=0;most=0;vx=vy=0;mode='';moved=[0,0];armed=now-lastTap<260}
  for(const t of e.changedTouches)fingers.set(t.identifier,[t.clientX,t.clientY]);
  most=Math.max(most,fingers.size);base=prev=shape();track=[[base.x,base.y,e.timeStamp]];keepAwake();if(fingers.size===1&&window.scene)scene.touch(fingers);
  if(drag)return;
  if(fingers.size===2&&mode==='move')mode='';
  if(fingers.size>=3&&(!mode||mode==='scroll'&&now-began<300)){mode='multi';sx=sy=vx=vy=0}},{passive:false});
pad.addEventListener('touchmove',e=>{e.preventDefault();
  const now=performance.now(),dt=Math.max(now-when,4);when=now;
  for(const t of e.changedTouches)if(fingers.has(t.identifier))fingers.set(t.identifier,[t.clientX,t.clientY]);
  if(!fingers.size)return;
  paintLight();
  const s=shape(),n=fingers.size;let dx=s.x-prev.x,dy=s.y-prev.y;
  const px=s.x-base.x,py=s.y-base.y,pan=Math.hypot(px,py);travel+=Math.hypot(dx,dy);
  if(mode==='multi'){prev=s;if(n>=3)multi(px,py,pan,s);return}
  const v=pace(s,e.timeStamp);
  if(!mode){
    /* a finger that rests first is aiming, so the smallest nudge counts. dx is
       still the whole way from where it landed, so nothing gets lost */
    if(n===1){if(now-began>150&&!armed?pan<2:travel<7)return;if(most>1){prev=s;return}mode='move'}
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
    if(armed&&!drag){drag=true;pad.classList.add('drag');send({t:'down',b:'left',...clickMods()})}
    const k=gain(v);mx+=dx*k;my+=dy*k;stamp=e.timeStamp;prev=s;point();
    /* a finger that stops dead goes quiet, so say so or the Mac would guess on */
    clearTimeout(rest);if(v>.1)rest=setTimeout(()=>{if(fingers.size)send({t:'move',dx:0,dy:0,at:+performance.now().toFixed(1)})},36);
    return}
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
function lift(e){e.preventDefault();clearTimeout(rest);if(window.scene&&!e.targetTouches.length)scene.lift();if(e.type==='touchend')refull();
  const width=pad.clientWidth,gx=prev?prev.x-base.x:0,gy=prev?prev.y-base.y:0;
  for(const t of e.changedTouches)fingers.delete(t.identifier);
  const live=new Set(Array.from(e.touches,t=>t.identifier));
  for(const id of [...fingers.keys()])if(!live.has(id))fingers.delete(id);
  if(fingers.size){
    if(mode==='zoom'||mode==='rotate'){flush();send({t:mode,p:'ended'});mode='done'}
    else if(mode==='scroll'){finishScroll(gx,gy,width);mode='done'}
    prev=base=shape();return}
  const now=performance.now();if(frame){cancelAnimationFrame(frame);flush()}
  if(drag){drag=false;pad.classList.remove('drag');send({t:'up',b:'left'});return}
  if(e.type==='touchcancel'){
    if(mode==='zoom'||mode==='rotate')send({t:mode,p:'ended'});
    if(most>=3)brief('Your phone took that swipe. Try four fingers.');return}
  if(mode==='zoom'||mode==='rotate'){send({t:mode,p:'ended'});return}
  if(mode==='scroll'){finishScroll(gx,gy,width);return}
  /* a tap that slid a hair: put the pointer back, then click */
  const slid=mode==='move'&&most===1;
  if((!mode||mode==='multi'||slid)&&travel<9&&now-began<300){
    if(slid){mx=-moved[0];my=-moved[1];stamp=e.timeStamp;point()}tap(now)}}
function tap(now){
  if(navigator.vibrate)navigator.vibrate(8);
  if(!composing())resetText();
  if(most===1){send({t:'click',b:'left',...clickMods()});overlay='';lastTap=now}
  else if(most===2){  /* wait briefly: a second tap means smart zoom */
    if(tapTimer){clearTimeout(tapTimer);tapTimer=0;send({t:'smartzoom'})}
    else tapTimer=setTimeout(()=>{tapTimer=0;send({t:'click',b:'right',...clickMods()})},260)}
  else if(most===3)act('lookup')}
function finishScroll(gx,gy,width){
  const now=performance.now();flush();
  if($('flick').checked&&now-began<280&&Math.abs(gx)>width*.25&&Math.abs(gx)>3*Math.abs(gy)){
    vx=vy=0;send({t:gx>0?'back':'forward'});return}
  if(now-when<60)coast()}
/* keep rolling after a flick, slowing down */
function coast(){
  if(Math.hypot(vx,vy)>.25){let last=performance.now();
    const roll=t=>{const d=Math.max(0,Math.min(t-last,40));last=t;const f=Math.exp(-d/325);
      sx+=vx*d;sy+=vy*d;vx*=f;vy*=f;flush();if(Math.hypot(vx,vy)>.03)glide=requestAnimationFrame(roll)};
    glide=requestAnimationFrame(roll)}}
/* click buttons: down and up are sent separately, so holding one while
   another finger slides on the pad drags */
const clicking={};
function hold(b,on){if(!!clicking[b]===on)return;clicking[b]=on;
  if(on&&!composing())resetText();
  overlay='';send(on?{t:'down',b,c:1,...clickMods()}:{t:'up',b})}
function freeClicks(touches){for(const b in clicking)
  if(clicking[b]&&!Array.from(touches).some(t=>t.target.dataset&&t.target.dataset.click===b))hold(b,false)}
document.querySelectorAll('[data-click]').forEach(el=>press(el,()=>hold(el.dataset.click,true),()=>hold(el.dataset.click,false)));
addEventListener('blur',()=>freeClicks([]));

/* scroll bar: drag down to go down the page, flick to keep rolling */
function page(way){send({t:way});if(navigator.vibrate)navigator.vibrate(8);if(!composing())resetText()}
document.querySelectorAll('[data-page]').forEach(b=>press(b,()=>page(b.dataset.page)));
/* swiping the scroll bar sideways turns pages too: right is back, left is forward */
const wheel=$('wheel');let wid=null,wy=0,wt=0,turned=0,wx0=0,wy0=0,way='';
wheel.addEventListener('touchstart',e=>{e.preventDefault();cancelAnimationFrame(glide);
  const t=e.changedTouches[0];wid=t.identifier;wx0=t.clientX;wy=wy0=t.clientY;way='';wt=performance.now();vx=vy=0;wheel.classList.add('down')},{passive:false});
wheel.addEventListener('touchmove',e=>{e.preventDefault();
  for(const t of e.changedTouches){if(t.identifier!==wid)continue;
    const now=performance.now(),dt=Math.max(now-wt,4),d=t.clientY-wy,ax=t.clientX-wx0,ay=t.clientY-wy0;
    if(!way){if(Math.hypot(ax,ay)<8)continue;way=Math.abs(ax)>Math.abs(ay)*1.3?'page':'scroll';wy=t.clientY;wt=now;if(way==='scroll')continue}
    if(way==='page'){if(Math.abs(ax)>22){way='done';page(ax>0?'back':'forward')}continue}
    if(way==='done')continue;
    wt=now;wy=t.clientY;
    turned+=d;wheel.style.backgroundPositionY=turned%16+'px';
    const k=+$('sspeed').value*(1.6+Math.min(Math.abs(d)/dt*1.6,3))*($('flip').checked?1:-1);
    sy+=d*k;vx=0;vy=.7*vy+.3*d*k/dt;queue()}},{passive:false});
function wheelOff(e){e.preventDefault();
  if(![...e.changedTouches].some(t=>t.identifier===wid))return;
  wid=null;wheel.classList.remove('down');flush();if(e.type==='touchend'&&way==='scroll'&&performance.now()-wt<60)coast()}
wheel.addEventListener('touchend',wheelOff,{passive:false});wheel.addEventListener('touchcancel',wheelOff,{passive:false});
pad.addEventListener('touchend',lift,{passive:false});pad.addEventListener('touchcancel',lift,{passive:false});

/* the view out of the cockpit. The ship turns the way the pointer moves, so
   the stars and planets slide the other way. It draws only while something is
   happening, then coasts to a stop to save battery. */
const sky=$('sky'),pen=sky.getContext('2d');
const calm=matchMedia('(prefers-reduced-motion: reduce)');
const ship={vx:0,vy:0,px:0,py:0,roll:0,speed:0,boost:0,last:0,run:0,t:0,w:0,h:0};
const WX=1500,WY=1300,rnd=(a,b)=>a+Math.random()*(b-a);
const stars=Array.from({length:170},()=>({x:rnd(-300,300),y:rnd(-450,450),z:rnd(.25,1),c:Math.random()}));
function sprite(size,paint){const c=document.createElement('canvas');c.width=c.height=size*2;
  const g=c.getContext('2d');g.scale(2,2);g.translate(size/2,size/2);paint(g);return{c,size}}
function ball(g,r,stops){const f=g.createLinearGradient(-r*.8,-r,r*.7,r);stops.forEach((k,i)=>f.addColorStop(i/(stops.length-1),k));
  g.fillStyle=f;g.beginPath();g.arc(0,0,r,0,7);g.fill()}
function bands(g,r,list){g.save();g.beginPath();g.arc(0,0,r,0,7);g.clip();g.rotate(-.25);
  for(const[y,w,k]of list){g.strokeStyle=k;g.lineWidth=w*r;g.beginPath();g.moveTo(-r*1.2,y*r);g.quadraticCurveTo(0,(y+.3)*r,r*1.2,y*r);g.stroke()}g.restore()}
const ringed=sprite(330,g=>{const ring=(a,b)=>{g.save();g.rotate(-.42);
    for(const[k,w,q]of[['#ffe0b0',12,1.8],['#c98a78',4,1.6]]){g.strokeStyle=k;g.lineWidth=w;g.beginPath();g.ellipse(0,0,80*q,80*q*.24,0,a,b);g.stroke()}g.restore()};
  ring(Math.PI,2*Math.PI);ball(g,80,['#ffd9a1','#f28a4b','#a8386b']);
  bands(g,80,[[-.5,.17,'rgba(255,232,196,.6)'],[-.05,.15,'rgba(201,85,63,.55)'],[.4,.18,'rgba(141,44,98,.55)']]);ring(0,Math.PI)});
const ice=sprite(150,g=>{ball(g,66,['#d4fff4','#4cc3c9','#1c5f9e']);bands(g,66,[[-.45,.1,'rgba(255,255,255,.6)'],[.1,.16,'rgba(255,255,255,.3)'],[.55,.1,'rgba(20,70,130,.45)']])});
const moon=sprite(80,g=>{ball(g,32,['#fff','#c3cfe4','#7486ab']);g.fillStyle='rgba(80,96,135,.4)';
  for(const[x,y,q]of[[-9,-8,7],[11,5,9],[-6,14,5],[12,-15,4]]){g.beginPath();g.arc(x,y,q,0,7);g.fill()}});
const sun=sprite(300,g=>{const f=g.createRadialGradient(0,0,10,0,0,150);f.addColorStop(0,'#fffbe0');f.addColorStop(.16,'#ffe27a');f.addColorStop(.2,'rgba(255,190,90,.5)');f.addColorStop(1,'rgba(255,150,60,0)');
  g.fillStyle=f;g.fillRect(-150,-150,300,300)});
const worlds=[{s:sun,x:-560,y:-420,d:.22},{s:moon,x:-105,y:-130,d:.34},{s:ringed,x:62,y:-30,d:.5},{s:ice,x:560,y:330,d:.44},{s:moon,x:420,y:-480,d:.3},{s:ice,x:-480,y:260,d:.36}];
const wrap=(v,m)=>((v+m/2)%m+m)%m-m/2;
function draw(k){const{w,h}=ship,R=Math.hypot(w,h)/2+20,g=pen;
  g.setTransform(ship.dpr,0,0,ship.dpr,0,0);
  const bg=g.createLinearGradient(0,0,w*.4,h);bg.addColorStop(0,'#0b1a4a');bg.addColorStop(.6,'#24408f');bg.addColorStop(1,'#3d6fc0');
  g.fillStyle=bg;g.fillRect(0,0,w,h);g.save();g.translate(w/2,h/2);g.rotate(ship.roll);g.lineCap='round';
  const turnX=ship.vx*k,turnY=ship.vy*k,go=ship.speed*k;
  for(const s of stars){let ox=s.x,oy=s.y;
    if(k){const grow=s.z/Math.max(s.z-go,.02);s.z-=go;s.x=(s.x-turnX/(.5+s.z))*grow;s.y=(s.y-turnY/(.5+s.z))*grow;
      const outX=Math.abs(s.x)>R,outY=Math.abs(s.y)>R;
      if(s.z<.08||outX||outY){
        /* turned out of view: come in from the other side. Flown past: start far away */
        const panX=outX&&Math.abs(turnX)/(.5+s.z)>Math.abs(s.x)*(grow-1),panY=outY&&Math.abs(turnY)/(.5+s.z)>Math.abs(s.y)*(grow-1);
        if(panX&&s.x*turnX<0){s.x=-Math.sign(s.x)*R*.97;s.y=rnd(-R,R)}
        else if(panY&&s.y*turnY<0){s.y=-Math.sign(s.y)*R*.97;s.x=rnd(-R,R)}
        else{s.x=rnd(-R,R);s.y=rnd(-R,R)}
        s.z=rnd(.45,1);ox=s.x;oy=s.y}}
    g.strokeStyle=s.c>.85?'#ffd9a1':s.c>.7?'#a9d6ff':'#fff';g.globalAlpha=Math.min(1,1.25-s.z*.7);g.lineWidth=3.6-s.z*2.2;
    g.beginPath();g.moveTo(s.x-(s.x-ox)*3/(k||1),s.y-(s.y-oy)*3/(k||1));g.lineTo(s.x+.01,s.y);g.stroke()}
  g.globalAlpha=1;
  for(const o of worlds){if(k){o.x=wrap(o.x-turnX*o.d,WX);o.y=wrap(o.y-turnY*o.d,WY)}
    const q=o.s.size;if(Math.abs(o.x)<R+q/2&&Math.abs(o.y)<R+q/2)g.drawImage(o.s.c,o.x-q/2,o.y-q/2,q,q)}
  g.restore();
  const cx=w/2+ship.vx*1.6,cy=h/2+ship.vy*1.6;
  g.strokeStyle='#7dffb0';g.lineWidth=2;g.beginPath();g.arc(cx,cy,20,0,7);
  for(const[a,b]of[[0,-1],[0,1],[-1,0],[1,0]]){g.moveTo(cx+a*13,cy+b*13);g.lineTo(cx+a*30,cy+b*30)}g.stroke()}
function fly(t){if(crowded(t)){ship.run=requestAnimationFrame(fly);return}const k=Math.min((t-ship.t)/16.7,3);ship.t=t;
  const cap=v=>Math.max(-20,Math.min(20,v)),busy=t-ship.last<700;
  ship.vx+=(cap(ship.px*1.1/k)-ship.vx)*Math.min(1,.2*k);ship.vy+=(cap(ship.py*1.1/k)-ship.vy)*Math.min(1,.2*k);ship.px=ship.py=0;
  ship.boost*=Math.pow(.92,k);
  const want=(busy?.0035:0)+Math.hypot(ship.vx,ship.vy)*.0006+Math.min(ship.boost,60)*.0005;
  ship.speed+=(want-ship.speed)*Math.min(1,.08*k);ship.roll+=(ship.vx*.012-ship.roll)*Math.min(1,.12*k);
  draw(k);
  ship.run=look==='cockpit'&&!document.hidden&&(busy||ship.speed>.0002||Math.abs(ship.roll)>.002)?requestAnimationFrame(fly):0}
function steer(dx,dy,scroll){if(look!=='cockpit'||calm.matches)return;
  ship.px+=dx;ship.py+=dy;ship.boost+=scroll*.4;ship.last=performance.now();
  if(!ship.run){ship.t=performance.now()-16;ship.run=requestAnimationFrame(fly)}}
function glass(){const w=pad.clientWidth,h=pad.clientHeight;if(!w||!h)return;if(window.scene&&scene.size(w,h))return;if(look==='neon'&&w&&h){hang(w,h);return}
  if(look!=='cockpit'||!w||!h)return;
  const d=Math.min(devicePixelRatio||1,2);if(ship.w===w&&ship.h===h&&ship.dpr===d&&!ship.stale)return;
  ship.w=w;ship.h=h;ship.dpr=d;ship.stale=false;sky.width=w*d;sky.height=h*d;draw(0)}
/* the neon sign. It lights up when the Mac is connected and goes dark when it
   isn't. Fingers leave trails of light, clicks make it flicker, scrolling
   chases the arcs, and typing flashes the letters one by one. */
const WORD='CouchPad',PINK=['#ff3d9a','#ffe3f1'],CYAN=['#22e4ff','#e4fdff'],GOLD=['#ffc928','#fff6d4'];
const SOFA='M92 284v-50q0-32 32-32h142q32 0 32 32v50M92 340q-32 0-32-27t29-27 29 27v26h154v-26q0-27 29-27t29 27-32 27v32H92zM195 206v128M112 374v14M278 374v14';
const ARCS=['M174 170q21-19 42 0','M150 152q45-40 90 0','M128 130q67-58 134 0'];
const sign={w:0,h:0,run:0,on:0,want:0,since:0,layers:null,trails:new Map(),flash:0,buzz:0,chase:0,spin:0,letter:-1,glow:0,letters:[],scale:1};
function layer(paint){const c=document.createElement('canvas');c.width=sign.w*sign.d;c.height=sign.h*sign.d;const g=c.getContext('2d');g.scale(sign.d,sign.d);paint(g);return c}
function tube(g,path,ink,w){g.lineCap=g.lineJoin='round';
  g.shadowColor=ink[0];g.strokeStyle=ink[0];g.lineWidth=w;g.shadowBlur=26*sign.d;g.stroke(path);g.shadowBlur=12*sign.d;g.stroke(path);
  g.shadowBlur=0;g.strokeStyle=ink[1];g.lineWidth=w*.34;g.stroke(path)}
function wash(g,x,y,rx,ry,rgb,a){g.save();g.translate(x,y);g.scale(1,ry/rx);const f=g.createRadialGradient(0,0,0,0,0,rx);f.addColorStop(0,`rgba(${rgb},${a})`);f.addColorStop(1,`rgba(${rgb},0)`);g.fillStyle=f;g.fillRect(-rx,-rx,rx*2,rx*2);g.restore()}
function hang(w,h){
  const d=Math.min(devicePixelRatio||1,2);if(sign.w===w&&sign.h===h&&sign.d===d)return;
  Object.assign(sign,{w,h,d});sky.width=w*d;sky.height=h*d;
  /* a short pad gets only the couch, a tall one gets the whole sign */
  const tall=h>300,box=tall?[104,474]:[196,392],roomy=h>450,k=Math.min((w-36)/286,(h-(roomy?96:26))/(box[1]-box[0]),1.3);
  const place=g=>{g.translate(w/2,(roomy?(h-62):h)/2);g.scale(k,k);g.translate(-195,-(box[0]+box[1])/2)};
  const sofa=new Path2D(SOFA),arcs=ARCS.map(a=>new Path2D(a));
  const word=(g,fill)=>{g.font='54px Tilt, system-ui, sans-serif';g.textAlign='center';g.textBaseline='alphabetic';fill(g)};
  const base=layer(g=>{g.fillStyle='#120918';g.fillRect(0,0,w,h);
    const tone=['#291634','#24132e','#2d1938','#261530'];
    for(let y=0,n=0;y<h;y+=20,n++)for(let x=n%2?-32:0,m=0;x<w;x+=64,m++){g.fillStyle=tone[(n*3+m*5+(n*m)%3)%4];g.beginPath();g.rect(x+1,y+1,62,18);g.fill()}
    place(g);g.lineCap=g.lineJoin='round';g.strokeStyle='#5b4166';g.lineWidth=5;g.stroke(sofa);if(tall){arcs.forEach(a=>g.stroke(a));word(g,()=>{g.fillStyle='#5b4166';g.fillText(WORD,195,458)})}});
  const couch=layer(g=>{wash(g,w/2,h*.45,w*.75,h*.5,'255,61,154',.42);place(g);tube(g,sofa,PINK,7)});
  const waves=tall?arcs.map((a,i)=>layer(g=>{if(!i)wash(g,w/2,h*.16,w*.6,h*.24,'255,201,40',.2);place(g);tube(g,a,GOLD,6)})):[];
  const name=tall?layer(g=>{wash(g,w/2,h*.78,w*.8,h*.26,'34,228,255',.34);place(g);word(g,()=>{g.shadowColor=CYAN[0];g.fillStyle=CYAN[0];g.shadowBlur=30*d;g.fillText(WORD,195,458);g.shadowBlur=12*d;g.fillText(WORD,195,458);g.shadowBlur=3*d;g.fillStyle=CYAN[1];g.fillText(WORD,195,458);g.shadowBlur=0});
    const all=g.measureText(WORD).width;sign.letters=[...WORD].map((c,i)=>{const a=g.measureText(WORD.slice(0,i)).width,b=g.measureText(WORD.slice(0,i+1)).width,mid=(roomy?(h-62):h)/2,X=v=>w/2+(v-all/2)*k;return[X(a),mid+(458-48-(box[0]+box[1])/2)*k,X(b)-X(a),64*k]})}):null;
  sign.layers={base,couch,waves,name};light(performance.now())}
/* how bright a tube is while the sign warms up or buzzes */
function warm(t,late){const a=t-sign.since-late;if(!sign.want)return Math.max(0,Math.min(sign.on,sign.on-a/220));
  if(calm.matches||a>720)return 1;if(a<0)return 0;return a<70?.7:a<150?.08:a<210?.85:a<330?.15:a<390?1:a<450?.45:1}
function light(t){const{layers:l,w,h,d}=sign;if(!l)return;const g=pen;
  g.setTransform(1,0,0,1,0,0);g.globalCompositeOperation='source-over';g.globalAlpha=1;g.drawImage(l.base,0,0);
  const b=t-sign.buzz,dip=calm.matches||b>260?1:b<45?.25:b<90?1:b<140?.4:b<180?1:.75;
  const show=(c,a)=>{if(a>.01){g.globalAlpha=Math.min(1,a);g.drawImage(c,0,0)}};
  show(l.couch,warm(t,0)*dip);
  const moving=Math.min(1,sign.spin);
  l.waves.forEach((c,i)=>show(c,warm(t,260+i*90)*(1-moving*(.5-.5*Math.cos(sign.chase-i*2.1)))));
  if(l.name)show(l.name,warm(t,520));
  g.globalCompositeOperation='lighter';
  if(sign.flash>.02)show(l.couch,sign.flash*.8);
  if(l.name&&sign.glow>.02&&sign.letter>=0){const q=sign.letters[sign.letter%WORD.length];
    g.save();g.beginPath();g.rect(q[0]*d,q[1]*d,q[2]*d,q[3]*d);g.clip();show(l.name,sign.glow);show(l.name,sign.glow*.6);g.restore()}
  g.setTransform(d,0,0,d,0,0);g.lineCap=g.lineJoin='round';
  for(const[id,q]of sign.trails){while(q.length&&t-q[0].t>620)q.shift();if(!q.length){sign.trails.delete(id);continue}
    for(const[wide,a,white]of[[24,.13,0],[11,.3,0],[4,1,1]])for(let i=1;i<q.length;i++){const p=q[i-1],o=q[i],life=1-(t-o.t)/620;if(life<=0)continue;
      g.globalAlpha=a*life;g.strokeStyle=white?'#fff':`hsl(${(o.c*.55+318)%360} 100% 60%)`;g.lineWidth=wide*(.35+.65*life);g.beginPath();g.moveTo(p.x,p.y);g.lineTo(o.x,o.y);g.stroke()}
    const e=q[q.length-1],life=1-(t-e.t)/620;for(const[r,a]of[[20,.16],[11,.3],[4.5,1]]){g.globalAlpha=a*life;g.fillStyle=r<5?'#fff':`hsl(${(e.c*.55+318)%360} 100% 62%)`;g.beginPath();g.arc(e.x,e.y,r,0,7);g.fill()}}
  g.globalAlpha=1;g.globalCompositeOperation='source-over'}
function shine(t){if(crowded(t)){sign.run=requestAnimationFrame(shine);return}const k=Math.min((t-sign.last)/16.7,3);sign.last=t;
  sign.flash*=Math.pow(.88,k);sign.glow*=Math.pow(.9,k);sign.spin*=Math.pow(.95,k);
  light(t);
  const warming=t-sign.since<1700,go=warming||t-sign.buzz<300||sign.trails.size||sign.flash>.02||sign.glow>.02||sign.spin>.02;
  if(!warming)sign.on=sign.want;
  sign.run=look==='neon'&&!document.hidden&&go?requestAnimationFrame(shine):0}
function wake(){if(look!=='neon'||sign.run||document.hidden)return;sign.last=performance.now()-16;sign.run=requestAnimationFrame(shine)}
function power(on){if(window.scene)scene.power(on);if(sign.want===+on)return;sign.on=sign.want;sign.want=+on;sign.since=performance.now();wake()}
function paintLight(){if(window.scene)scene.touch(fingers);if(look!=='neon'||calm.matches)return;const r=pad.getBoundingClientRect(),t=performance.now();
  for(const[id,f]of fingers){let q=sign.trails.get(id);if(!q||t-q[q.length-1]?.t>200)sign.trails.set(id,q=[]);
    const x=f[0]-r.left,y=f[1]-r.top,e=q[q.length-1];if(e&&Math.hypot(x-e.x,y-e.y)<2)continue;
    q.push({x,y,t,c:e?e.c+Math.hypot(x-e.x,y-e.y):0})}
  wake()}
function react(o){if(ready&&window.scene)scene.act(o);if(look!=='neon'||!ready)return;
  if(o.t==='click'||o.t==='down'){sign.flash=1;sign.buzz=performance.now()}
  else if(o.t==='scroll'){sign.spin=1;sign.chase-=(o.dy||o.dx)*.035}
  else if(o.t==='text'||o.t==='fix'||o.t==='key'){sign.letter++;sign.glow=1;if(sign.layers&&!sign.layers.name)sign.flash=.35}
  else if(o.t==='act'||o.t==='back'||o.t==='forward'){sign.spin=1;sign.chase+=o.t==='back'?-2:2;sign.flash=.6}
  else return;
  if(calm.matches)sign.buzz=sign.spin=0;wake()}
/* every so often, the sign buzzes by itself */
setInterval(()=>{if(look==='neon'&&ready&&!calm.matches&&!document.hidden&&Math.random()<.35){sign.buzz=performance.now();wake()}},4000);
document.addEventListener('visibilitychange',()=>{if(document.hidden){cancelAnimationFrame(sign.run);sign.run=0}else wake()});
if(document.fonts)document.fonts.load('54px Tilt',WORD).then(()=>{if(look==='neon'){sign.w=0;glass()}});
new ResizeObserver(glass).observe(pad);
document.addEventListener('visibilitychange',()=>{if(document.hidden){cancelAnimationFrame(ship.run);ship.run=0}});
function choose(name){cancelAnimationFrame(sign.run);sign.run=0;cancelAnimationFrame(ship.run);ship.run=0;wear(name);
  app.classList.remove('looks','open');$('gear').setAttribute('aria-expanded',false);ship.stale=true;sign.w=0;glass();if(window.dressed)dressed();if(name==='neon'&&ready){sign.on=0;sign.since=performance.now();sign.want=1;wake()}}
$('dress').addEventListener('click',()=>{app.classList.add('looks');$('gallery').scrollTop=0;if(window.openGallery)openGallery()});

/* the esc, arrow and shortcut keys stay folded away until asked for */
function showKeys(on){app.classList.toggle('keys',on);$('keys').setAttribute('aria-expanded',on);store.set('keys',on?'1':'');
  if(!on){for(const m in mods)mods[m]=0;dropMods();paint()}}
press($('keys'),()=>showKeys(!app.classList.contains('keys')));
showKeys(store.get('keys','')==='1');
setMode(!!store.get('draft',''));paint();connect();
</script><script src="/looks.js?v=__V__"></script></body></html>"""


LOOKS_CSS = r"""@font-face{font-family:look-arcade;src:url(/font/arcade) format("woff2")}
@font-face{font-family:look-synthwave;src:url(/font/synthwave) format("woff2")}
@font-face{font-family:look-tv;src:url(/font/tv) format("woff2")}
@font-face{font-family:look-mission;src:url(/font/mission) format("woff2")}
@font-face{font-family:look-mars;src:url(/font/mars) format("woff2")}
@font-face{font-family:look-amazon;src:url(/font/amazon) format("woff2")}
@font-face{font-family:look-hawaii;src:url(/font/hawaii) format("woff2")}
@font-face{font-family:look-ufo;src:url(/font/ufo) format("woff2")}
@font-face{font-family:look-cat;src:url(/font/cat) format("woff2")}
@font-face{font-family:look-dragon;src:url(/font/dragon) format("woff2")}
@font-face{font-family:look-pinball;src:url(/font/pinball) format("woff2")}
@font-face{font-family:look-hole;src:url(/font/hole) format("woff2")}
@font-face{font-family:look-couch;src:url(/font/couch) format("woff2")}
@font-face{font-family:look-sea;src:url(/font/sea) format("woff2")}
@font-face{font-family:look-aurora;src:url(/font/aurora) format("woff2")}
/* ---- shared by the animated looks: each one only sets colors and shapes ---- */
[data-skin] body{background:var(--wall);font-family:var(--face),system-ui,sans-serif}
[data-skin] #sky{display:block;position:absolute;inset:0;width:100%;height:100%;pointer-events:none}
[data-skin] #pad{overflow:hidden;background:var(--bg);border-radius:var(--round,22px);box-shadow:0 0 0 4px var(--edge),0 0 0 8px var(--rim)}
[data-skin] #pad.drag{box-shadow:0 0 0 4px var(--hot),0 0 0 8px var(--rim)}
[data-skin] #pad p{display:none}
[data-skin] #padrow{gap:17px;padding:6px 6px 4px}[data-skin] #side{gap:12px}[data-skin] #side button{margin:0 -4px}
[data-skin] button{color:var(--btxt);background:var(--key);border:2px solid var(--edge);border-bottom-width:5px;border-radius:var(--br,11px);font-size:var(--fs,15px)}
[data-skin] button.down{background:var(--hot);color:var(--hotink);border-top-width:5px;border-bottom-width:2px}
[data-skin] header [aria-pressed=true],[data-skin] header [aria-expanded=true],[data-skin] #more [aria-pressed=true],[data-skin] #clicks #keys[aria-expanded=true]{background:var(--hot);color:var(--hotink)}
[data-skin] #status{color:var(--ink);font-size:16px;line-height:1.15}[data-skin] #status.bad{color:var(--bad);font-size:14px}
[data-skin] #clicks [data-click=left]{background:var(--left,var(--key));color:var(--ltxt,var(--btxt))}
[data-skin] #clicks [data-click=right]{background:var(--right,var(--key));color:var(--rtxt,var(--btxt))}
[data-skin] #clicks button.down{background:var(--hot);color:var(--hotink)}
[data-skin] #wheel{border-radius:var(--br2,16px);background:repeating-linear-gradient(var(--grip) 0 4px,var(--groove) 4px 16px);box-shadow:0 0 0 4px var(--edge),inset 0 28px 20px -12px var(--groove),inset 0 -28px 20px -12px var(--groove)}
[data-skin] #wheel.down{box-shadow:0 0 0 4px var(--hot),inset 0 28px 20px -12px var(--groove),inset 0 -28px 20px -12px var(--groove)}
[data-skin] .mod[data-s="1"]{color:var(--btxt);box-shadow:0 0 0 3px var(--hot)}
[data-skin] .mod[data-s="2"]{background:var(--hot);color:var(--hotink)}
[data-skin] textarea{background:var(--slate);color:var(--chalk);border:3px solid var(--edge);border-radius:var(--br,11px);padding:4px 11px;caret-color:var(--chalk)}
/* plain letters where you type, so capitals and symbols are never in doubt */
[data-skin] textarea,[data-skin] #hint{font-family:system-ui,sans-serif;font-weight:500}
[data-skin] #hint{color:var(--chalk);opacity:.85}
[data-skin] #more{background:var(--panel);color:var(--pink);border:3px solid var(--edge)}
[data-skin] #send button:last-child{background:var(--hot);color:var(--hotink)}
[data-theme=arcade]{--face:look-arcade;--bg:#0b0716;--wall:#1a0f3c url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='120' height='120'%3E%3Cg fill='none' stroke-width='5' stroke-linecap='round'%3E%3Cpath stroke='%23ff5fa2' d='M12 22q12-14 22 0t22 0'/%3E%3Cpath stroke='%2319c9b7' d='M84 30l18 18'/%3E%3Cpath stroke='%23ffd23e' d='M30 84a12 12 0 1 0 .1 0z'/%3E%3Cpath stroke='%23ff6a2b' d='M78 88l14 20 12-22z'/%3E%3C/g%3E%3C/svg%3E");--edge:#0c0522;--rim:#ff6a2b;--key:#4a2a9c;--btxt:#fff;--hot:#ffd23e;--hotink:#2a1200;--ink:#fff;--bad:#ffd0b8;--left:#ffd23e;--ltxt:#2a1200;--right:#2f86e0;--rtxt:#04142c;--slate:#07061a;--chalk:#7dff6a;--panel:#24124f;--pink:#fff;--grip:#ffd23e;--groove:#24124f;--fs:16px;--dim:#d8ccff}
[data-theme=synthwave]{--face:look-synthwave;--bg:#12062f;--wall:linear-gradient(#1a0a3c,#4a1168 55%,#a1236f);--edge:#ff4fd8;--rim:#2ff3ff;--key:#200c45;--btxt:#ffe6fb;--hot:#2ff3ff;--hotink:#04202a;--ink:#c9fbff;--bad:#ffd2b8;--slate:#12062f;--chalk:#8ff7ff;--panel:#1a0a3c;--pink:#ffe6fb;--grip:#ff4fd8;--groove:#200c45;--fs:13px;--dim:#e3c8ff}
[data-theme=tv]{--face:look-tv;--bg:#d98a3d;--wall:repeating-linear-gradient(90deg,#c4642c 0 22px,#e59a45 22px 44px,#f0c069 44px 66px,#e59a45 66px 88px);--edge:#3b2013;--rim:#f6e3bd;--key:#f8e8c8;--btxt:#3b2013;--hot:#2f9c95;--hotink:#041a18;--ink:#2b1409;--bad:#5a0d0a;--slate:#2a1a14;--chalk:#ffe3ab;--panel:#6b2f1d;--pink:#fff0d2;--grip:#f0c069;--groove:#5a2a16;--dim:#ffe3ab}
[data-theme=tv] #status,[data-theme=arcade] #status,[data-theme=amazon] #status,[data-theme=hawaii] #status,[data-theme=cat] #status{background:var(--tag);border-radius:12px;padding:7px 11px;flex:0 1 auto;margin-right:auto}
[data-theme=arcade] #status{font-size:14px}
[data-theme=tv]{--tag:#f8e8c8}[data-theme=arcade]{--tag:#0c0522}[data-theme=amazon]{--tag:#06261a}[data-theme=hawaii]{--tag:#fff1d6}[data-theme=cat]{--tag:#fff8ec}
[data-theme=mission]{--face:look-mission;--bg:#22424c;--wall:linear-gradient(#dfe3d3,#aab5a5);--edge:#17323b;--rim:#8fa19a;--key:#f6f4e4;--btxt:#17323b;--hot:#ffb52e;--hotink:#221500;--ink:#17323b;--bad:#8c1c10;--left:#2f9c62;--ltxt:#03150b;--right:#e2553f;--rtxt:#1c0402;--slate:#0a1f1c;--chalk:#8df0a8;--panel:#22424c;--pink:#f1f4e6;--grip:#dfe3d3;--groove:#17323b;--fs:14px;--br:7px;--dim:#d5dfd3}
[data-theme=mars]{--face:look-mars;--bg:#b5532d;--wall:linear-gradient(#f0b27c,#cf6b3b 45%,#8a3520);--edge:#3a170d;--rim:#f4ede2;--key:#f4ede2;--btxt:#3a170d;--hot:#f2b71f;--hotink:#2a1400;--ink:#3a170d;--bad:#5a0b04;--slate:#2b120b;--chalk:#ffd9a8;--panel:#6e2a17;--pink:#fff0de;--grip:#f4ede2;--groove:#5b2412;--fs:14px;--dim:#ffd9b8}
[data-theme=amazon]{--face:look-amazon;--bg:#0f3d2c;--wall:#0e4a33 url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='140' height='120'%3E%3Cg fill='%23176344'%3E%3Cpath d='M10 60Q30 10 70 20 60 64 10 60zM80 110q0-46 50-50-2 44-50 50z'/%3E%3C/g%3E%3Cg fill='none' stroke='%230e4a33' stroke-width='3'%3E%3Cpath d='M10 60L64 26M80 110l44-44'/%3E%3C/g%3E%3C/svg%3E");--edge:#06261a;--rim:#7a4a24;--key:#f3e9c4;--btxt:#12402c;--hot:#ffc72e;--hotink:#2a1a00;--ink:#f4ffd9;--bad:#ffdcb0;--left:#ff7a4a;--ltxt:#2a0900;--right:#38b6e8;--rtxt:#02202c;--slate:#06261a;--chalk:#d4ff9a;--panel:#0b3524;--pink:#f4ffd9;--grip:#8fce5a;--groove:#0b3524;--fs:16px;--dim:#d5efbf}
[data-theme=hawaii]{--face:look-hawaii;--bg:#12879c;--wall:#ff8f6b url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='150' height='150'%3E%3Cdefs%3E%3Cg id='f'%3E%3Cg fill='%23ffb199'%3E%3Ccircle cy='-17' r='14'/%3E%3Ccircle cx='16' cy='-5' r='14'/%3E%3Ccircle cx='10' cy='14' r='14'/%3E%3Ccircle cx='-10' cy='14' r='14'/%3E%3Ccircle cx='-16' cy='-5' r='14'/%3E%3C/g%3E%3Cpath d='M0 0L16-22' stroke='%23ff7a5c' stroke-width='4'/%3E%3C/g%3E%3C/defs%3E%3Cuse href='%23f' x='38' y='42'/%3E%3Cuse href='%23f' x='112' y='110'/%3E%3C/svg%3E");--edge:#7a1f45;--rim:#fff1d6;--key:#fff6e6;--btxt:#7a1f45;--hot:#ffc22e;--hotink:#3a1500;--ink:#4d0f2b;--bad:#5a0416;--left:#19b3b0;--ltxt:#02211f;--right:#ff5f86;--rtxt:#2c0010;--slate:#0f5f78;--chalk:#fff;--panel:#0f6f86;--pink:#fff;--grip:#fff6e6;--groove:#12879c;--fs:16px;--dim:#fff}
[data-theme=ufo]{--face:look-ufo;--bg:#101a3a;--wall:linear-gradient(#0b1230,#1f3a63 60%,#27563f);--edge:#7dff6a;--rim:#1b2b57;--key:#16234a;--btxt:#dcffd6;--hot:#c4ff3c;--hotink:#14240a;--ink:#dcffd6;--bad:#ffd2b8;--slate:#0b1230;--chalk:#a8ff8f;--panel:#101a3a;--pink:#e9ffe4;--grip:#7dff6a;--groove:#16234a;--fs:18px;--dim:#c5e8c8}
[data-theme=cat]{--face:look-cat;--bg:#f2a65a;--wall:#f7c9c4 url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='80' height='80'%3E%3Cpath fill='%23fbe3d8' d='M0 0h40v40H0zM40 40h40v40H40z'/%3E%3Cg fill='%23e99a9c'%3E%3Ccircle cx='60' cy='23' r='6'/%3E%3Ccircle cx='51' cy='14' r='3'/%3E%3Ccircle cx='57' cy='9' r='3'/%3E%3Ccircle cx='65' cy='9' r='3'/%3E%3Ccircle cx='70' cy='15' r='3'/%3E%3C/g%3E%3C/svg%3E");--edge:#6b3216;--rim:#fff3e2;--key:#fff8ec;--btxt:#6b3216;--hot:#ff9db0;--hotink:#4a0d1c;--ink:#5a2811;--bad:#8c1020;--slate:#fff8ec;--chalk:#6b3216;--panel:#f6b776;--pink:#4a2110;--grip:#ffd9a8;--groove:#c96f2e;--br:18px;--br2:25px;--round:34px;--dim:#5a2811}
[data-theme=dragon]{--face:look-dragon;--bg:#170a0c;--wall:radial-gradient(120% 40% at 50% 104%,#ff6a1c,#8a1f10 45%,transparent 75%),linear-gradient(#1b0d11,#2b1015);--edge:#c98a2b;--rim:#3a1a14;--key:#33171a;--btxt:#ffe2b0;--hot:#ff8a2b;--hotink:#210900;--ink:#ffdfa8;--bad:#ffc4a8;--slate:#170a0c;--chalk:#ffcf8a;--panel:#26100f;--pink:#ffe9c9;--grip:#c98a2b;--groove:#33171a;--fs:16px;--dim:#f0cfa0}
[data-theme=pinball]{--face:look-pinball;--bg:#0d0638;--wall:linear-gradient(#0d0638,#2a0f80 55%,#0d0638);--edge:#ff2d8a;--rim:#22e4ff;--key:#1a0a55;--btxt:#eafcff;--hot:#ffe13d;--hotink:#1c1000;--ink:#ffb04a;--bad:#ffd2b8;--left:#ff6a2a;--ltxt:#1c0500;--right:#ff6a2a;--rtxt:#1c0500;--slate:#1c0702;--chalk:#ffb866;--panel:#170a4a;--pink:#eafcff;--grip:#22e4ff;--groove:#1a0a55;--fs:12.5px;--br:12px;--dim:#d6ccff}
[data-theme=hole]{--face:look-hole;--bg:#0b0716;--wall:radial-gradient(130% 60% at 50% 30%,#4a1c3a,#171037 60%,#0b0716);--edge:#ff9a4a;--rim:#3d1642;--key:#1c1230;--btxt:#ffe6c4;--hot:#ffb45a;--hotink:#1f0d00;--ink:#ffe0b4;--bad:#ffc9b0;--slate:#ffb45a;--chalk:#2a0f02;--panel:#1c1230;--pink:#ffe9cf;--grip:#ff9a4a;--groove:#1c1230;--fs:11px;--br:5px;--br2:8px;--round:16px;--dim:#f2cfae}
[data-theme=couch]{--face:look-couch;--bg:#12736f;--wall:repeating-linear-gradient(#6d1f3a 0 34px,#7d2946 34px 38px);--edge:#43142a;--rim:#f2a93b;--key:#fff3d6;--btxt:#43142a;--hot:#f2a93b;--hotink:#2a0a18;--ink:#43142a;--tag:#fff3d6;--bad:#8c1020;--left:#26aaa1;--ltxt:#032321;--right:#26aaa1;--rtxt:#032321;--slate:#fff3d6;--chalk:#43142a;--panel:#43142a;--pink:#fff3d6;--grip:#f2a93b;--groove:#43142a;--fs:14px;--br:15px;--br2:22px;--round:28px;--dim:#ffe0b0}
[data-theme=sea]{--face:look-sea;--bg:#073f73;--wall:linear-gradient(#17b3b8,#0b6a96 35%,#06335e 72%,#c98f45 72.2%,#b57a34);--edge:#eafffb;--rim:#0b5a86;--key:#0a4a78;--btxt:#eafffb;--hot:#d5ff5c;--hotink:#14280a;--ink:#eafffb;--tag:#073f73;--bad:#ffe0cc;--slate:#ffeecb;--chalk:#4a2a10;--panel:#073f73;--pink:#eafffb;--grip:#39c27a;--groove:#06335e;--fs:15px;--br:16px;--br2:24px;--round:30px;--dim:#c8fff4}
[data-theme=aurora]{--face:look-aurora;--bg:#0c1f49;--wall:linear-gradient(#050b26,#123a5c 50%,#1f7a6c 78%,#dff1ff 78.2%,#b7d3ea);--edge:#0a1a3c;--rim:#7dffc4;--key:#e8f5ff;--btxt:#0a1a3c;--hot:#7dffc4;--hotink:#04251a;--ink:#e8f5ff;--bad:#ffd9c7;--left:#ff9a52;--ltxt:#2a0f00;--right:#b79bff;--rtxt:#160838;--slate:#0a1a3c;--chalk:#a8ffd8;--panel:#0c1f49;--pink:#e8f5ff;--grip:#7dffc4;--groove:#0a1a3c;--fs:14.5px;--br:13px;--br2:20px;--round:24px;--dim:#cfe6f5}
[data-theme=couch] #status,[data-theme=sea] #status{background:var(--tag);border-radius:12px;padding:7px 11px;flex:0 1 auto;margin-right:auto}
[data-theme=pinball] #status,[data-theme=hole] #status{font-size:12px;line-height:1.3}[data-theme=pinball] header button,[data-theme=hole] header button{padding:0 10px;font-size:12px}[data-theme=hole] header button{font-size:10.5px}
[data-theme=pinball] #keyrows button{font-size:min(11px,2.6vw)}[data-theme=pinball] #keyrows .two,[data-theme=pinball] #keyrows [data-key=backspace],[data-theme=pinball] #keyrows [data-key=return]{font-size:min(9.8px,2.35vw)}
[data-theme=hole] #keyrows button{font-size:min(10.5px,2.5vw)}[data-theme=hole] #keyrows .two,[data-theme=hole] #keyrows [data-key=backspace],[data-theme=hole] #keyrows [data-key=return]{font-size:min(10px,2.4vw)}
[data-theme=couch] #keyrows button{font-size:min(13px,3.1vw)}[data-theme=couch] #keyrows .two,[data-theme=couch] #keyrows [data-key=backspace],[data-theme=couch] #keyrows [data-key=return]{font-size:min(11.2px,2.65vw)}
[data-theme=aurora] #keyrows button{font-size:min(13px,2.95vw)}[data-theme=aurora] #keyrows .two,[data-theme=aurora] #keyrows [data-key=backspace],[data-theme=aurora] #keyrows [data-key=return]{font-size:min(11.2px,2.6vw)}
/* the look picker */
#gallery{display:none}
.looks #gallery{display:grid;flex:1;min-height:0;overflow-y:auto;overscroll-behavior:contain;grid-template-columns:repeat(3,minmax(0,1fr));gap:10px;align-content:start;grid-auto-rows:max-content;padding:4px 4px 14px;-webkit-overflow-scrolling:touch}
.looks #padrow,.looks #deck,.looks #more,.looks #box,.looks #send{display:none!important}
#gallery button{flex:none;touch-action:pan-y;display:flex;flex-direction:column;gap:0;padding:0;overflow:hidden;min-height:0;background:var(--key);color:var(--btxt,var(--ink));border-radius:14px}
#gallery canvas{display:block;width:100%;aspect-ratio:15/17;background:rgba(0,0,0,.25)}
#gallery span{padding:7px 4px 8px;font:600 14px/1.15 system-ui,sans-serif;width:100%;text-align:center;text-shadow:none;letter-spacing:0}
#app #gallery button[aria-pressed=true]{outline:4px solid var(--hot);outline-offset:-1px;background:var(--hot);color:var(--hotink)}
"""

LOOKS_JS = r"""'use strict';
/* the animated looks. Each one is a small scene painted on the trackpad that
   reacts to touch, clicks, scrolling, typing and page turns. A scene only runs
   while something is happening, then holds still to save battery. */
(()=>{
const TAU=Math.PI*2,rnd=(a,b)=>a+Math.random()*(b-a),clamp=(v,a,b)=>Math.max(a,Math.min(b,v)),mix=(a,b,k)=>a+(b-a)*k,sin=Math.sin,cos=Math.cos,pick=a=>a[Math.random()*a.length|0];
const lin=(g,x0,y0,x1,y1,...s)=>{const f=g.createLinearGradient(x0,y0,x1,y1);s.forEach((c,i)=>Array.isArray(c)?f.addColorStop(c[0],c[1]):f.addColorStop(s.length>1?i/(s.length-1):0,c));return f};
const rad=(g,x,y,r,...s)=>{const f=g.createRadialGradient(x,y,0,x,y,Math.max(r,.1));s.forEach((c,i)=>Array.isArray(c)?f.addColorStop(c[0],c[1]):f.addColorStop(i/(s.length-1),c));return f};
const box=(g,x,y,w,h,f)=>{g.fillStyle=f;g.fillRect(x,y,w,h)};
const disc=(g,x,y,r,f)=>{g.fillStyle=f;g.beginPath();g.arc(x,y,Math.max(r,0),0,TAU);g.fill()};
const oval=(g,x,y,a,b,f,rot=0)=>{g.fillStyle=f;g.beginPath();g.ellipse(x,y,Math.max(a,0),Math.max(b,0),rot,0,TAU);g.fill()};
const rr=(g,x,y,w,h,r,f)=>{g.beginPath();g.roundRect(x,y,w,h,r);if(f){g.fillStyle=f;g.fill()}};
const poly=(g,f,...p)=>{g.beginPath();for(let i=0;i<p.length;i+=2)i?g.lineTo(p[i],p[i+1]):g.moveTo(p[i],p[i+1]);g.closePath();g.fillStyle=f;g.fill()};
const shape=(g,d,f)=>{g.fillStyle=f;g.fill(new Path2D(d))};
const line=(g,d,c,w)=>{g.strokeStyle=c;g.lineWidth=w;g.lineCap=g.lineJoin='round';g.stroke(typeof d==='string'?new Path2D(d):d)};
const seg=(g,x0,y0,x1,y1,c,w)=>{g.strokeStyle=c;g.lineWidth=w;g.lineCap='round';g.beginPath();g.moveTo(x0,y0);g.lineTo(x1,y1);g.stroke()};
const at=(g,x,y,rot,sc,f)=>{g.save();g.translate(x,y);if(rot)g.rotate(rot);if(sc!==1)g.scale(sc,sc);f(g);g.restore()};
const say=(g,t,x,y,size,f,align='center',face=FACE)=>{g.font=size+'px '+face;g.textAlign=align;g.textBaseline='middle';g.fillStyle=f;g.fillText(t,x,y)};
const bake=(w,h,d,paint)=>{const c=document.createElement('canvas');c.width=Math.max(1,Math.ceil(w*d));c.height=Math.max(1,Math.ceil(h*d));const g=c.getContext('2d');g.scale(d,d);paint(g);return c};
let FACE='system-ui';
const looks={},order=[];
const add=(id,name,def)=>{looks[id]=def;def.name=name;order.push(id)};
/* what the scenes get to know about you */
const fresh=()=>({x:0,y:0,tx:0,ty:0,vx:0,vy:0,px:0,py:0,speed:0,touching:false,hold:false,scroll:0,sv:0,ps:0,keys:0,kp:0,click:0,on:0,want:0,t:0,k:1,w:0,h:0,d:1});
function step(I,k){I.k=k;I.t+=k/60;
  I.vx+=(clamp(I.px/k,-30,30)-I.vx)*Math.min(1,.25*k);I.vy+=(clamp(I.py/k,-30,30)-I.vy)*Math.min(1,.25*k);I.px=I.py=0;
  I.x+=(I.tx-I.x)*Math.min(1,.3*k);I.y+=(I.ty-I.y)*Math.min(1,.3*k);I.speed=Math.hypot(I.vx,I.vy);
  I.sv+=(clamp(I.ps/k,-60,60)-I.sv)*Math.min(1,.25*k);I.ps=0;
  I.kp*=Math.pow(.9,k);I.click*=Math.pow(.9,k);
  I.on=I.want>I.on?Math.min(I.want,I.on+.018*k):Math.max(I.want,I.on-.03*k)}
/* bits that fly off things: [x,y,vx,vy,life,size,color,gravity] */
const fly=(P,g,k,paint)=>{for(let i=P.length;i--;){const p=P[i];p[0]+=p[2]*k;p[1]+=p[3]*k;p[3]+=(p[7]||0)*k;p[4]-=k/60;if(p[4]<=0){P.splice(i,1);continue}paint(p)}g.globalAlpha=1};
const burst=(P,x,y,n,sp,life,size,colors,grav=0)=>{for(let i=0;i<n&&P.length<160;i++){const a=rnd(0,TAU),v=rnd(.2,1)*sp;P.push([x,y,cos(a)*v,sin(a)*v,rnd(.5,1)*life,rnd(.6,1.3)*size,pick(colors),grav])}};
/* ---- arcade: click to shoot, swipe to steer the ship ---- */
add('arcade','Arcade',(()=>{
const map=(...r)=>r,BUG=[map('.##...##.','..#####..','.#.....#.','#...#...#','#...##..#','.#.....#.','..#####..','.#.....#.'),map('.#.....#.','..#...#..','#########','#.......#','#.#...#.#','#..###..#','#########','..#...#..')],SHIP=map('..#####..','.#######.','.##.#.##.','##.....##','#########','#########','.#.....#.');
const px=(g,m,x,y,s,f)=>{g.fillStyle=f;m.forEach((r,j)=>{for(let i=0;i<r.length;i++)if(r[i]==='#')g.fillRect(x+(i-4.5)*s,y+(j-m.length/2)*s,s+.4,s+.4)})};
const INK=['#7dff6a','#ff5fa2','#5fd8ff','#ffd23e'];
const wave=c=>{c.bugs=[];const n=c.R.h>150?3:2;for(let r=0;r<n;r++)for(let i=0;i<5;i++)c.bugs.push({i,r,dead:0});c.level++};
return{face:'look-arcade,system-ui',linger:3200,busy:(I,c)=>c.shots.length||c.P.length,
make(w,h,d,I,old){const tall=h>330,R=tall?{x:16,y:62,w:w-32,h:h-62-134}:{x:10,y:8,w:w-20,h:h-16},s=Math.max(2,R.w/96);
  const back=bake(w,h,d,g=>{box(g,0,0,w,h,lin(g,0,0,0,h,'#3a1d78','#1c0d44'));
    poly(g,'#ff6a2b',0,h*.3,0,h*.42,w,h*.2,w,h*.08);poly(g,'#19c9b7',0,h*.44,0,h*.5,w,h*.28,w,h*.22);
    if(tall){rr(g,10,8,w-20,46,10,'#120830');rr(g,14,12,w-28,38,7,lin(g,0,12,0,50,'#fff3a8','#ffc21f'));say(g,'COUCHPAD',w/2+2,33,31,'#8a1238');say(g,'COUCHPAD',w/2,31,31,'#e8322f');
      poly(g,lin(g,0,h-122,0,h,'#2a1560','#130830'),8,h-122,w-8,h-122,w,h,0,h);seg(g,8,h-122,w-8,h-122,'#ff6a2b',5);
      oval(g,w*.27,h-46,44,17,'#0c0522');rr(g,w*.47,h-34,26,22,4,'#0c0522');seg(g,w*.47+13,h-29,w*.47+13,h-17,'#ff5a3c',4)}
    rr(g,R.x-8,R.y-8,R.w+16,R.h+16,18,'#0b0716');rr(g,R.x,R.y,R.w,R.h,14,'#07061a')});
  const crt=bake(R.w,R.h,d,g=>{g.fillStyle='rgba(0,0,0,.26)';for(let y=0;y<R.h;y+=3)g.fillRect(0,y,R.w,1.1);
    const f=g.createRadialGradient(R.w/2,R.h/2,Math.min(R.w,R.h)*.35,R.w/2,R.h/2,Math.hypot(R.w,R.h)*.55);f.addColorStop(0,'rgba(0,0,0,0)');f.addColorStop(1,'rgba(0,0,10,.36)');box(g,0,0,R.w,R.h,f);
    poly(g,'rgba(255,255,255,.05)',R.w*.08,0,R.w*.4,0,R.w*.1,R.h,0,R.h,0,R.h*.4)});
  const c={tall,R,s,back,crt,bugs:[],level:-1,shots:[],P:[],score:old?old.score:0,stars:Array.from({length:46},()=>[rnd(0,1),rnd(0,1),rnd(.3,1)]),push:[0,0]};wave(c);if(old)c.level=old.level;return c},
pose(I,c){c.shots.push([I.w*.5-c.R.x,c.R.h*.6]);c.score=1450;c.bugs[7].dead=c.bugs[11].dead=1;burst(c.P,c.R.w*.52,c.R.h*.33,14,2,1,4,INK)},
click(I,c,right){c.push[+right]=1;if(c.shots.length<8)c.shots.push([clamp(I.x-c.R.x,12,c.R.w-12),c.R.h-34])},
key(I,c){c.score+=10},
draw(g,I,c){const{R,s}=c,k=I.k,t=I.t;g.drawImage(c.back,0,0,I.w,I.h);
  g.save();rr(g,R.x,R.y,R.w,R.h,14);g.clip();g.translate(R.x,R.y);
  for(const q of c.stars){q[1]=(q[1]+(.0012*q[2]+Math.abs(I.sv)*.0004*q[2])*k)%1;box(g,q[0]*R.w,q[1]*R.h,2,2+Math.abs(I.sv)*.3*q[2],`rgba(255,255,255,${.35+q[2]*.5})`)}
  const gap=R.w/6.2,sway=sin(t*1.1)*R.w*.07,ink=INK[c.level%4],place=b=>[R.w/2+(b.i-2)*gap+sway,(c.R.h>150?44:30)+b.r*s*11.6+sin(t*.6)*5];
  if(I.on>.5){for(const b of c.bugs)if(!b.dead){const[x,y]=place(b);px(g,BUG[b.r%2],x,y-((t*2.4|0)+b.i)%2*3,s,b.r?ink:INK[(c.level+1)%4])}
    const sx=clamp(I.x-R.x,s*5,R.w-s*5);at(g,sx,R.h-22,clamp(I.vx*.012,-.3,.3),1,g=>{px(g,SHIP,0,0,s,'#ff5fa2');if(I.speed>1.5)poly(g,'#ff9a2b',-s*1.6,s*2.6,s*1.6,s*2.6,0,s*2.6+rnd(4,13))});
    for(let i=c.shots.length;i--;){const q=c.shots[i];q[1]-=8*k;box(g,q[0]-1.7,q[1],3.4,14,'#fff36b');
      const hit=c.bugs.find(b=>{if(b.dead)return 0;const[x,y]=place(b);return Math.abs(x-q[0])<s*5&&Math.abs(y-q[1])<s*4});
      if(hit){hit.dead=1;c.score+=50;const[x,y]=place(hit);burst(c.P,x,y,14,3,.6,s*1.3,[ink,'#fff']);c.shots.splice(i,1)}else if(q[1]<-20)c.shots.splice(i,1)}
    if(c.bugs.every(b=>b.dead)&&!c.P.length)wave(c)}
  else if((t*1.6|0)%2===0||!I.want){say(g,'INSERT COUCH',R.w/2,R.h*.46,R.w/11.5,'#ff5fa2');say(g,'TO CONTINUE',R.w/2,R.h*.46+R.w/9,R.w/17,'#5fd8ff')}
  fly(c.P,g,k,p=>{g.globalAlpha=Math.min(1,p[4]*3);box(g,p[0],p[1],p[5],p[5],p[6])});
  say(g,'1UP '+String(c.score).padStart(5,'0'),12,15,17,'#fff','left');say(g,'WAVE '+(c.level+1),R.w-12,15,17,'#ffd23e','right');
  g.drawImage(c.crt,0,0,R.w,R.h);g.restore();
  if(c.tall){const bx=I.w*.27,by=I.h-50,lx=clamp(I.vx*1.7,-26,26),ly=clamp(I.vy*1.1,-13,13);seg(g,bx,by,bx+lx,by-44+ly,'#c9cfe0',9);seg(g,bx-2,by,bx+lx-2,by-44+ly,'#fff',2.5);disc(g,bx+lx,by-50+ly,19,rad(g,bx+lx-6,by-57+ly,26,'#ff9d8c','#e8322f','#8c0f1c'));
    [['#ffd23e','#b07a00',.7],['#38a4ff','#0d4f94',.88]].forEach(([a,b,x],i)=>{c.push[i]*=Math.pow(.86,k);const q=c.push[i]*6;oval(g,I.w*x,I.h-46,23,15,'#0c0522');oval(g,I.w*x,I.h-48+q*.4,20,13,b);oval(g,I.w*x,I.h-55+q,20,13,a);oval(g,I.w*x-5,I.h-59+q,8,3.5,'rgba(255,255,255,.55)')})}}}})());
/* ---- synthwave: steer down the highway. The sun rises when you connect ---- */
add('synthwave','Synthwave drive',{face:'look-synthwave,system-ui',linger:3000,
make(w,h,d,I,old){const H=h*(h>300?.5:.46),r=Math.min(w*.33,H*.72);
  const sky=bake(w,H+2,d,g=>{box(g,0,0,w,H+2,lin(g,0,0,0,H,'#12062f','#3b0f63','#a1236f','#ff6f5a'));for(let i=0;i<70;i++)disc(g,rnd(0,w),rnd(0,H*.62),rnd(.4,1.3),'rgba(255,255,255,.8)')});
  const sun=bake(r*2.6,r*2.6,d,g=>{const m=r*1.3;box(g,0,0,m*2,m*2,rad(g,m,m,m,[0,'rgba(255,140,120,.75)'],[.7,'rgba(255,90,150,.3)'],[1,'rgba(255,60,160,0)']));
    g.beginPath();g.arc(m,m,r,0,TAU);g.fillStyle=lin(g,0,m-r,0,m+r,'#fff07a','#ffb03b','#ff3d8f','#d11fa0');g.fill();g.globalCompositeOperation='destination-out';for(let i=0;i<7;i++)g.fillRect(0,m+r*(-.02+i*.15),m*2,1.5+i*1.5)});
  const hills=bake(w*1.4,H*.36,d,g=>{const W=w*1.4,q=H*.36;let pts=[0,q],n=11;for(let i=0;i<=n;i++)pts.push(W*i/n,q*(i%2?rnd(.12,.45):rnd(.55,.85)));pts.push(W,q);poly(g,lin(g,0,0,0,q,'#43127a','#1a0838'),...pts);g.strokeStyle='#2ff3ff';g.lineWidth=1.6;g.lineJoin='round';g.beginPath();for(let i=2;i<pts.length-2;i+=2)i>2?g.lineTo(pts[i],pts[i+1]):g.moveTo(pts[i],pts[i+1]);g.stroke();
    g.strokeStyle='rgba(47,243,255,.35)';g.lineWidth=1;for(let i=2;i<pts.length-2;i+=2){g.beginPath();g.moveTo(pts[i],pts[i+1]);g.lineTo(pts[i]-W/n*.4,q);g.moveTo(pts[i],pts[i+1]);g.lineTo(pts[i]+W/n*.4,q);g.stroke()}});
  const palm=bake(90,150,d,g=>{line(g,'M44 150Q38 90 50 44','#0c0322',8);for(const a of[-2.9,-2.3,-1.6,-.9,-.3,.2,3.3])at(g,50,44,a,1,g=>shape(g,'M0 0Q22-16 42 4Q20-4 0 5z','#0c0322'));line(g,'M47 150Q41 90 53 48','#ff4fd8',1.6)});
  const car=bake(150,92,d,g=>{oval(g,75,84,68,8,'rgba(0,0,0,.55)');rr(g,16,58,24,28,5,'#07030f');rr(g,110,58,24,28,5,'#07030f');
    poly(g,lin(g,0,10,0,44,'#2b1250','#120626'),44,12,106,12,124,42,26,42);poly(g,'rgba(47,243,255,.45)',49,16,101,16,113,38,37,38);
    g.fillStyle=lin(g,0,38,0,76,'#ff7ad9','#c4208f','#5c0d5a');g.beginPath();g.roundRect(8,38,134,36,[14,14,8,8]);g.fill();rr(g,4,33,142,8,4,'#2ff3ff');rr(g,16,48,118,12,3,'#1c0620');rr(g,50,61,50,12,2,'#ffe9b0');say(g,'COUCH1',75,67.5,10,'#5c0d5a')});
  return{H,r,sky,sun,hills,palm,car,go:old?old.go:0,bend:0,boost:0,z:old?old.z:0,P:[]}},
pose(I,c){c.boost=1},click(I,c){c.boost=1},key(I,c){c.boost=Math.max(c.boost,.35)},flip(I,c,n){I.px+=n*160},
draw(g,I,c){const{w,h,k,on}=I,H=c.H,ease=on*on*(3-2*on),G=h-H;c.boost*=Math.pow(.95,k);
  const busy=I.touching||I.kp>.1||c.boost>.05||Math.abs(I.sv)>.2;c.go+=((busy?.02:0)+I.speed*.0016+c.boost*.05+Math.abs(I.sv)*.0014-c.go)*.07*k;c.z=(c.z+c.go*k*on)%1000;c.bend+=(clamp(I.vx*3.4,-70,70)-c.bend)*.09*k;
  g.drawImage(c.sky,0,0,w,H+2);const q=c.r*2.6;g.drawImage(c.sun,w/2-q/2-c.bend*.25,H-c.r*(-.2+1.15*ease)-q/2,q,q);g.drawImage(c.hills,-w*.2-c.bend*.7,H-H*.36+2,w*1.4,H*.36);
  box(g,0,H,w,G,lin(g,0,H,0,h,'#3a0d57','#10041f'));const X=(u,z)=>w/2+u/z+c.bend*(1/z-1)*-.12*(1-1/z)*0-c.bend*(1-Math.min(1,1/z)),Y=z=>H+G/z*.94;
  /* grid */g.save();g.beginPath();g.rect(0,H,w,G);g.clip();
  for(let i=-9;i<=9;i++)seg(g,X(i*w*.32,1),h+4,X(i*w*.32,14),Y(14),'rgba(255,79,216,.5)',1.4);
  for(let i=0;i<13;i++){const z=1+i-(c.z*1.6%1);if(z>.9){g.globalAlpha=clamp(1.3/z,0,1);seg(g,0,Y(z),w,Y(z),'#ff4fd8',2.4/Math.sqrt(z))}}g.globalAlpha=1;
  const road=w*.52;poly(g,'#160a2b',X(-road,1),h+2,X(road,1),h+2,X(road,16),Y(16),X(-road,16),Y(16));
  g.lineCap='butt';for(const s of[-1,1])poly(g,'#2ff3ff',X(s*road,1),h+2,X(s*(road-9),1),h+2,X(s*(road-9),16),Y(16),X(s*road,16),Y(16));
  for(let i=0;i<14;i++){const a=1+i*.9-(c.z*1.6%.9),b=a+.38;if(a>.75)poly(g,'#fff6d4',X(-5,a),Y(a),X(5,a),Y(a),X(5,b),Y(b),X(-5,b),Y(b))}g.restore();
  for(let i=6;i>=0;i--){const z=1+i*1.3-(c.z*1.6%1.3);if(z<.62)continue;const s=1.35*(w/320)/z;for(const m of[-1,1]){const x=X(m*w*.82,z);if(x>-90&&x<w+90)at(g,x,Y(z),0,s,g=>{if(m<0)g.scale(-1,1);g.drawImage(c.palm,-46,-148,90,150)})}}
  /* car */const s=Math.min(w/320,h/300)*1.02,cx=clamp(I.x,70*s,w-70*s),cy=h-(h>300?64:36)*s,tilt=clamp(I.vx*.008,-.13,.13);
  at(g,cx,cy,tilt,s,g=>{const f=c.boost;if(f>.06)for(const m of[-34,34])poly(g,'#ffcf3b',m-9,22,m+9,22,m+rnd(-3,3),22+f*rnd(26,46));g.drawImage(c.car,-75,-52,150,92);
    const lit=I.click>.1?1:.55;for(const m of[-1,1]){g.fillStyle=`rgba(255,40,60,${lit*on})`;g.fillRect(m<0?-57:21,-3,36,10);if(on>.5){g.globalAlpha=.25*lit;oval(g,m*39,2,34,17,'#ff2846');g.globalAlpha=1}}});
  if(on<1)box(g,0,0,w,h,`rgba(6,2,20,${.62*(1-ease)})`);
  if(h>360&&on>.05){g.globalAlpha=ease;at(g,w/2,h*.09,-.03,1,g=>{say(g,'CouchPad',1.5,2.5,w*.115,'#ff2d9a');say(g,'CouchPad',0,0,w*.115,lin(g,0,-18,0,18,'#fff','#8ff7ff','#3aa0ff'))});g.globalAlpha=1}}});
/* ---- old TV: click for a jolt, back and forward change the channel ---- */
add('tv','Old TV',(()=>{
const hills=(g,w,h,c,a,b,s)=>{g.fillStyle=c;g.beginPath();g.moveTo(0,h);for(let x=0;x<=w;x+=8)g.lineTo(x,h*a+sin(x/w*b+s)*h*.06);g.lineTo(w,h);g.fill()};
const SHOWS=[
 ['western',(g,w,h,t,I)=>{box(g,0,0,w,h,lin(g,0,0,0,h,'#f6b25a','#f2784b','#b83f4a'));disc(g,w*.68,h*.44,h*.2,'#ffe9a8');poly(g,'#8a3040',0,h*.6,w*.12,h*.6,w*.16,h*.36,w*.34,h*.36,w*.38,h*.62,w,h*.62,w,h,0,h);box(g,0,h*.66,w,h*.34,'#5d1f33');
   const s=((-t*26)%(w+60)+w+60)%(w+60)-30;for(const[x,q]of[[s,1],[(s+w*.55)%(w+60)-20,.7]])at(g,x,h*.72,0,h/170*q,g=>{line(g,'M0 40V-22M0 12H-15V-6M0 18H15V0','#1f0d1c',11)});
   const x=clamp(I.x/I.w,.1,.9)*w,b=Math.abs(sin(t*9))*4*(I.speed>1);at(g,x,h*.8-b,0,h/170,g=>{const m=I.vx<0?-1:1;g.scale(m,1);oval(g,0,0,24,10,'#1f0d1c');line(g,'M18-4L30-20L40-16M-22 2L-34 12','#1f0d1c',8);for(const q of[-15,-9,11,17])seg(g,q,5,q+sin(t*16+q)*7*(I.speed>1),26,'#1f0d1c',5);line(g,'M0-8V-26','#1f0d1c',10);disc(g,1,-34,7,'#1f0d1c');rr(g,-13,-41,28,4,2,'#1f0d1c');rr(g,-6,-50,14,11,3,'#1f0d1c')})}],
 ['fish',(g,w,h,t,I)=>{box(g,0,0,w,h,lin(g,0,0,0,h,'#2fc4cf','#0f6a9c'));hills(g,w,h,'#e8c27a',.86,5,0);for(let i=0;i<4;i++)line(g,`M${w*(.08+i*.29)} ${h}q${sin(t+i)*12} -${h*.16} 0 -${h*(.24+i%2*.12)}`,'#1f8a5a',8);
   [['#ff7a3c',.3,1],['#ffd23e',.52,1.3],['#ff5fa2',.68,.8]].forEach(([c,y,v],i)=>{const home=((t*20*v+i*90)%(w+80))-40,x=I.touching?mix(home,I.x/I.w*w,.6):home,Y=h*y+sin(t*2+i)*6;at(g,x,Y,0,h/150,g=>{poly(g,c,-14,0,-30,-11,-30,11);oval(g,0,0,20,12,c);disc(g,10,-3,4,'#fff');disc(g,11,-3,2,'#142');line(g,'M-3-9Q3 0-3 9','rgba(255,255,255,.7)',3)})});
   for(let i=0;i<6;i++){const y=h-((t*30+i*37)%h);g.strokeStyle='rgba(255,255,255,.7)';g.lineWidth=1.5;g.beginPath();g.arc(w*(.12+i*.15)+sin(t*2+i)*4,y,2+i%3,0,TAU);g.stroke()}}],
 ['disco',(g,w,h,t,I)=>{box(g,0,0,w,h,'#2a0f45');const n=7;for(let r=0;r<3;r++)for(let i=0;i<n;i++){const y0=h*(.7+r*.1),y1=h*(.8+r*.1),e=(1+r*.25),f=(1+(r+1)*.25);poly(g,`hsl(${(i*50+r*90+(t*2.5|0)*70)%360} 85% 58%)`,w/2+(i-n/2)*w/n*e,y0,w/2+(i+1-n/2)*w/n*e,y0,w/2+(i+1-n/2)*w/n*f,y1,w/2+(i-n/2)*w/n*f,y1)}
   for(let i=0;i<6;i++){const a=t*.5+i*1.05+I.x/I.w*2;poly(g,`hsla(${i*60} 90% 65% / .28)`,w/2,h*.22,w/2+cos(a)*w-20,h*.22+Math.abs(sin(a))*h,w/2+cos(a)*w+20,h*.22+Math.abs(sin(a))*h)}
   seg(g,w/2,0,w/2,h*.1,'#c9c3e0',2);disc(g,w/2,h*.24,h*.15,lin(g,0,h*.1,0,h*.4,'#fff','#9d92c9','#51427f'));for(let i=0;i<16;i++)box(g,w/2-h*.12+(i%4)*h*.065,h*.14+(i/4|0)*h*.055,h*.05,h*.04,(i+(t*6|0))%5?'rgba(255,255,255,.18)':'#fff');
   for(const m of[-1,1])at(g,w/2+m*w*.22,h*.66-Math.abs(sin(t*5+m))*7,sin(t*5)*.12*m,h/150,g=>{line(g,'M0-14V12M0-8L14-24M0-8L-13 4M0 12L9 34M0 12L-9 34','#120621',9);disc(g,0,-26,12,'#120621')})}],
 ['bars',(g,w,h,t)=>{['#efe9d9','#e8c93a','#3fc0c4','#4faf55','#c457a8','#d8452f','#3a55b8'].forEach((c,i)=>box(g,i*w/7,0,w/7+1,h,c));disc(g,w/2,h/2,h*.31,'#efe9d9');disc(g,w/2,h/2,h*.27,'#2b1c14');say(g,'PLEASE',w/2,h*.38,h*.09,'#efe9d9');say(g,'SIT DOWN',w/2,h*.51,h*.115,'#ffb13b');at(g,w/2,h*.67,0,h/620,g=>{g.translate(-195,-270);line(g,SOFA,'#efe9d9',13)})}]];
return{face:'look-tv,system-ui',linger:3600,
make(w,h,d,I,old){const tall=h>330,T=tall?{x:14,y:Math.max(80,h*.16),w:w-28}:{x:8,y:6,w:w-16};T.h=tall?Math.min(h-T.y-34,w*1.35):h-12;
  const S=tall?{x:T.x+20,y:T.y+20,w:T.w-40,h:T.h-40-T.h*.27}:{x:T.x+14,y:T.y+10,w:T.w-28-(h<200?56:64),h:T.h-20};
  const curve=(x,y,w,h,b)=>new Path2D(`M${x+b} ${y+b*.55}Q${x+w/2} ${y-b*.35} ${x+w-b} ${y+b*.55}Q${x+w} ${y+b*.7} ${x+w-b*.45} ${y+b*1.6}Q${x+w+b*.3} ${y+h/2} ${x+w-b*.45} ${y+h-b*1.6}Q${x+w} ${y+h-b*.7} ${x+w-b} ${y+h-b*.55}Q${x+w/2} ${y+h+b*.35} ${x+b} ${y+h-b*.55}Q${x} ${y+h-b*.7} ${x+b*.45} ${y+h-b*1.6}Q${x-b*.3} ${y+h/2} ${x+b*.45} ${y+b*1.6}Q${x} ${y+b*.7} ${x+b} ${y+b*.55}z`),glass=curve(S.x,S.y,S.w,S.h,14);
  const back=bake(w,h,d,g=>{box(g,0,0,w,h,'#d98a3d');for(let y=0;y<h+50;y+=56)for(let x=(y/56%2)*28;x<w+50;x+=56){oval(g,x,y,24,24,'#c4642c');oval(g,x,y,15,15,'#f0c069');oval(g,x,y,7,7,'#7a3a1f')}
    if(tall){box(g,0,T.y+T.h+12,w,h,'#6b2f1d');box(g,0,T.y+T.h+12,w,7,'#8f4a2c');for(const m of[.24,.76])poly(g,'#2e140b',w*m-9,T.y+T.h-4,w*m+9,T.y+T.h-4,w*m+(m<.5?-10:22),h,w*m+(m<.5?-22:10),h)}
    rr(g,T.x-3,T.y+6,T.w+6,T.h,22,'rgba(40,14,6,.5)');rr(g,T.x,T.y,T.w,T.h,20,lin(g,T.x,0,T.x+T.w,T.h,'#a55f2e','#7c3f1c','#965124'));g.save();rr(g,T.x,T.y,T.w,T.h,20);g.clip();for(let i=0;i<16;i++)line(g,`M${T.x} ${T.y+i*T.h/15}q${T.w*.3} ${rnd(-9,9)} ${T.w*.55} ${rnd(-3,3)}t${T.w*.5} ${rnd(-6,6)}`,'rgba(60,24,8,.35)',rnd(.8,2.2));g.restore();
    g.fillStyle='#2a1a14';g.fill(curve(S.x-9,S.y-9,S.w+18,S.h+18,17));line(g,curve(S.x-9,S.y-9,S.w+18,S.h+18,17),'#e2b777',2.4);
    if(tall){const y=S.y+S.h+18,q=T.y+T.h-y-14;rr(g,T.x+20,y,T.w*.46,q,8,'#3b2015');for(let i=0;i<Math.floor(q/9);i++)rr(g,T.x+28,y+6+i*9,T.w*.46-16,4,2,'#d9a561');say(g,'CouchPad',T.x+T.w*.76,T.y+T.h-17,16,'#f6d9a0')}});
  const snow=Array.from({length:4},()=>bake(130,130,1,g=>{const m=g.createImageData(130,130);for(let i=0;i<m.data.length;i+=4){const v=Math.random()*255;m.data[i]=m.data[i+1]=m.data[i+2]=v;m.data[i+3]=255}g.putImageData(m,0,0)}));
  const film=document.createElement('canvas');film.width=S.w*d*.75;film.height=S.h*d*.75;return{tall,T,S,glass,back,snow,film,ch:old?old.ch:0,fuzz:0,roll:0,vol:0,turn:old?old.turn:0,lean:0}},
click(I,c){c.fuzz=Math.max(c.fuzz,.5)},key(I,c){c.vol=1.6},flip(I,c,n){c.ch=(c.ch+n+SHOWS.length)%SHOWS.length;c.fuzz=1.15;c.turn+=n*.8},
draw(g,I,c){const{S,T,film}=c,k=I.k,t=I.t;c.fuzz*=Math.pow(.9,k);c.vol=Math.max(0,c.vol-k/60);c.roll+=I.sv*.9*k;if(Math.abs(I.sv)<.4){const m=((c.roll%S.h)+S.h)%S.h,to=m>S.h/2?S.h:0;c.roll=m+(to-m)*Math.min(1,.16*k)}c.turn+=I.sv*.012*k;c.lean+=(clamp(I.vx*.022,-.4,.4)-c.lean)*.2*k;
  g.drawImage(c.back,0,0,I.w,I.h);
  if(c.tall){const x=I.w/2,y=T.y+2;for(const m of[-1,1])at(g,x,y,m*.5+c.lean*(m<0?1:.7),1,g=>{seg(g,0,0,0,-T.y*.86,'#5b5a63',4);seg(g,-1,0,-1,-T.y*.86,'#e9e9ef',1.6);disc(g,0,-T.y*.86,5,'#e9e9ef')});oval(g,x,y,26,12,'#2a1a14')}
  const f=film.getContext('2d'),q=film.width/S.w;f.setTransform(q,0,0,q,0,0);f.save();f.beginPath();f.rect(0,0,S.w,S.h);f.clip();SHOWS[c.ch][1](f,S.w,S.h,t,I);f.restore();
  g.save();g.clip(c.glass);const m=((c.roll%S.h)+S.h)%S.h,off=1-I.on,bad=clamp(c.fuzz+off*1.2,0,1);
  if(bad>.12)for(let y=0;y<S.h;y+=8){const j=sin(y*.13+t*30)*bad*13;g.drawImage(film,0,y*q,film.width,8*q,S.x+j,S.y+y,S.w,8.5)}else{g.drawImage(film,S.x,S.y+m-S.h,S.w,S.h);g.drawImage(film,S.x,S.y+m,S.w,S.h);if(m>1&&m<S.h-1)box(g,S.x,S.y+m-7,S.w,14,'#120c0a')}
  if(bad>.03){g.globalAlpha=Math.min(.94,bad);const s=c.snow[(t*24|0)%4];for(let y=0;y<S.h;y+=195)for(let x=0;x<S.w;x+=195)g.drawImage(s,S.x+x,S.y+y,195,195);g.globalAlpha=1}
  if(off>.5){rr(g,S.x+S.w/2-74,S.y+S.h/2-19,148,38,6,'#1b1210');say(g,'No signal',S.x+S.w/2,S.y+S.h/2+1,23,'#fff')}
  else{say(g,'CH '+(c.ch+2),S.x+S.w-18,S.y+25,23,'#8dff7a','right');if(c.vol>0)for(let i=0;i<12;i++)box(g,S.x+22+i*9,S.y+S.h-32,5,14,i<4+I.keys%9?'#8dff7a':'rgba(141,255,122,.28)')}
  g.fillStyle='rgba(0,0,0,.13)';for(let y=0;y<S.h;y+=4)g.fillRect(S.x,S.y+y,S.w,1.6);
  g.fillStyle=lin(g,S.x,S.y,S.x+S.w*.7,S.y+S.h,[0,'rgba(255,255,255,.26)'],[.3,'rgba(255,255,255,.04)'],[1,'rgba(0,0,0,.2)']);g.fillRect(S.x-5,S.y-5,S.w+10,S.h+10);g.restore();
  const K=c.tall?[[T.x+T.w*.66,S.y+S.h+18+(T.y+T.h-S.y-S.h)*.24],[T.x+T.w*.86,S.y+S.h+18+(T.y+T.h-S.y-S.h)*.24]]:[[T.x+T.w-36,T.y+T.h*.3],[T.x+T.w-36,T.y+T.h*.7]],r=Math.min(c.tall?25:21,T.h*.16);
  K.forEach(([x,y],i)=>{disc(g,x,y+3,r+2,'rgba(30,10,4,.5)');disc(g,x,y,r,lin(g,x-r,y-r,x+r,y+r,'#fff2d2','#cfae78'));disc(g,x,y,r*.72,'#3b2015');at(g,x,y,i?I.x/I.w*4-2:c.ch*1.1+c.turn*.2,1,g=>rr(g,-3.5,-r*.72,7,r*1.44,3,'#e2b777'))})}}})());
/* ---- mission control: connecting launches the rocket, then you fly the plot ---- */
add('mission','Mission control',{face:'look-mission,system-ui',linger:3400,busy:(I,c)=>I.want&&c.go<7.3,
make(w,h,d,I,old){const tall=h>330,M=tall?{x:14,y:14,w:w-28,h:h*.56}:{x:8,y:8,w:w-16,h:h-16},B=tall?M.y+M.h+16:h+50;
  const back=bake(w,h,d,g=>{box(g,0,0,w,h,lin(g,0,0,0,h,'#3f6b74','#22424c'));for(let x=0;x<w;x+=40)seg(g,x,0,x,h,'rgba(10,30,36,.25)',2);
    rr(g,M.x-6,M.y-6,M.w+12,M.h+12,12,'#dfe3d3');rr(g,M.x-2,M.y-2,M.w+4,M.h+4,9,'#0a1a22');
    if(tall){rr(g,0,B,w,h-B+20,16,lin(g,0,B,0,h,'#dfe3d3','#a3ae9f'));seg(g,10,B+7,w-10,B+7,'#fff',2);rr(g,14,B+18,w*.44,h-B-34,8,'#1b2d33');for(let i=0;i<3;i++){disc(g,w*(.6+i*.155),B+44,23,'#1b2d33');disc(g,w*(.6+i*.155),B+44,19.5,'#f6f4e4');for(let q=0;q<7;q++)at(g,w*(.6+i*.155),B+44,-2.1+q*.7,1,g=>seg(g,0,-17,0,-13,'#1b2d33',1.4))}rr(g,w*.515,B+78,w*.45,h-B-94,8,'#0a1f1c')}});
  const land=bake(M.w,M.h,d,g=>{for(let i=0;i<60;i++)disc(g,rnd(0,M.w),rnd(0,M.h*.8),rnd(.5,1.3),'#fff')});
  const plot=bake(M.w,M.h,d,g=>{box(g,0,0,M.w,M.h,'#08202c');g.strokeStyle='rgba(90,220,230,.22)';g.lineWidth=1;for(let i=1;i<10;i++){g.beginPath();g.moveTo(i*M.w/10,0);g.lineTo(i*M.w/10,M.h);g.stroke()}for(let y=M.h/2%(M.w/10);y<M.h;y+=M.w/10){g.beginPath();g.moveTo(0,y);g.lineTo(M.w,y);g.stroke()}
    const s=M.w/300;at(g,0,M.h/2-75*s,0,s,g=>{for(const p of['M18 34Q40 16 74 24L92 42 74 58 70 74 54 72 44 58 26 52z','M66 78L88 84 96 104 82 132 72 128 66 100z','M138 28L166 22 172 38 152 50 138 46z','M136 56L166 56 184 74 172 96 164 122 152 118 148 90 134 78z','M172 20L240 16 276 32 262 54 240 62 226 84 210 64 188 62 174 44z','M232 100L262 98 268 118 244 124z'])g.fillStyle='rgba(90,220,230,.16)',g.fill(new Path2D(p)),line(g,p,'#5adce6',1.4)})});
  return{tall,M,B,back,land,plot,go:old?old.go:0,lit:Array.from({length:40},()=>Math.random()),ink:Array.from({length:40},()=>pick(['#ffb52e','#ff5a45','#6be58a','#fff2b8','#5adce6'])),pings:[],wave:Array(60).fill(0),orbit:old?old.orbit:0,P:[],way:[]}},
pose(I,c){c.go=9;c.pings.push([I.w*.4,I.h*.3,.25])},
click(I,c,right){c.pings.push([I.x-c.M.x,I.y-c.M.y,0,right])},key(I,c){for(let i=0;i<9;i++)c.lit[Math.random()*40|0]=1},flip(I,c,n){c.orbit+=n*.6},
draw(g,I,c){const{M,B}=c,{k,t,w,h}=I;c.go=I.want?Math.min(20,c.go+k/60):Math.max(0,c.go-k/15);c.orbit+=(.004+I.speed*.0006)*k;const T=c.go;
  g.drawImage(c.back,0,0,w,h);g.save();rr(g,M.x,M.y,M.w,M.h,7);g.clip();g.translate(M.x,M.y);
  if(T<7){const up=Math.max(0,T-3),a=up*up*.5,rise=a*M.h*.19,cam=Math.max(0,rise-M.h*.12),dark=clamp(cam/M.h*.9,0,1),s=M.h/330,X=M.w/2+(I.x/w-.5)*up*22;
    box(g,0,0,M.w,M.h,lin(g,0,0,0,M.h,'#4f9fd0','#a9d9e6','#ffe2b0'));if(dark>0){g.globalAlpha=dark;box(g,0,0,M.w,M.h,'#0a1230');g.drawImage(c.land,0,0,M.w,M.h);g.globalAlpha=1}
    g.save();g.translate(0,cam*1.4);box(g,-5,M.h*.86,M.w+10,M.h,'#7d8f55');box(g,-5,M.h*.86,M.w+10,6,'#5f7340');at(g,M.w/2+34*s,M.h*.86,0,s,g=>{line(g,'M0 0V-168M20 0V-168M0-168H20M0-140L20-112M20-140L0-112M0-84L20-56M20-84L0-56M0-28L20 0','#b8472e',4);if(T<3)line(g,'M0-120H-20M0-64H-20','#b8472e',5)});rr(g,M.w/2-34*s,M.h*.845,68*s,10*s,2,'#59626a');g.restore();
    const y=M.h*.85-rise+cam+(T>2.4&&T<3?rnd(-1,1):0),fire=T>2.3?1:0;
    if(fire){for(let i=0;i<3;i++)c.P.push([X+rnd(-7,7)*s,y+4,rnd(-1.6,1.6)*(up<1.2?3:1),rnd(1,3)+up,rnd(.5,1.1),rnd(7,15)*s,pick(['#fff','#e9e4da','#cfc8bd']),0]);while(c.P.length>150)c.P.shift()}
    fly(c.P,g,k,p=>{g.globalAlpha=clamp(p[4],0,.8);disc(g,p[0],p[1],p[5]*(1.6-p[4]*.5),p[6])});
    if(fire){poly(g,'#ff9a2b',X-9*s,y-3,X+9*s,y-3,X+rnd(-3,3),y+rnd(34,56)*s);poly(g,'#fff3b0',X-5*s,y-3,X+5*s,y-3,X,y+rnd(16,28)*s)}
    at(g,X,y,0,s,g=>{poly(g,'#d8452f',-11,-34,-24,0,-11,-4);poly(g,'#d8452f',11,-34,24,0,11,-4);g.fillStyle=lin(g,-13,0,13,0,'#fff','#fff','#b9c2cc');g.beginPath();g.moveTo(-12,0);g.lineTo(-12,-104);g.quadraticCurveTo(-10,-136,0,-152);g.quadraticCurveTo(10,-136,12,-104);g.lineTo(12,0);g.fill();box(g,-12,-60,24,9,'#1b2d33');box(g,-12,-22,24,6,'#1b2d33');disc(g,0,-104,6,'#1b2d33');disc(g,0,-104,4,'#5adce6');poly(g,'#d8452f',0,-152,-7,-130,7,-130)});
    const n=3-Math.floor(T);say(g,!I.want&&T<.1?'Standing by':n>0?String(n):'Liftoff!',M.w/2,n>0&&I.want?M.h*.2:M.h*.13,n>0&&I.want?M.h*.2:Math.min(28,M.w*.09),dark>.4?'#fff':'#12313c');
    if(T>6){g.globalAlpha=T-6;g.drawImage(c.plot,0,0,M.w,M.h);g.globalAlpha=1}}
  else{g.drawImage(c.plot,0,0,M.w,M.h);const Y=x=>M.h/2+sin(x/M.w*TAU*1.1+c.orbit*.35)*M.h*.24,p=c.orbit*.16%1*M.w;
    g.setLineDash([7,6]);g.strokeStyle='#ffb52e';g.lineWidth=2;g.beginPath();for(let x=0;x<=M.w;x+=6)x?g.lineTo(x,Y(x)):g.moveTo(x,Y(x));g.stroke();g.setLineDash([]);
    at(g,p,Y(p),Math.atan2(Y(p+4)-Y(p),4),1,g=>{poly(g,'#fff',13,0,-7,-7,-3,0,-7,7);box(g,-9,-15,7,30,'#5adce6')});
    const x=clamp(I.x-M.x,0,M.w),y=clamp(I.y-M.y,0,M.h);if(I.touching)c.way.push([x,y,1]);while(c.way.length>70||c.way[0]&&c.way[0][2]<=0)c.way.shift();for(let i=1;i<c.way.length;i++){const a=c.way[i-1],b=c.way[i];a[2]-=.012*k;seg(g,a[0],a[1],b[0],b[1],`rgba(107,229,138,${clamp(a[2],0,1)})`,3)}if(c.way.length===1)c.way[0][2]-=.02*k;
    seg(g,x,0,x,M.h,'rgba(107,229,138,.55)',1.3);seg(g,0,y,M.w,y,'rgba(107,229,138,.55)',1.3);g.strokeStyle='#6be58a';g.lineWidth=2.4;g.strokeRect(x-15,y-15,30,30);
    for(let i=c.pings.length;i--;){const q=c.pings[i];q[2]+=k/45;if(q[2]>1){c.pings.splice(i,1);continue}for(const e of[0,.22])if(q[2]>e){g.strokeStyle=`rgba(${q[3]?'255,90,69':'255,181,46'},${1-q[2]})`;g.lineWidth=3;g.beginPath();g.arc(q[0],q[1],(q[2]-e)*M.w*.42,0,TAU);g.stroke()}}
    say(g,'LAT '+((.5-y/M.h)*180).toFixed(1),10,M.h-16,13,'#aef5c3','left');say(g,'LON '+((x/M.w-.5)*360).toFixed(1),M.w-10,M.h-16,13,'#aef5c3','right');say(g,'COUCH 1  IN ORBIT',M.w/2,16,14,'#ffd27a')}
  g.fillStyle='rgba(255,255,255,.05)';poly(g,'rgba(255,255,255,.06)',M.w*.1,0,M.w*.36,0,M.w*.1,M.h,0,M.h,0,M.h*.3);g.restore();
  if(!c.tall)return;const lw=w*.44,lh=h-B-34,cols=8,rows=5;
  for(let i=0;i<40;i++){if(Math.random()<.012*k*I.on)c.lit[i]=Math.random()<.5?1:0;c.lit[i]=Math.max(.1,c.lit[i]-(I.kp>.1?.004:.0015)*k);const x=14+lw*((i%cols)+.5)/cols*.94+lw*.03,y=B+18+lh*((i/cols|0)+.5)/rows;g.globalAlpha=(.18+.82*(c.lit[i]>.45?1:c.lit[i]*.5))*mix(.25,1,I.on);rr(g,x-5.5,y-5.5,11,11,2.5,c.ink[i]);g.globalAlpha=1}
  [clamp(I.vx/13,-1,1),clamp(I.vy/13,-1,1),clamp(I.sv/16,-1,1)].forEach((v,i)=>{at(g,w*(.6+i*.155),B+44,v*1.9+(I.on?sin(t*9+i)*.03:-1.9),1,g=>seg(g,0,5,0,-14,'#d8452f',2.6));disc(g,w*(.6+i*.155),B+44,3.4,'#1b2d33')});
  c.wave.push((I.sv*.05+I.vy*.045+I.kp*sin(t*50)*.8+I.click*sin(t*30)*.9+sin(t*7)*.12)*I.on);c.wave.shift();const X=w*.515+6,W=w*.45-12,Y=B+78+(h-B-94)/2,A=(h-B-94)*.4;g.strokeStyle='#6be58a';g.lineWidth=2.2;g.lineJoin='round';g.beginPath();c.wave.forEach((v,i)=>{const x=X+W*i/59,y=Y-clamp(v,-1,1)*A;i?g.lineTo(x,y):g.moveTo(x,y)});g.stroke()}});
/* ---- Mars rover: it follows your finger and leaves tracks. Clicks zap rocks ---- */
add('mars','Mars rover',{face:'look-mars,system-ui',linger:3000,busy:(I,c)=>c.P.length||c.zap>0,
make(w,h,d,I,old){const q=Math.min(1.15,Math.max(.62,Math.min(w/320,h/300)));
  const rock=(g,x,y,r)=>{oval(g,x+r*.45,y+r*.4,r*1.15,r*.8,'rgba(70,20,8,.45)');const n=7,p=[],o=rnd(0,TAU);for(let i=0;i<n;i++)p.push(x+cos(o+i/n*TAU)*r*rnd(.8,1.1),y+sin(o+i/n*TAU)*r*rnd(.7,.95));poly(g,'#8f3d20',...p);poly(g,'#d98253',...p.map((v,i)=>i%2?y+(v-y)*.62-r*.2:x+(v-x)*.62-r*.2))};
  const ground=bake(w,h,d,g=>{box(g,0,0,w,h,lin(g,0,0,w*.5,h,'#d4744a','#c05c34','#a5472a'));for(let i=0;i<16;i++){const y=rnd(0,h);line(g,`M${-10} ${y}q${w*.25} ${rnd(-26,26)} ${w*.5} ${rnd(-8,8)}t${w*.6} ${rnd(-12,12)}`,i%2?'rgba(255,190,140,.16)':'rgba(90,28,12,.14)',rnd(4,13))}
    for(let i=0;i<260;i++)disc(g,rnd(0,w),rnd(0,h),rnd(.5,1.5),i%3?'rgba(90,28,12,.4)':'rgba(255,205,160,.45)');
    for(const[x,y,r]of[[.2,.2,42],[.84,.38,26],[.12,.7,24],[.74,.84,46]]){const X=x*w,Y=y*h,R=r*q;oval(g,X,Y,R*1.18,R*.98,'rgba(255,196,150,.35)');oval(g,X,Y,R,R*.82,lin(g,X-R,Y-R,X+R,Y+R,'#7b2f18','#b5532f','#e39a6c'));oval(g,X+R*.08,Y+R*.1,R*.68,R*.54,'#a34a2a')}});
  const rover=bake(120,120,d,g=>{g.translate(60,60);rr(g,-29,-32,70,72,14,'rgba(60,16,6,.4)');for(const y of[-33,23])for(const x of[-32,-9,14]){rr(g,x,y,19,11,4,'#2a2526');for(let i=0;i<4;i++)box(g,x+2+i*4.4,y+1,1.6,9,'#6f6a6b')}
    rr(g,-30,-24,56,48,8,lin(g,-30,-24,26,24,'#fff','#d9d2c4'));rr(g,-26,-19,30,38,4,'#1f3f7a');g.strokeStyle='#7fa6e6';g.lineWidth=1.2;for(let i=1;i<4;i++){g.beginPath();g.moveTo(-26+i*7.5,-19);g.lineTo(-26+i*7.5,19);g.moveTo(-26,-19+i*9.5);g.lineTo(4,-19+i*9.5);g.stroke()}
    seg(g,26,12,42,17,'#c9c2b4',5);disc(g,44,18,5,'#f2b71f');disc(g,-20,15,10,'#efe9dc');disc(g,-20,15,6,'#cfc6b4');rr(g,8,-11,16,20,5,'#f2b71f')});
  const tracks=document.createElement('canvas');tracks.width=w*d;tracks.height=h*d;
  return{q,ground,rover,tracks,rock,rocks:Array.from({length:h>300?7:4},(_,i)=>({x:rnd(.1,.9)*w,y:rnd(.08,.92)*h,r:rnd(9,16)*q,s:Math.random()*9})),X:w/2,Y:h/2,A:-.5,walk:0,fade:0,P:[],zap:0,zx:0,zy:0,got:old?old.got:0,wind:0,call:0,stones:null}},
pose(I,c){c.zap=.6;c.zx=c.X+70;c.zy=c.Y-60},
click(I,c){c.zap=1;c.zx=I.x;c.zy=I.y;if(Math.hypot(I.x-c.X,I.y-c.Y)<34*c.q){c.zx=c.X+cos(c.A)*78*c.q;c.zy=c.Y+sin(c.A)*78*c.q}burst(c.P,c.zx,c.zy,18,2.4,.8,4,['#ffd9a0','#fff2c9','#e0905e'],.04);
  const r=c.rocks.find(r=>Math.hypot(r.x-c.zx,r.y-c.zy)<r.r*2.4);if(r){c.got++;burst(c.P,r.x,r.y,20,3,1,6,['#d98253','#8f3d20','#ffcf9a'],.03);r.x=rnd(.1,.9)*I.w;r.y=rnd(.08,.92)*I.h;c.stones=null}},
key(I,c){c.call=1},
draw(g,I,c){const{w,h,d,k,t}=I,q=c.q;
  const dx=I.x-c.X,dy=I.y-c.Y,D=Math.hypot(dx,dy),gone=D>14*q?Math.min(D*.09,9)*k*I.on:0;
  if(gone>.05){let a=Math.atan2(dy,dx)-c.A;a=Math.atan2(sin(a),cos(a));c.A+=a*Math.min(1,.2*k);const nx=c.X+dx/D*gone,ny=c.Y+dy/D*gone,T=c.tracks.getContext('2d');T.setTransform(d,0,0,d,0,0);c.walk+=gone;
    for(const m of[-27*q,27*q]){const ox=-sin(c.A)*m,oy=cos(c.A)*m;seg(T,c.X+ox,c.Y+oy,nx+ox,ny+oy,'rgba(104,34,16,.5)',10*q);if(c.walk%9<gone)at(T,nx+ox,ny+oy,c.A,1,g=>box(g,-1.5,-5*q,3,10*q,'rgba(255,190,140,.55)'))}
    if(Math.random()<.5)c.P.push([c.X-cos(c.A)*30*q+rnd(-14,14),c.Y-sin(c.A)*30*q+rnd(-14,14),-cos(c.A)*.6+rnd(-.4,.4),-sin(c.A)*.6+rnd(-.4,.4),rnd(.4,.9),rnd(6,12)*q,'rgba(240,176,128,.4)',0]);c.X=nx;c.Y=ny}
  c.fade+=k;if(c.fade>20){c.fade=0;const T=c.tracks.getContext('2d');T.setTransform(1,0,0,1,0,0);T.globalCompositeOperation='destination-out';T.fillStyle='rgba(0,0,0,.035)';T.fillRect(0,0,c.tracks.width,c.tracks.height);T.globalCompositeOperation='source-over'}
  if(!c.stones)c.stones=bake(w,h,d,g=>c.rocks.forEach(r=>c.rock(g,r.x,r.y,r.r)));
  g.drawImage(c.ground,0,0,w,h);g.drawImage(c.tracks,0,0,w,h);g.drawImage(c.stones,0,0,w,h);
  fly(c.P,g,k,p=>{g.globalAlpha=clamp(p[4]*1.6,0,1);disc(g,p[0],p[1],p[5]*(p[5]>5.5?1.4-p[4]*.4:1),p[6])});
  const mx=c.X+cos(c.A)*16*q+sin(c.A)*2*q,my=c.Y+sin(c.A)*16*q-cos(c.A)*2*q,look=c.zap>.05?Math.atan2(c.zy-my,c.zx-mx):Math.atan2(I.y-my,I.x-mx);
  if(I.on>.4){g.globalAlpha=.28;at(g,c.X,c.Y,c.A,q,g=>{g.fillStyle=lin(g,30,0,150,0,'#fff6c9','rgba(255,246,201,0)');g.beginPath();g.moveTo(28,-15);g.lineTo(150,-58);g.lineTo(150,58);g.lineTo(28,15);g.fill()});g.globalAlpha=1}
  if(c.zap>.03){g.globalAlpha=c.zap;seg(g,mx,my,c.zx,c.zy,'#ff3d6a',7);seg(g,mx,my,c.zx,c.zy,'#fff',2.4);disc(g,c.zx,c.zy,13*c.zap,'#ffd9e2');g.globalAlpha=1;c.zap*=Math.pow(.88,k);if(c.zap<.03)c.zap=0}
  at(g,c.X,c.Y,c.A,q,g=>g.drawImage(c.rover,-60,-60,120,120));
  at(g,mx,my,look,q,g=>{rr(g,-7,-10,17,20,5,'#fff');rr(g,5,-8,7,7,2.5,'#1b2b3a');rr(g,5,1,7,7,2.5,'#1b2b3a');if(I.on>.5){disc(g,9,-4.6,1.7,'#7fe3ff');disc(g,9,4.4,1.7,'#7fe3ff')}});
  if(c.call>.03){const x=c.X-20*q*cos(c.A)-15*q*sin(c.A),y=c.Y-20*q*sin(c.A)+15*q*cos(c.A);for(let i=0;i<3;i++){g.strokeStyle=`rgba(255,255,255,${c.call*(1-i*.25)})`;g.lineWidth=3;g.beginPath();g.arc(x,y,(14+i*11+(1-c.call)*20)*q,-2.4,-.8);g.stroke()}c.call*=Math.pow(.94,k)}
  c.wind+=I.sv*2.2*k;const gust=clamp(Math.abs(I.sv)/14,0,1);if(gust>.03)for(let i=0;i<26;i++){const x=(i*73)%w,y=(((i*131+c.wind*(1+i%3*.4))%(h+80))+h+80)%(h+80)-40;seg(g,x,y,x+4,y+(30+i%4*14)*Math.sign(I.sv),`rgba(255,214,170,${gust*.55})`,2+i%2)}
  if(I.on<1){box(g,0,0,w,h,`rgba(28,10,32,${.66*(1-I.on)})`);if(I.on<.4)for(let i=0;i<3;i++){const z=(t*.5+i*.33)%1;g.globalAlpha=(1-z)*.95;say(g,'z',c.X+20+i*7+z*20,c.Y-34*q-z*44,18+z*14,'#fff');g.globalAlpha=1}}
  if(h>300){rr(g,12,12,118,30,8,'rgba(43,18,11,.78)');say(g,'SAMPLES '+String(c.got).padStart(2,'0'),71,28,15,'#ffd9a8')}}});
/* ---- rainforest: a blue morpho follows your finger. Mind the frog's tongue ---- */
add('amazon','Amazon rainforest',(()=>{
const leaf=(g,x,y,rot,L,f,vein)=>at(g,x,y,rot,L/100,g=>{shape(g,'M0 0Q18-34 60-32 92-22 104 0 92 22 60 32 18 34 0 0z',f);line(g,'M2 0H96M22 0L38-20M22 0L38 20M44 0L62-24M44 0L62 24M66 0L82-19M66 0L82 19',vein,2.6)});
const monstera=(g,x,y,rot,L,f,vein)=>at(g,x,y,rot,L/100,g=>{shape(g,'M0 0Q0-44 40-50L38-28 54-52Q76-48 86-38L66-22 94-28Q106-14 108 0 106 14 94 28L66 22 86 38Q76 48 54 52L38 28 40 50Q0 44 0 0z',f);line(g,'M2 0H100M20 0L34-34M20 0L34 34M44 0L70-30M44 0L70 30M68 0L90-17M68 0L90 17',vein,3)});
const fern=(g,x,y,rot,L,f)=>at(g,x,y,rot,L/100,g=>{line(g,'M0 0Q50-14 100 4',f,3);for(let i=1;i<11;i++){const a=i*9.4,b=-14*Math.sin(i/11*3.1)*.9,s=26*(1-i/12)+5;line(g,`M${a} ${b}l${s*.45} ${-s}M${a} ${b}l${s*.55} ${s}`,f,5)}});
return{face:'look-amazon,system-ui',linger:3200,busy:(I,c)=>c.tongue>0||c.P.length,
make(w,h,d,I){const u=Math.max(.6,Math.min(1.2,Math.min(w/320,h/330))),tall=h>300;
  const far=bake(w+60,h+60,d,g=>{const W=w+60,H=h+60;box(g,0,0,W,H,lin(g,0,0,0,H,'#e9f7b4','#8fd39a','#2f8f72','#0f5a49'));
    for(const[y,f]of[[.3,'#79c795'],[.4,'#4fae83'],[.5,'#2f8f6d']]){g.fillStyle=f;g.beginPath();g.moveTo(0,H);g.lineTo(0,H*y);for(let x=0;x<=W;x+=34*u)g.quadraticCurveTo(x+17*u,H*y-rnd(16,46)*u,x+34*u,H*y+rnd(-8,8));g.lineTo(W,H);g.fill()}
    const X=W*.56,a=H*.36;poly(g,'#1f7560',X-62*u,a-8,X+62*u,a-8,X+92*u,H,X-92*u,H);poly(g,lin(g,0,a,0,H*.76,'#fff','#c9f4f2'),X-24*u,a,X+24*u,a,X+32*u,H*.75,X-32*u,H*.75);oval(g,X,H*.8,W*.5,H*.09,'#4fc3c0');oval(g,X,H*.79,W*.36,H*.055,'#9ae6dc')});
  const mid=bake(w+60,h+60,d,g=>{const W=w+60,H=h+60;for(const[x,q]of[[.06,30],[.93,34]]){g.fillStyle=lin(g,W*x-q*u,0,W*x+q*u,0,'#6b4526','#3b2414');g.beginPath();g.moveTo(W*x-q*u*.8,0);g.quadraticCurveTo(W*x-q*u*.5,H*.6,W*x-q*u*1.8,H);g.lineTo(W*x+q*u*1.8,H);g.quadraticCurveTo(W*x+q*u*.5,H*.6,W*x+q*u*.8,0);g.fill()}
    line(g,`M0 ${H*.17}Q${W*.4} ${H*.12} ${W*.86} ${H*.16}T${W} ${H*.13}`,'#4a2d18',15*u);line(g,`M0 ${H*.163}Q${W*.4} ${H*.113} ${W*.86} ${H*.153}`,'#7a5230',4*u);
    for(const x of[.2,.36,.72,.82])line(g,`M${W*x} 0q${rnd(-22,22)} ${H*.17} ${rnd(-6,6)} ${H*rnd(.24,.42)}`,'#2f6b3a',4*u);
    for(let i=0;i<9;i++)leaf(g,W*(.02+i*.125),H*rnd(-.01,.03),rnd(.7,2.3),rnd(62,98)*u,pick(['#1f7a48','#2f9455','#17663d']),'rgba(210,255,170,.4)')});
  const near=bake(w+60,h+60,d,g=>{const W=w+60,H=h+60;monstera(g,-6,H+4,-.95,150*u,'#0e5a36','#4fae5f');monstera(g,W+8,H+2,-2.2,160*u,'#0c5031','#4fae5f');leaf(g,W*.3,H+14,-1.3,106*u,'#17703f','#8fce5a');leaf(g,W*.66,H+16,-1.75,112*u,'#17703f','#8fce5a');fern(g,-4,H*.64,-.35,118*u,'#1f8f4d');fern(g,W+4,H*.58,3.5,112*u,'#1f8f4d');monstera(g,W+10,-8,2.5,112*u,'#0e5a36','#4fae5f');monstera(g,-12,-10,.7,108*u,'#0e5a36','#4fae5f');
    for(const[x,y,f]of[[.17,.93,'#ff5f86'],[.84,.9,'#ff9a2b'],[.52,.985,'#ffd23e']])at(g,W*x,H*y,0,u,g=>{for(let i=0;i<6;i++)at(g,0,0,i*TAU/6,1,g=>oval(g,13,0,13,7,f));disc(g,0,0,6,'#7a1f2b')})});
  return{u,tall,far,mid,near,sx:0,sy:0,flap:0,B:[w/2,h/2,0],tongue:0,tx:0,ty:0,P:[],rain:0,head:0,flies:[]}},
pose(I,c){c.tongue=.75;c.tx=I.w*.5;c.ty=I.h*.62;for(let i=0;i<8;i++)c.flies.push([rnd(0,I.w),rnd(I.h*.3,I.h*.8),1])},
click(I,c,right){if(right){c.rain=1;return}c.tongue=1;c.tx=I.x;c.ty=I.y;burst(c.P,I.x,I.y,9,2,.8,5,['#ff5f86','#ffd23e','#fff'],.05)},
key(I,c){if(c.flies.length<26)c.flies.push([rnd(.08,.92)*I.w,rnd(.25,.85)*I.h,1])},flip(I,c,n){c.sx+=n*22},
draw(g,I,c){const{w,h,k,t}=I,u=c.u;c.sx+=(clamp(I.vx*1.8,-24,24)-c.sx)*.1*k;c.sy+=(clamp(I.sv*2,-26,26)-c.sy)*.12*k;c.rain*=Math.pow(.988,k);
  const lay=(q,m)=>g.drawImage(q,-30-c.sx*m,-30+c.sy*m,w+60,h+60);lay(c.far,.25);
  const X=(w+60)*.56-30-c.sx*.25,Y0=(h+60)*.36-30,Y1=(h+60)*.75-30;for(let i=0;i<7;i++){const x=X+(i-3)*7.5*u,o=(t*.8+i*.37)%1;seg(g,x,mix(Y0,Y1,o),x+(i-3)*u*.6,mix(Y0,Y1,Math.min(1,o+.18)),'rgba(120,205,215,.75)',2.4)}for(let i=0;i<5;i++)disc(g,X+(i-2)*15*u,Y1+sin(t*5+i)*3,(9+sin(t*4+i*2)*3)*u,'rgba(255,255,255,.75)');
  if(I.on>.3){g.globalAlpha=(I.on-.3)*.36;for(let i=0;i<4;i++)poly(g,'#fffbd0',w*(.1+i*.24),-10,w*(.18+i*.24),-10,w*(.02+i*.25),h*.86,w*(-.12+i*.25),h*.86);g.globalAlpha=1}
  lay(c.mid,.55);
  /* sloth */if(c.tall){const sx=w*.34-c.sx*.55,sy=(h+60)*.135-30+c.sy*.55;c.head+=(clamp((I.x-sx)/w,-.6,.6)-c.head)*.04*k;at(g,sx,sy,sin(t*.7)*.04,u*1.1,g=>{line(g,'M-34 6Q-32 36-14 42M34 4Q34 34 16 42M-22 6Q-20 26-8 36M24 4Q22 26 10 36','#8a6a4a',11);oval(g,0,46,30,24,'#9c7a56');oval(g,0,50,19,14,'#b99670');at(g,c.head*26,72,c.head*.5,1,g=>{disc(g,0,0,18,'#a98660');oval(g,0,2,14,12,'#f0dcb8');oval(g,-7,0,5,3.6,'#5a3b22',.5);oval(g,7,0,5,3.6,'#5a3b22',-.5);const o=I.on>.5;for(const m of[-1,1])o?disc(g,m*6.5+c.head*2,0,2.1,'#1b0f08'):line(g,`M${m*6.5-3} 0h6`,'#1b0f08',1.8);oval(g,0,5,3.4,2.4,'#3b2414');line(g,'M-5 9Q0 13 5 9','#3b2414',1.8)})})}
  /* frog */const fx=w*.8,fy=h-(c.tall?96:44)*u+c.sy*.8;if(c.tongue>0){const a=sin(clamp(1-c.tongue,0,1)*Math.PI),x=mix(fx-12*u,c.tx,a),y=mix(fy-13*u,c.ty,a);line(g,`M${fx-12*u} ${fy-13*u}Q${(fx+x)/2} ${(fy+y)/2-24*a} ${x} ${y}`,'#ff5f86',6*u);disc(g,x,y,7.5*u,'#ff5f86');c.tongue-=k/26;if(c.tongue<0)c.tongue=0}
  lay(c.near,1);
  at(g,fx-c.sx,fy,0,u*1.12,g=>{oval(g,-24,13,13,7,'#ff8a2b');oval(g,24,13,13,7,'#ff8a2b');oval(g,0,4,28,18,'#4fd05a');oval(g,0,10,18,10,'#e9ffb8');oval(g,-13,-13,12,11,'#4fd05a');oval(g,13,-13,12,11,'#4fd05a');line(g,'M-24-2Q-29 6-23 13M24-2Q29 6 23 13','#2f7de0',4);const l=Math.atan2(I.y-fy,I.x-fx);for(const m of[-1,1]){disc(g,m*13,-14,8.4,'#ff4a36');I.on>.4?oval(g,m*13+cos(l)*2.6,-14+sin(l)*2.6,2.2,5.6,'#1b0508'):line(g,`M${m*13-7} -14h14`,'#1b3a14',3)}line(g,c.tongue>0?'M-15-2Q0 8 15-2':'M-17-1Q0 6 17-1','#1f6b2c',2.6)});
  /* butterfly */const B=c.B,go=I.touching||I.speed>.5;B[0]+=(I.x+(go?0:sin(t*1.6)*12)-B[0])*.16*k;B[1]+=(I.y-14+(go?0:cos(t*2.3)*9)-B[1])*.16*k;c.flap+=(.16+Math.min(I.speed*.03,.34))*k;const f=.25+.75*Math.abs(sin(c.flap));
  if(I.speed>5&&Math.random()<.3)c.P.push([B[0],B[1],rnd(-.5,.5),rnd(-.2,.6),.8,2.4,'#9ff0ff',0]);
  at(g,B[0]+9,B[1]+34*u,0,u,g=>oval(g,0,0,34*f,7,'rgba(4,40,28,.25)'));at(g,B[0],B[1],clamp(I.vx*.035,-.5,.5),u*1.15,g=>{for(const m of[-1,1]){g.save();g.scale(m*f,1);shape(g,'M2-2Q14-44 52-42 60-22 38-2 20 6 2 2z','#0b1f4f');shape(g,'M4-4Q16-37 46-36 51-20 34-5 18 2 4 0z',lin(g,4,-36,46,0,'#2f8bff','#5fe3ff','#1f5fe0'));shape(g,'M2 1Q34-2 42 14 36 36 20 34 8 26 2 8z','#0b1f4f');shape(g,'M4 4Q30 2 36 14 32 29 20 28 10 22 4 8z',lin(g,4,2,30,28,'#5fe3ff','#2f6fe8'));for(const[x,y]of[[48,-36],[50,-28],[37,20]])disc(g,x,y,2,'#fff');g.restore()}rr(g,-3,-14,6,34,3,'#14101f');line(g,'M-1-13Q-6-24-12-27M1-13Q6-24 12-27','#14101f',1.8)});
  fly(c.P,g,k,p=>{g.globalAlpha=clamp(p[4]*1.6,0,1);oval(g,p[0],p[1],p[5],p[5]*.6,p[6],p[0]*.1)});
  for(let i=c.flies.length;i--;){const q=c.flies[i];q[2]-=k/190;if(q[2]<=0){c.flies.splice(i,1);continue}const x=q[0]+sin(t*1.3+i)*16,y=q[1]+cos(t*1.7+i*2)*11,a=Math.min(1,q[2]*2)*(.55+.45*sin(t*6+i*3));g.globalAlpha=clamp(a,0,1);disc(g,x,y,12,rad(g,x,y,12,'rgba(240,255,110,.75)','rgba(240,255,110,0)'));disc(g,x,y,2.6,'#fdffd0');g.globalAlpha=1}
  if(c.rain>.04){box(g,0,0,w,h,`rgba(12,50,60,${c.rain*.3})`);for(let i=0;i<60;i++){const x=(i*47+t*90)%(w+40)-20,y=(i*83+t*(620+i%5*60))%(h+60)-30;seg(g,x,y,x-3.5,y+17,`rgba(214,244,255,${c.rain*.75})`,1.8)}}
  if(I.on<1){box(g,0,0,w,h,`rgba(3,20,34,${.72*(1-I.on)})`);if(I.on<.6)for(const[x,y,f]of[[.18,.36,'#ffe36b'],[.7,.28,'#9dff6b'],[.46,.55,'#ffb14a'],[.86,.6,'#ffe36b']])if(sin(t*.9+x*20)>-.86)for(const m of[-7,7])oval(g,w*x+m*u,h*y,3.4*u,4.6*u,f)}
  if(h>420&&I.on>.02){g.globalAlpha=I.on;say(g,'CouchPad',w/2+2,h*.075+3,w*.13,'#0b3524');say(g,'CouchPad',w/2,h*.075,w*.13,'#fff6b8');g.globalAlpha=1}}}})());
/* ---- Hawaii: surf with your finger, swipe up fast to jump. Clicks grow hibiscus ---- */
add('hawaii','Hawaii',(()=>{
const flower=(g,f,m)=>{for(let i=0;i<5;i++)at(g,0,0,i*TAU/5,1,g=>{shape(g,'M0 0Q-15-12-13-27-5-35 0-29 6-36 13-27 15-12 0 0z',f);line(g,'M0-4V-19',m,1.8)});disc(g,0,0,5,m);line(g,'M0 0L11-17','#ffd23e',3.4);for(const[x,y]of[[11,-19],[14,-15],[8,-20]])disc(g,x,y,2.3,'#fff2a8')};
return{face:'look-hawaii,cursive',linger:3200,busy:(I,c)=>c.B.length||c.P.length||c.jump<0,
make(w,h,d,I){const u=Math.max(.62,Math.min(1.2,Math.min(w/320,h/330))),S=h*(h>300?.44:.36);
  const back=bake(w,h,d,g=>{box(g,0,0,w,S+4,lin(g,0,0,0,S,'#5a3f9e','#e0568f','#ff9a5c','#ffd98a'));for(const[x,y,r]of[[.2,.3,34],[.78,.18,28],[.5,.42,24]]){for(let i=-2;i<3;i++)oval(g,w*x+i*r*.6*u,S*y-(2-Math.abs(i))*4*u,r*.62*u,r*.3*u,'rgba(255,226,205,.55)')}});
  const mount=bake(w,S,d,g=>{const a=S*.38;g.fillStyle=lin(g,0,a,0,S,'#6b3a7a','#7a3f63','#2f6f5a');g.beginPath();g.moveTo(-20,S);g.bezierCurveTo(w*.22,S*.86,w*.3,a+6,w*.4,a);g.lineTo(w*.5,a+3);g.bezierCurveTo(w*.6,a+8,w*.68,S*.86,w*1.02,S);g.fill();for(const x of[.3,.4,.47,.58])line(g,`M${w*x} ${mix(a,S,.3+Math.abs(x-.45)*1.7)}Q${w*(x+(x-.45)*.25)} ${S*.84} ${w*(x+(x-.45)*.7)} ${S}`,'rgba(40,16,60,.3)',7*u);oval(g,w*.45,a+1,w*.052,4*u,'#3a1838')});
  const front=bake(w,h,d,g=>{const y=h-(h>300?74:26)*u;g.fillStyle=lin(g,0,y,0,h,'#ffe3a8','#f0b96b');g.beginPath();g.moveTo(0,y+16);g.quadraticCurveTo(w*.4,y-20,w,y+8);g.lineTo(w,h);g.lineTo(0,h);g.fill();
    if(h>300){const X=w*.93,Y=h-44*u,tx=w*.79,ty=h*.34;g.lineCap='round';line(g,`M${X} ${Y}Q${X+18} ${h*.6} ${tx} ${ty}`,'#6b3b22',17*u);for(let i=1;i<9;i++){const q=i/9,x=(1-q)**2*X+2*(1-q)*q*(X+18)+q*q*tx,y=(1-q)**2*Y+2*(1-q)*q*h*.6+q*q*ty;seg(g,x-7*u,y,x+7*u,y-3,'#8f5a34',2.4)}
      for(const a of[-2.95,-2.4,-1.8,-1,-.35,.15,2.75])at(g,tx,ty,a,u*1.05,g=>{shape(g,'M0 0Q40-34 104 8 58-8 42 4 20 2 0 6z','#1c6b4a');line(g,'M0 0Q42-20 96 5','#43a86b',2.6)});for(const[x,y]of[[-6,7],[7,9],[0,15]])disc(g,tx+x*u,ty+y*u,7.5*u,'#5a3018');
      at(g,w*.13,h-32*u,-.3,u*1.02,g=>flower(g,'#ff4f7d','#a3123f'));at(g,w*.27,h-17*u,.5,u*.72,g=>flower(g,'#ffd23e','#c25a12'));
      at(g,w*.56,h-29*u,0,u,g=>{oval(g,2,11,34,6,'rgba(120,60,20,.3)');for(const[x,y,r]of[[-24,7,-.6],[22,8,.6],[-15,12,.2],[14,12,-.2]])oval(g,x,y,12,5,'#5fae6b',r);oval(g,33,-1,9,7,'#5fae6b');disc(g,36,-3,1.7,'#14301c');oval(g,0,0,26,16,'#2f7a4a');for(const[x,y]of[[-11,-3],[0,-7],[11,-3],[-5,5],[6,5]])oval(g,x,y,5,4,'#8fce7a')})}});
  return{u,S,back,mount,front,tide:0,swell:1,B:[],P:[],jump:0,jy:0,spin:0,sx:w/2,wake:[]}},
pose(I,c){c.B.push([I.w*.24,I.h*.6,.75,0,'#ff4f7d','#a3123f',.8])},
click(I,c,right){if(right){for(let i=0;i<34;i++)c.P.push([I.w*.45+rnd(-6,6),c.S*.38,rnd(-1.8,1.8),rnd(-5.5,-2),rnd(.7,1.5),rnd(3,6),pick(['#ff5a1f','#ffc22e','#fff0a8','#e8322f']),.12]);return}
  if(c.B.length<14){const[f,m]=pick([['#ff4f7d','#a3123f'],['#fff','#ff6b8f'],['#ffd23e','#c25a12'],['#ff8a5c','#a3281f']]);c.B.push([I.x,I.y,0,rnd(-1,1),f,m,rnd(.85,1.25)])}},
key(I,c){for(let i=0;i<2;i++)c.P.push([rnd(.1,.9)*I.w,I.h*.9,rnd(-.4,.4),rnd(-2.4,-1.4),1.1,3,pick(['#fff','#c9fbff','#ffd23e']),.02])},flip(I,c,n){c.swell=1.9;if(!c.jump)c.jump=-7},
draw(g,I,c){const{w,h,k,t}=I,{u,S}=c,on=I.on,E=on*on*(3-2*on);c.tide+=((I.touching||I.speed>.2?.035:.02)+Math.abs(I.vx)*.0025)*k;c.swell+=(1+clamp(Math.abs(I.sv)*.09,0,1.3)-c.swell)*.06*k;
  g.drawImage(c.back,0,0,w,h);const sy=S*(1.05-.62*E),r=Math.min(w*.17,S*.32);disc(g,w*.73,sy,r*1.9,rad(g,w*.73,sy,r*1.9,'rgba(255,238,170,.7)','rgba(255,200,120,0)'));disc(g,w*.73,sy,r,'#fff0b0');g.drawImage(c.mount,0,0,w,S);
  for(let i=0;i<4;i++){const z=(t*.13+i*.25)%1;g.globalAlpha=(1-z)*.45;disc(g,w*.45+sin(z*4+i)*9+z*24,S*.36-z*S*.3,(6+z*17)*u,'#f6dfe6')}g.globalAlpha=1;
  const n=5,span=h-S,Y=(i,x)=>S+span*(i*.155)+sin(x*.021*(1+.1*i)+c.tide*(2.2-i*.2)*(i%2?1:-1)+i*2)*(3+i*2.7)*c.swell*u;
  const ink=[['#ffb27a','#5cb8b5'],['#48c3c2','#22a0b0'],['#23a6b4','#13839c'],['#178ba6','#0f6b8c'],['#0f7597','#0a5478']];
  const wave=i=>{g.fillStyle=lin(g,0,S+span*i*.155-12,0,S+span*(i*.155+.24),...ink[i]);g.beginPath();g.moveTo(0,h);for(let x=0;x<=w+8;x+=8)g.lineTo(x,Y(i,x));g.lineTo(w,h);g.fill();g.strokeStyle=`rgba(255,255,255,${.35+i*.12})`;g.lineWidth=1.6+i*.75;g.beginPath();for(let x=0;x<=w+8;x+=8)x?g.lineTo(x,Y(i,x)):g.moveTo(x,Y(i,x));g.stroke()};
  for(let i=0;i<3;i++)wave(i);if(E>.1){g.globalAlpha=E*.6;for(let i=0;i<8;i++){const y=S+7+i*8,q=(r*.9)*(1-i*.09)*(.7+.3*sin(t*3+i*2));seg(g,w*.73-q,y,w*.73+q,y,'#fff0b0',2.4)}g.globalAlpha=1}
  /* surfer */c.sx+=(I.x-c.sx)*.2*k;if(!c.jump&&I.vy<-9)c.jump=-Math.min(12,5-I.vy*.35);if(c.jump){c.jy+=c.jump*k;c.jump+=.55*k;c.spin+=.13*k*Math.sign(I.vx||1);if(c.jy>=0){c.jy=0;c.jump=0;c.spin=0;burst(c.P,c.sx,Y(3,c.sx),16,3.4,.7,4,['#fff','#c9fbff'],.13)}}
  const X=clamp(c.sx,26*u,w-26*u),y=Y(3,X),sl=Math.atan2(Y(3,X+14)-Y(3,X-14),28),m=I.vx<-.6?-1:I.vx>.6?1:(c.face||1);c.face=m;
  if(I.speed>1.2&&!c.jy&&on>.4)c.P.push([X-m*30*u,y+2,-m*rnd(.5,2.2),rnd(-2.2,-.6),.55,rnd(2,4.6)*u,'rgba(255,255,255,.85)',.11]);
  g.globalAlpha=clamp(on*2,0,1);at(g,X,y-6*u+c.jy,sl+clamp(I.vx*.01,-.2,.2)+c.spin,u*1.32,g=>{g.scale(m,1);shape(g,'M-37 3Q-32-4 0-3T41-7Q32 7 0 7T-37 3z','#ffd23e');line(g,'M-32 2.5Q0 0 34-3','#ff5f86',2.6);line(g,'M-9-3L-6-15 2-21M12-4L10-15 2-21','#a8623a',6.4);line(g,'M-8-14L2-21 10-14','#e8322f',9);line(g,'M2-21L5-38','#a8623a',10);const b=sin(t*6)*3;line(g,`M4-35L-14 ${-34+b}M5-35L23 ${-38-b}`,'#a8623a',5);disc(g,7,-47,7.6,'#a8623a');shape(g,'M-1-47Q-3-57 8-56 16-54 14-49 6-52 3-46 2-38-5-38 0-42-1-47z','#2a1410')});g.globalAlpha=1;
  wave(3);wave(4);g.drawImage(c.front,0,0,w,h);const fo=h-(h>300?74:26)*u;g.fillStyle='rgba(255,255,255,.8)';g.beginPath();g.moveTo(0,fo+4+sin(c.tide*2)*3+sin(c.tide*1.3)*7);for(let x=16;x<=w+16;x+=16)g.lineTo(x,fo+4-Math.sin(x/w*2.4)*16+sin(x*.05+c.tide*2)*3+sin(c.tide*1.3)*7);for(let x=w+16;x>-16;x-=16)g.lineTo(x,fo-4-Math.sin(x/w*2.4)*16+sin(x*.05+c.tide*2)*3+sin(c.tide*1.3)*7);g.fill();
  fly(c.P,g,k,p=>{g.globalAlpha=clamp(p[4]*1.5,0,1);disc(g,p[0],p[1],p[5],p[6])});
  for(let i=c.B.length;i--;){const b=c.B[i];b[2]+=k/60;if(b[2]>2.2){c.B.splice(i,1);continue}b[1]-=.35*k;const q=b[2],e=q<.3?1.15*sin(q/.3*1.75):1;g.globalAlpha=clamp((2.2-q)*2,0,1);at(g,b[0]+sin(q*3+b[3])*7,b[1],q*.55+b[3],Math.max(.02,e)*b[6]*u,g=>flower(g,b[4],b[5]));g.globalAlpha=1}
  if(on<1){box(g,0,0,w,h,`rgba(14,14,58,${.68*(1-E)})`);g.globalAlpha=1-E;for(let i=0;i<30;i++)disc(g,(i*71)%w,(i*37)%(S*.8),1+i%3*.4,'#fff');disc(g,w*.24,S*.32,17*u,'#fff6d8');disc(g,w*.24+7*u,S*.32-4*u,15*u,'#29245e');g.globalAlpha=1}
  if(h>420){g.globalAlpha=.25+.75*E;say(g,'CouchPad',w*.5+1.5,h*.066+2.5,w*.135,'#7a1f45');say(g,'CouchPad',w*.5,h*.066,w*.135,'#fff6e6');g.globalAlpha=1}}}})());
/* ---- UFO (wild card): fly the saucer. Click over a cow to borrow it ---- */
add('ufo','UFO',{face:'look-ufo,system-ui',linger:3200,busy:(I,c)=>c.beam>.03||c.P.length||c.cows.some(q=>q.up>0||q.fall),
make(w,h,d,I,old){const u=Math.max(.6,Math.min(1.15,Math.min(w/320,h/330))),G=h*(h>300?.78:.74);
  const back=bake(w,h,d,g=>{box(g,0,0,w,h,lin(g,0,0,0,G,'#0a0f2e','#1b2a63','#3f5a94','#8a7fb0'));for(let i=0;i<90;i++)disc(g,rnd(0,w),rnd(0,G*.8),rnd(.4,1.5),i%6?'#fff':'#ffe9a8');
    const X=w*.8,Y=h*(h>300?.2:.26),r=34*u;disc(g,X,Y,r*2,rad(g,X,Y,r*2,'rgba(255,246,205,.4)','rgba(255,246,205,0)'));disc(g,X,Y,r,'#fff3c4');for(const[a,b,q]of[[-.3,-.2,.24],[.35,.1,.17],[-.05,.45,.14]])disc(g,X+a*r,Y+b*r,q*r,'#e9d79a');
    for(const[y,f,a]of[[.88,'#33507a',26],[.95,'#264a5a',18]]){g.fillStyle=f;g.beginPath();g.moveTo(0,h);for(let x=0;x<=w+10;x+=10)g.lineTo(x,G*y-sin(x*.016+a)*a*u);g.lineTo(w,h);g.fill()}
    g.fillStyle=lin(g,0,G,0,h,'#2f7a4a','#164a33');g.fillRect(0,G,w,h-G);
    at(g,w*.17,G+4,0,u,g=>{poly(g,'#7a1f2b',-34,0,-34,-36,-22,-56,0,-66,22,-56,34,-36,34,0);poly(g,'#3b1220',-39,-35,-25,-59,0,-71,25,-59,39,-35,33,-33,21,-53,0,-63,-21,-53,-33,-33);g.strokeStyle='#ffe2c4';g.lineWidth=2.4;g.strokeRect(-13,-28,26,28);line(g,'M-13-28L13 0M13-28L-13 0','#ffe2c4',2.2);disc(g,0,-44,5.4,'#ffd76b')});
    for(let i=0;i<Math.ceil(w/30)+1;i++){rr(g,i*30*1-3,G+7,5,19*u,2,'#d9cfb4')}box(g,0,G+12,w,3,'#d9cfb4');box(g,0,G+19*u,w,3,'#d9cfb4');
    for(let r=0;r<4;r++)for(let i=0;i<16;i++)line(g,`M${(i+.5*(r%2))*w/15} ${G+42*u+r*24*u}q-2-8-6-11m6 11q0-9 1-14m-1 14q3-7 7-10`,'#4fae5f',2)});
  const ship=bake(170,100,d,g=>{g.translate(85,56);oval(g,0,-12,33,31,lin(g,-20,-40,24,6,'#e9fffb','#8fe6d9','#3f9aa0'));oval(g,0,-7,12,14,'#58c94a');oval(g,-5,-11,4,5.6,'#0c1a10',.3);oval(g,5,-11,4,5.6,'#0c1a10',-.3);line(g,'M-4-2Q0 1 4-2','#0c1a10',1.8);line(g,'M-4-20L-9-29M4-20L9-29','#58c94a',2);disc(g,-9,-30,2.6,'#ffd23e');disc(g,9,-30,2.6,'#ffd23e');oval(g,-14,-24,6,12,'rgba(255,255,255,.65)',.5);
    g.fillStyle=lin(g,0,-10,0,30,'#f4f6ff','#aab4d6','#4d5688');g.beginPath();g.ellipse(0,8,76,20,0,0,TAU);g.fill();oval(g,0,1,46,9,'#dfe5fb');oval(g,0,22,32,8,'#2b335f')});
  return{u,G,back,ship,X:w/2,Y:h*.3,beam:0,spin:0,got:old?old.got:0,P:[],cows:Array.from({length:3},(_,i)=>({x:w*(.36+i*.24),dx:i%2?1:-1,up:0,fall:0,vy:0,z:i})),say:0}},
pose(I,c){c.beam=1;c.cows[1].x=c.X;c.cows[1].up=70},
click(I,c){c.beam=1.35},key(I,c){c.spin+=1.2},flip(I,c,n){I.px+=n*190},
draw(g,I,c){const{w,h,k,t,on}=I,{u,G}=c,low=G-86*u;
  const tx=clamp(I.x,44*u,w-44*u),ty=mix(G-16*u,clamp(I.y*.62+20*u,46*u,Math.max(50*u,low)),on*on*(3-2*on));c.X+=(tx-c.X)*.14*k;c.Y+=(ty+sin(t*2)*4*on-c.Y)*.14*k;c.spin+=(.045+I.speed*.015+Math.abs(I.sv)*.03)*k;
  c.beam=I.hold&&on>.5?1.3:Math.max(0,c.beam-k/62);const B=clamp(c.beam*3,0,1)*on;
  g.drawImage(c.back,0,0,w,h);const Y1=G+34*u,wide=t=>mix(20,56,t)*u;
  if(B>.02){oval(g,c.X,Y1,60*u,13*u,`rgba(214,255,120,${.5*B})`);poly(g,lin(g,0,c.Y,0,Y1,`rgba(226,255,150,${.85*B})`,`rgba(196,255,60,${.28*B})`),c.X-20*u,c.Y+18*u,c.X+20*u,c.Y+18*u,c.X+56*u,Y1,c.X-56*u,Y1);for(let i=0;i<5;i++){const z=1-(t*1.1+i*.2)%1,y=mix(c.Y+20*u,Y1,z);g.strokeStyle=`rgba(255,255,255,${.6*B*(1-Math.abs(z-.5))})`;g.lineWidth=2.4;g.beginPath();g.ellipse(c.X,y,wide(z),wide(z)*.2,0,0,TAU);g.stroke()}}
  for(const q of c.cows){const y0=G+(26+q.z*13)*u;if(B>.4&&Math.abs(q.x-c.X)<50*u&&!q.fall)q.up+=(1.7+q.up*.022)*k;else if(q.up>0){q.fall=1}
    if(q.fall){q.vy+=.34*k;q.up-=q.vy*k;if(q.up<=0){q.up=0;q.fall=0;q.vy=0;for(let i=0;i<8;i++)c.P.push([q.x+rnd(-14,14),y0+12*u,rnd(-1.4,1.4),rnd(-1.6,-.3),.5,rnd(2,4),'#8fce7a',.08])}}
    else if(!q.up&&on>.3){q.x+=q.dx*.16*k;if(q.x<30*u||q.x>w-30*u)q.dx*=-1}
    if(q.up>0&&!q.fall)q.x+=(c.X-q.x)*.07*k;const y=y0-q.up;
    if(q.up>0&&!q.fall&&y<c.Y+30*u){c.got++;c.say=1;burst(c.P,c.X,c.Y+16*u,16,2.6,.7,3.4,['#c4ff3c','#fff']);q.up=0;q.vy=0;q.x=Math.random()<.5?-26*u:w+26*u;q.dx=q.x<0?1:-1;q.x=clamp(q.x,31*u,w-31*u)}
    const sc=u*(q.up>0?clamp((y-c.Y)/(70*u),.35,1):1)*(1+q.z*.1);if(!q.up)oval(g,q.x,y0+17*u,24*u,5*u,'rgba(4,30,20,.4)');
    at(g,q.x,y,q.up>0?sin(t*5+q.z)*.4+(q.fall?q.up*.01:0):0,sc,g=>{g.scale(q.dx,1);const f=q.up>0?sin(t*18)*6:0;for(const[x,m]of[[-15,1],[-8,-1],[9,1],[16,-1]])seg(g,x,6,x+f*m*.7,18,'#f4efe4',5);line(g,`M-22-4Q-30 0-28 ${10+f*.5}`,'#f4efe4',2.4);oval(g,0,0,24,13,'#f4efe4');oval(g,-9,-4,8,6,'#2b2430');oval(g,8,3,7,5,'#2b2430');oval(g,-1,11,6,4,'#f7a6b4');oval(g,26,-9,9,8,'#f4efe4');oval(g,33,-6,5,5,'#f7a6b4');oval(g,20,-16,5,3,'#2b2430',-.5);q.up>0?(disc(g,27,-11,3.6,'#fff'),disc(g,27.6,-11,1.6,'#1b1320')):disc(g,27,-11,1.7,'#1b1320')});
    if(q.up>20&&!q.fall&&I.keys%2===0)say(g,'MOO?!',q.x+(q.x>w*.6?-52:52)*u,y-14*u,19*u,'#fff')}
  fly(c.P,g,k,p=>{g.globalAlpha=clamp(p[4]*2,0,1);disc(g,p[0],p[1],p[5],p[6])});
  at(g,c.X,c.Y,clamp(I.vx*.022,-.36,.36),u*1.05,g=>{g.drawImage(c.ship,-85,-56,170,100);for(let i=0;i<7;i++){const a=(i-3)/3.4,o=on>.4&&((i+(c.spin|0))%3===0),x=a*66,y=10+(1-a*a)*7;if(o)disc(g,x,y,10,rad(g,x,y,10,'rgba(196,255,60,.8)','rgba(196,255,60,0)'));disc(g,x,y,4.2,o?'#f2ffc4':on>.4?'#7a8a3a':'#4a5070')}});
  if(on<.45)for(let i=0;i<3;i++){const z=(t*.5+i*.33)%1;g.globalAlpha=1-z;say(g,'Z',c.X+22*u+i*7+z*18,c.Y-36*u-z*40,(18+z*14)*u,'#dcffd6');g.globalAlpha=1}
  if(on<1)box(g,0,0,w,h,`rgba(4,6,24,${.45*(1-on)})`);
  c.say*=Math.pow(.97,k);if(h>300){rr(g,12,12,96,32,9,'rgba(10,15,46,.75)');say(g,'COWS '+c.got,60,29,20+c.say*5,'#c4ff3c')}}});
/* ---- cat (wild card): pet the belly. Click too fast and you'll regret it ---- */
add('cat','Cat belly',{face:'look-cat,system-ui',linger:3600,busy:(I,c)=>c.swat>0||c.P.length,
make(w,h,d,I){const tall=h>300,u=tall?Math.min(w/318,h/560):Math.min(w/330,h/200);
  const base=bake(w,h,d,g=>{const F='#f2a65a',D='#d97e34';box(g,0,0,w,h,'#f7d9bf');for(let y=0;y<h+20;y+=26)for(let x=(y/26%2)*26;x<w+20;x+=52)rr(g,x,y,26,26,7,'#f3c7a8');
    if(!tall)return;const X=w/2;g.save();g.translate(X,0);g.scale(u,h/560);
    line(g,'M96 470Q176 470 150 392','#f2a65a',34);line(g,'M128 462Q142 455 146 446M155 430Q150 420 152 410',D,30);
    for(const m of[-1,1]){oval(g,m*104,474,42,58,F,m*-.35);oval(g,m*122,508,27,23,'#fff3e2');for(const[x,y,r]of[[122,512,10],[108,499,5],[118,493,5],[130,494,5],[138,502,5]])oval(g,m*x,y,r,r*.85,'#ff9db0')}
    g.fillStyle=F;g.beginPath();g.moveTo(-92,196);g.bezierCurveTo(-160,300,-156,470,-96,522);g.quadraticCurveTo(0,566,96,522);g.bezierCurveTo(156,470,160,300,92,196);g.fill();
    for(const m of[-1,1])for(const[y,L]of[[262,34],[306,42],[352,44],[398,38]])line(g,`M${m*(141-(y<300?18:y>380?6:2))} ${y}q${-m*L*.6} 4 ${-m*L} 16`,D,13);
    oval(g,0,372,98,140,'#fff3e2');g.restore()});
  return{tall,u,base,joy:0,pets:[],P:[],taps:[],swat:0,sx:0,sy:0,mad:0,ear:0,side:1,tail:0}},
pose(I,c){c.joy=.9;for(let i=0;i<3;i++)c.P.push([I.w*(.3+i*.2),I.h*.42-i*16,0,-.5,1,15,'#ff5f7a',0])},
click(I,c){c.taps.push(I.t);c.taps=c.taps.filter(q=>I.t-q<1.5);if(c.taps.length>4){c.swat=1;c.mad=1;c.joy=0;c.sx=I.x;c.sy=I.y;c.side=I.x<I.w/2?-1:1;c.taps=[]}else if(!c.mad)c.P.push([I.x,I.y-10,rnd(-.4,.4),-1.1,1,17,'#ff5f7a',0])},
key(I,c){c.ear=1},
draw(g,I,c){const{w,h,k,t,on}=I,{tall,u}=c,v=tall?h/560:u;g.drawImage(c.base,0,0,w,h);
  c.joy=clamp(c.joy+((I.touching?I.speed*.0026:0)-.0045)*k,0,1);c.mad*=Math.pow(.975,k);if(c.mad<.05)c.mad=0;c.ear*=Math.pow(.88,k);const purr=c.joy>.35&&!c.mad?sin(t*62)*c.joy*1.3:0;
  /* fur you brush */if(I.touching&&I.speed>.6)c.pets.push([I.x,I.y,Math.atan2(I.vy,I.vx),1]);while(c.pets.length>60)c.pets.shift();
  if(tall){g.save();g.beginPath();g.ellipse(w/2,372*v,96*u,138*v,0,0,TAU);g.clip();for(let y=0;y<9;y++)for(let x=0;x<7;x++){const X=w/2+(x-3+(y%2)*.5)*27*u,Y=(258+y*29)*v,dx=X-I.x,dy=Y-I.y,D=Math.hypot(dx,dy),q=I.touching?Math.max(0,1-D/(76*u)):0,a=1.57+clamp(I.vx*.12,-1.2,1.2)*q;seg(g,X,Y,X+cos(a)*11*u,Y+sin(a)*11*u*(1+q*.4),q>.1?'#e9a873':'#f0d2b4',3.2)}g.restore()}
  for(let i=c.pets.length;i--;){const q=c.pets[i];q[3]-=.028*k;if(q[3]<=0){c.pets.splice(i,1);continue}g.globalAlpha=q[3]*.75;at(g,q[0],q[1],q[2],u,g=>{for(const y of[-13,0,13])line(g,`M-10 ${y}q8 ${y*.2-3} 19 0`,'#d99a62',2.8)});g.globalAlpha=1}
  /* head */const X=w/2+purr,Y=tall?126*v:h*.56,s=tall?u*1.02:u*1.12,lx=clamp((I.x-X)/(150*u),-1,1),ly=clamp((I.y-Y)/(210*u),-1,1);
  at(g,X,Y,lx*.07,s,g=>{for(const m of[-1,1]){g.save();g.translate(m*56,-52);g.rotate(m*(.1+c.mad*.75+c.ear*.35*sin(t*40)));shape(g,`M${m*-36} 26Q${m*-14}-44 ${m*20}-50 ${m*38}-14 ${m*28} 40z`,'#f2a65a');shape(g,`M${m*-20} 18Q${m*-6}-28 ${m*15}-33 ${m*25}-8 ${m*18} 26z`,'#ff9db0');g.restore()}
    oval(g,0,4,94,76,'#f2a65a');line(g,'M0-70V-42M-21-67L-17-43M21-67L17-43','#d97e34',11);for(const m of[-1,1])line(g,`M${m*91} 2q${-m*17} 2 ${-m*24} 6M${m*87} 25q${-m*15}-2 ${-m*22} 2`,'#d97e34',9);
    oval(g,-21,34,31,25,'#fff3e2');oval(g,21,34,31,25,'#fff3e2');oval(g,0,55,21,13,'#fff3e2');
    const shut=1-on,happy=c.joy>.55&&!c.mad;for(const m of[-1,1]){const x=m*39,y=-6;if(shut>.6||happy)line(g,shut>.6?`M${x-19} ${y}Q${x} ${y+15} ${x+19} ${y}`:`M${x-19} ${y+7}Q${x} ${y-17} ${x+19} ${y+7}`,'#4a2110',6);else{oval(g,x,y,21,(c.mad?17:21)*(1-shut),'#fff');oval(g,x,y,18.5,(c.mad?15:18.5)*(1-shut),'#7fbf4a');const p=c.mad>.1?4:9+I.click*5;oval(g,x+lx*7,y+ly*6,p,Math.min(16,p*1.5)*(1-shut),'#1d1009');disc(g,x+lx*7+3.5,y+ly*6-5,3.6,'#fff');if(c.mad)poly(g,'#f2a65a',x-24,y-24,x+24,y-24,m<0?x+24:x-24,y-1,m<0?x-24:x+24,y-15)}}
    shape(g,'M-10 17Q0 13 10 17 7 27 0 29-7 27-10 17z','#ff7f96');if(c.mad>.1){oval(g,0,47,14,13,'#8c2a35');poly(g,'#fff',-10,37,-4,37,-7,46);poly(g,'#fff',10,37,4,37,7,46)}else line(g,'M0 29V35Q-3 44-15 42M0 35Q3 44 15 42','#4a2110',4);
    for(const m of[-1,1])for(const y of[26,35,44])line(g,`M${m*49} ${y}Q${m*80} ${y-5+(y-35)*.4} ${m*111} ${y+(y-35)*1.1+sin(t*3+y)*2*c.joy}`,'#fff',2.4)});
  /* paws */for(const m of[-1,1]){const hx=w/2+m*(tall?88:112)*u,hy=tall?222*v:h*.96;let x=hx,y=hy+(I.on>.5&&c.joy>.4?sin(t*5+m)*6*u*c.joy:0);if(c.swat>0&&m===c.side){const a=c.swat>.75?(1-c.swat)*4:c.swat/.75;x=mix(hx,c.sx,a);y=mix(hy,c.sy,a)}
    if(tall||c.swat>0&&m===c.side)seg(g,w/2+m*(tall?100:140)*u,tall?258*v:h+30,x,y,'#f2a65a',44*u);at(g,x,y,m*.2,u*(c.swat>0&&m===c.side?1.35:1),g=>{oval(g,0,0,29,26,'#fff3e2');for(const q of[-11,0,11]){line(g,`M${q}-23V-11`,'#d9a878',2.6);if(c.swat>0&&m===c.side)poly(g,'#4a2110',q-3-2,-21,q+3-2,-21,q-2,-36)}if(c.swat>0&&m===c.side){oval(g,0,7,11,9,'#ff9db0');for(const q of[-12,0,12])disc(g,q,-8,4.4,'#ff9db0')}})}
  if(c.swat>0){c.swat-=k/48;if(c.swat>.35){at(g,c.sx,c.sy,-.3,u,g=>{for(const q of[-15,0,15])line(g,`M${q-9}-40Q${q+5} 0 ${q-5} 42`,'rgba(140,16,32,.75)',5)});say(g,'Hsss!',clamp(c.sx-c.side*70*u,58*u,w-58*u),clamp(c.sy-58*u,24,h-20),36*u,'#8c1020')}if(c.swat<0)c.swat=0}
  for(let i=c.P.length;i--;){const p=c.P[i];p[0]+=p[2]*k;p[1]+=p[3]*k;p[4]-=k/70;if(p[4]<=0){c.P.splice(i,1);continue}g.globalAlpha=clamp(p[4]*2,0,1);at(g,p[0]+sin(p[4]*9)*5,p[1],0,p[5]/22*u,g=>shape(g,'M0 18Q-24 2-19-10-11-20 0-8 11-20 19-10 24 2 0 18z',p[6]));g.globalAlpha=1}
  if(c.joy>.35&&!c.mad)for(let i=0;i<2;i++){const z=(t*.55+i*.5)%1;g.globalAlpha=(1-z)*c.joy;say(g,'prrr',w*(i?.84:.16)+purr*2,(tall?h*.36:h*.4)-z*38,(19+z*9)*Math.max(u,.7),'#a8481c');g.globalAlpha=1}
  if(on<.45)for(let i=0;i<3;i++){const z=(t*.45+i*.33)%1;g.globalAlpha=1-z;say(g,'z',w/2+(70+i*9+z*16)*u,Y-(60+z*46)*u,(24+z*16)*u,'#6b3216');g.globalAlpha=1}
  if(on<1)box(g,0,0,w,h,`rgba(50,20,40,${.42*(1-on)})`)}});
/* ---- dragon's lair (wild card): it wakes when you connect, and it's watching ---- */
add('dragon',"Dragon's lair",{face:'look-dragon,serif',linger:3200,busy:(I,c)=>c.fire>.03||c.P.length,
make(w,h,d,I){const E=Math.min(w*.46,h*(h>300?.3:.62)),cy=h*(h>300?.44:.5),R=E*.62;
  const scales=(a,b,hi)=>bake(w,h,d,g=>{box(g,0,0,w,h,a);const s=h>300?31:26;for(let y=-1;y<h/(s*.62)+2;y++)for(let x=-1;x<w/s+2;x++){const X=(x+(y%2?.5:0))*s,Y=y*s*.62,D=Math.hypot((X-w/2)/w,(Y-cy)/h),v=clamp(1-D*1.25,.14,1);g.fillStyle=lin(g,X-s*.4,Y-s*.3,X+s*.3,Y+s*.7,hi(v*1.15),hi(v*.55),b);g.beginPath();g.moveTo(X-s*.54,Y-s*.1);g.quadraticCurveTo(X-s*.5,Y+s*.52,X,Y+s*.82);g.quadraticCurveTo(X+s*.5,Y+s*.52,X+s*.54,Y-s*.1);g.closePath();g.fill();g.strokeStyle='rgba(8,2,6,.75)';g.lineWidth=1.8;g.stroke();g.strokeStyle=`rgba(255,220,190,${v*.3})`;g.lineWidth=1.3;g.beginPath();g.moveTo(X-s*.36,Y+s*.08);g.quadraticCurveTo(X-s*.3,Y+s*.4,X-s*.04,Y+s*.6);g.stroke()}});
  const back=scales('#1d060b','#2b070d',v=>`rgb(${30+170*v|0},${10+26*v|0},${18+24*v|0})`),gold=scales('#5a1f08','#8a3208',v=>`rgb(${120+135*v|0},${50+140*v|0},${12+60*v|0})`);
  const iris=bake(R*2,R*2,d,g=>{const m=R;g.beginPath();g.arc(m,m,R,0,TAU);g.fillStyle=rad(g,m,m,R,[0,'#fff6a0'],[.32,'#ffd22e'],[.62,'#ff8a12'],[.88,'#c22f08'],[1,'#3b0a04']);g.fill();g.globalAlpha=.55;for(let i=0;i<120;i++){const a=i/120*TAU+rnd(-.02,.02),r0=R*rnd(.18,.3),r1=R*rnd(.6,.94);seg(g,m+cos(a)*r0,m+sin(a)*r0,m+cos(a)*r1,m+sin(a)*r1,pick(['#fff3a0','#ff6a10','#8c2404','#ffb52e']),rnd(.8,2.4))}g.globalAlpha=1;g.strokeStyle='#2a0603';g.lineWidth=R*.07;g.beginPath();g.arc(m,m,R*.96,0,TAU);g.stroke()});
  const flame=['255,50,6','255,96,14','255,160,40','255,226,130'].map(q=>bake(64,64,1,g=>{g.fillStyle=rad(g,32,32,32,[0,`rgba(${q},.5)`],[.45,`rgba(${q},.26)`],[1,`rgba(${q},0)`]);g.fillRect(0,0,64,64)}));
  return{E,cy,R,back,gold,iris,flame,ex:0,ey:0,slit:.3,blink:0,next:2,shine:-1,fire:0,fx:w/2,P:[]}},
pose(I,c){c.fire=.8;c.fx=I.w*.5;for(let i=0;i<90;i++){const q=rnd(0,1);c.P.push([I.w*(.5+rnd(-.42,.42)*(1-q*.6)),I.h*(1.02-q*.34),rnd(-.5,.5),rnd(-2,-1),rnd(.35,.9)*(1-q*.4),rnd(20,42)*(1-q*.4),q<.35?3:q<.6?2:Math.random()*2|0,0])}},
click(I,c,right){c.fire=1;c.fx=I.x;if(right)c.blink=1},key(I,c){for(let i=0;i<3;i++)c.P.push([rnd(0,I.w),I.h+4,rnd(-.5,.5),rnd(-3.6,-2),rnd(.9,1.5),rnd(1.6,3.2),pick(['#ffb52e','#ff6a1c','#ffe98a']),0])},flip(I,c,n){c.shine=n>0?-.2:1.2;c.dir=n},
draw(g,I,c){const{w,h,k,t,on}=I,{E,cy,R}=c,cx=w/2;g.drawImage(c.back,0,0,w,h);
  /* a band of light runs down the scales when you scroll */c.shine+=(I.sv*.0042)*k;if(Math.abs(I.sv)>.3){const y=(((c.shine%1.4)+1.4)%1.4-.2)*h,q=h*.13;g.save();g.beginPath();g.moveTo(0,y-q);g.lineTo(w,y-q-34);g.lineTo(w,y+q-34);g.lineTo(0,y+q);g.closePath();g.clip();g.globalAlpha=clamp(Math.abs(I.sv)/9,0,.95);g.drawImage(c.gold,0,0,w,h);g.restore()}
  if(I.touching||I.speed>1){const q=Math.min(w*.34,130);g.save();g.beginPath();g.arc(I.x,I.y,q*.52,0,TAU);g.clip();g.globalAlpha=.34;g.drawImage(c.gold,0,0,w,h);g.restore()}
  c.ex+=(clamp((I.x-cx)/(w*.5),-1,1)-c.ex)*.2*k;c.ey+=(clamp((I.y-cy)/(h*.5),-1,1)-c.ey)*.2*k;c.slit+=((.17+Math.min(I.speed*.012,.3)+c.fire*.28)-c.slit)*.16*k;
  c.next-=k/60;if(c.next<0){c.blink=1;c.next=rnd(2.5,6)}c.blink=Math.max(0,c.blink-k/15);const lid=clamp(on*(1-sin(c.blink*Math.PI)),0,1),op=.04+.96*lid;
  const eye=(q,o)=>{const p=new Path2D(),a=E*q,b=E*.6*q*o;p.moveTo(cx-a,cy+E*.1);p.bezierCurveTo(cx-a*.6,cy-b*1.12,cx+a*.36,cy-b*1.32,cx+a,cy-E*.13);p.bezierCurveTo(cx+a*.62,cy+b*.95,cx-a*.42,cy+b*1.2,cx-a,cy+E*.1);return p};
  g.fillStyle='rgba(10,2,5,.6)';g.fill(eye(1.24,1.18));line(g,eye(1.17,1.1),'#7a1f1a',E*.1);line(g,eye(1.12,1.06),'#c9502a',E*.028);
  g.save();const hole=eye(1,op);g.clip(hole);g.fillStyle=rad(g,cx,cy,E,'#ffd98a','#c25a10','#3b0d05');g.fillRect(cx-E,cy-E,E*2,E*2);const x=cx+c.ex*E*.3,y=cy+c.ey*E*.13;g.drawImage(c.iris,x-R,y-R,R*2,R*2);
  const sw=R*c.slit;g.fillStyle='#0c0204';g.beginPath();g.moveTo(x,y-R*.88);g.quadraticCurveTo(x+sw*1.6,y,x,y+R*.88);g.quadraticCurveTo(x-sw*1.6,y,x,y-R*.88);g.fill();
  oval(g,x-R*.34,y-R*.38,R*.17,R*.1,'rgba(255,255,255,.92)',-.6);disc(g,x+R*.3,y+R*.36,R*.05,'rgba(255,255,255,.65)');if(c.fire>.1){g.globalAlpha=c.fire*.5;for(let i=0;i<4;i++)oval(g,x+(i-1.5)*R*.24,y+R*(.62+sin(t*17+i)*.06),R*.08,R*.24,'#fff2a0');g.globalAlpha=1}
  g.fillStyle=lin(g,0,cy-E*.7,0,cy+E*.1,'rgba(20,2,4,.85)','rgba(20,2,4,0)');g.fillRect(cx-E,cy-E,E*2,E*1.1);g.restore();line(g,hole,'#170306',E*.05);
  /* brow and spikes */for(let i=0;i<7;i++){const a=i/6,X=cx+mix(-E*1.02,E*1.1,a),Y=cy-E*(.66+.3*sin(a*2.7)*(.5+.5*op))-E*.1,s=E*(.16+.13*sin(a*3.1));poly(g,'#1a0508',X-s*.8,Y+s*.75,X+s*.62,Y+s*.55,X+s*.5,Y-s*1.5);poly(g,'#e2a24a',X-s*.42,Y+s*.5,X+s*.42,Y+s*.36,X+s*.42,Y-s*1.2);poly(g,'#8a4f1c',X+s*.05,Y+s*.42,X+s*.42,Y+s*.36,X+s*.42,Y-s*1.2)}
  /* fire */if(c.fire>.03){for(let i=0;i<11*c.fire;i++){const o=rnd(-1,1);c.P.push([c.fx+o*52*(.6+c.fire*.5),h+14,-o*rnd(.2,1.6),rnd(-12,-5)*(.55+c.fire*.55)*(1.15-Math.abs(o)*.5)*Math.max(.5,h/600),rnd(.4,.85),rnd(22,46)*Math.max(.55,Math.min(1,h/420)),Math.abs(o)<.3?3:Math.abs(o)<.6?2:Math.random()*2|0,0])}while(c.P.length>200)c.P.shift();c.fire*=Math.pow(.95,k);if(c.fire<.03)c.fire=0}
  if((I.touching||on<.9)&&Math.random()<.16)c.P.push([rnd(0,w),h+4,rnd(-.4,.4),rnd(-2.6,-1.2),rnd(1,1.7),rnd(1.2,2.8),'#ff9a2b',0]);
  g.globalCompositeOperation='lighter';fly(c.P,g,k,p=>{if(typeof p[6]==='number'){const q=p[5]*(.35+p[4]*.95);p[0]+=sin(p[1]*.03+p[5])*.7*k;g.globalAlpha=clamp(p[4]*1.7,0,1);g.drawImage(c.flame[p[6]],p[0]-q,p[1]-q*1.45,q*2,q*2.9)}else{g.globalAlpha=clamp(p[4]*2,0,1);disc(g,p[0]+sin(p[4]*9)*3,p[1],p[5],p[6])}});g.globalCompositeOperation='source-over';
  if(on<1){box(g,0,0,w,h,`rgba(8,2,8,${.5*(1-on)})`);if(on<.4)for(let i=0;i<3;i++){const z=(t*.4+i*.33)%1;g.globalAlpha=1-z;say(g,'z',cx+(18+i*11+z*22)*E/140,cy-E*.5-z*E*.45,(26+z*20)*E/140,'#ffcf8a');g.globalAlpha=1}}}});
/* ---- neon pinball: a real ball. Swipes push it, and the click buttons are the flippers ---- */
add('pinball','Neon pinball',{face:'look-pinball,sans-serif',linger:5200,
make(w,h,d,I,old){const tall=h>250,s=Math.min(w/315,tall?h/430:1),cr=tall?Math.min(w*.5-12,h*.4):Math.min(30,h*.4);
  const bump=tall?[[w*.27,h*.27,25*s,'#ff2d8a'],[w*.73,h*.27,25*s,'#22e4ff'],[w*.5,h*.45,36*s,'#ffe13d']]:[.2,.4,.6,.8].map((q,i)=>[w*q,h*(i%2?.62:.4),Math.min(h*.2,20),['#ff2d8a','#22e4ff','#ffe13d','#b8ff3c'][i]]);
  const px=w*.25,py=h*.86,L=w*.185,guides=tall?[[10,h*.71,px,py],[w-10,h*.71,w-px,py]]:[];
  const back=bake(w,h,d,g=>{box(g,0,0,w,h,lin(g,0,0,0,h,'#4a1cc0','#26108a','#0d0638'));
    g.globalAlpha=.5;for(let i=0;i<14;i++){const a=i/14*TAU;poly(g,i%2?'#5a24d6':'#3a13a6',w/2,h*.45,w/2+cos(a)*w*1.4,h*.45+sin(a)*w*1.4,w/2+cos(a+TAU/14)*w*1.4,h*.45+sin(a+TAU/14)*w*1.4)}g.globalAlpha=1;
    if(tall){for(const q of[-1,1]){const X=v=>w/2+q*v;poly(g,'#ff2d8a',X(w*.42),h*.52,X(w*.42),h*.64,X(w*.27),h*.72);line(g,`M${X(w*.42)} ${h*.52}V${h*.64}L${X(w*.27)} ${h*.72}Z`,'#ffd0e6',2.5)}
      for(const u of guides){seg(g,...u,'rgba(184,255,60,.35)',13);seg(g,...u,'#d9ff7a',5)}}
    const m=6,r=new Path2D();r.moveTo(m,h+20);r.lineTo(m,cr+m);r.quadraticCurveTo(m,m,cr+m,m);r.lineTo(w-cr-m,m);r.quadraticCurveTo(w-m,m,w-m,cr+m);r.lineTo(w-m,h+20);
    g.save();const o=new Path2D(r);o.lineTo(w+30,h+20);o.lineTo(w+30,-30);o.lineTo(-30,-30);o.lineTo(-30,h+20);o.closePath();g.fillStyle='#120640';g.fill(o);g.restore();
    line(g,r,'#5a6282',12);line(g,r,'#f2f5ff',4)});
  return{tall,s,cr,bump,px,py,L,guides,back,r:Math.max(8,9*s),hit:bump.map(()=>0),f:[0,0],fv:[0,0],b:old&&old.b&&old.b.x<w&&old.b.y<h?old.b:{x:w*.62,y:h*.16,vx:-2,vy:0},trail:[],score:old?old.score:0,tilt:0,lamp:0,P:[]}},
pose(I,c){c.score=48250;c.b.x=I.w*.36;c.b.y=I.h*.62;c.hit[2]=1;c.f[1]=1},
click(I,c,right){c.f[right?1:0]=1.6;if(!c.tall){c.b.vy-=5;c.b.vx+=right?2:-2}},key(I,c){c.lamp++;c.score+=10},flip(I,c,n){c.b.vx+=n*7;c.b.vy-=3;c.tilt=n},
draw(g,I,c){const{w,h,k,t,on}=I,{s,b,r}=c;c.tilt*=Math.pow(.86,k);g.save();if(Math.abs(c.tilt)>.02)g.translate(c.tilt*6,0);g.drawImage(c.back,0,0,w,h);
  /* flippers: up fast, down slower */const ang=[0,0];for(let i=0;i<2;i++){c.f[i]=I.hold&&c.f[i]>.9?1.6:Math.max(0,c.f[i]-.12*k);const a=mix(.5,-.46,clamp(c.f[i],0,1));c.fv[i]=(c.fa?c.fa[i]:a)-a;ang[i]=a}const was=c.fa||ang;c.fa=ang;
  const at2=z=>c.tall?[0,1].map(i=>{const q=i?-1:1,x=i?w-c.px:c.px,a=mix(was[i],ang[i],z);return[x,c.py,x+q*cos(a)*c.L,c.py+sin(a)*c.L]}):[],flip=at2(1);
  if(on>.5){const n=5,dt=k/n,G=.13*clamp(h/420,.45,1.2);for(let z=0;z<n;z++){
    b.vy+=G*dt;b.vx+=I.vx*.022*dt;b.vy+=I.vy*.026*dt;if(I.touching){const X=I.x-b.x,Y=I.y-b.y,q=Math.hypot(X,Y)+30;b.vx+=X/q*.1*dt;b.vy+=Y/q*.1*dt}
    const v=Math.hypot(b.vx,b.vy),top=13*Math.max(.6,s);if(v>top){b.vx*=top/v;b.vy*=top/v}b.vx*=.9985;b.x+=b.vx*dt;b.y+=b.vy*dt;
    const m=12+r,bounce=(nx,ny,q=.72)=>{const u=b.vx*nx+b.vy*ny;if(u<0){b.vx-=(1+q)*u*nx;b.vy-=(1+q)*u*ny}};
    if(b.x<m){b.x=m;bounce(1,0)}if(b.x>w-m){b.x=w-m;bounce(-1,0)}if(b.y<m){b.y=m;bounce(0,1)}
    for(const q of[-1,1]){const X=q<0?12+c.cr*.86:w-12-c.cr*.86,Y=12+c.cr*.86,R=c.cr*.86-r;if((b.x-X)*q>0&&b.y<Y){const D=Math.hypot(b.x-X,b.y-Y);if(D>R&&R>0){const nx=(X-b.x)/D,ny=(Y-b.y)/D;b.x=X-nx*R;b.y=Y-ny*R;bounce(nx,ny)}}}
    c.bump.forEach((u,i)=>{const D=Math.hypot(b.x-u[0],b.y-u[1]);if(D<u[2]+r&&D>0){const nx=(b.x-u[0])/D,ny=(b.y-u[1])/D;b.x=u[0]+nx*(u[2]+r);b.y=u[1]+ny*(u[2]+r);bounce(nx,ny,.9);b.vx+=nx*3.4*s;b.vy+=ny*3.4*s;if(c.hit[i]<.6){c.score+=i===2?500:100;burst(c.P,b.x,b.y,7,3,.5,2.6,[u[3],'#fff'])}c.hit[i]=1}});
    const wall=(x0,y0,x1,y1,kick,half)=>{const dx=x1-x0,dy=y1-y0,q=clamp(((b.x-x0)*dx+(b.y-y0)*dy)/(dx*dx+dy*dy),0,1),X=x0+dx*q,Y=y0+dy*q,D=Math.hypot(b.x-X,b.y-Y);if(D<r+half&&D>0){let nx=(b.x-X)/D,ny=(b.y-Y)/D;if(ny>.5&&kick)return;b.x=X+nx*(r+half);b.y=Y+ny*(r+half);bounce(nx,ny,.35);if(kick>.05){b.vy=-(8+5*q)*Math.max(.75,h/430);b.vx+=(w/2-b.x)*.035;c.score+=25}}};
    for(const u of c.guides)wall(...u,0,3);at2((z+1)/n).forEach((u,i)=>wall(...u,c.fv[i],7*s));
    if(b.y>h+24){b.x=w*rnd(.3,.7);b.y=20+r;b.vx=rnd(-3,3);b.vy=1;c.trail.length=0;burst(c.P,b.x,b.y,16,4,.7,3,['#ffe13d','#22e4ff','#fff'])}
    if(!c.tall&&b.y>h-m){b.y=h-m;bounce(0,-1,.86)}}}
  c.trail.push([b.x,b.y]);if(c.trail.length>12)c.trail.shift();
  const dots=c.tall?13:0;for(let i=0;i<dots;i++){const a=Math.PI*(1.06+.88*i/(dots-1)),X=w/2+cos(a)*(w*.5-30),Y=Math.min(c.cr,h*.34)+26+sin(a)*Math.min(c.cr,h*.34),l=((i+c.lamp+(I.scroll*.03|0)+(t*3|0))%4+4)%4===0?1:.28;disc(g,X,Y,4.2*s,`rgba(255,225,61,${l*(.25+.75*on)})`)}
  c.bump.forEach((u,i)=>{const q=c.hit[i]=Math.max(0,c.hit[i]-.07*k),R=u[2]*(1+q*.1);g.globalAlpha=.3+.7*q;g.fillStyle=rad(g,u[0],u[1],R*2,u[3]+'cc',u[3]+'00');g.fillRect(u[0]-R*2,u[1]-R*2,R*4,R*4);g.globalAlpha=1;
    if(i===2&&c.tall)for(let j=0;j<8;j++)at(g,u[0],u[1],j/8*TAU+I.scroll*.01,1,z=>poly(z,q>.3?'#fff':'#ffe13d',R*1.2,-6*s,R*1.52,0,R*1.2,6*s));
    disc(g,u[0],u[1],R,'#fff');disc(g,u[0],u[1],R*.87,'#14084a');disc(g,u[0],u[1],R*.66,q>.25?'#fff':u[3]);
    if(c.tall&&i===2){say(g,'COUCH',u[0],u[1]-6.5*s,11.5*s,'#14084a');say(g,'PAD',u[0],u[1]+7*s,11.5*s,'#14084a')}else say(g,i===2&&!c.tall?'5':'1',u[0],u[1]+1,R*.7,'#14084a')});
  if(c.tall){const v=String(c.score%1e6).padStart(6,'0');rr(g,w/2-62*s,h*.625,124*s,31*s,7,'#1c0702');say(g,on>.5?v:'NO BALL',w/2,h*.625+17*s,on>.5?21*s:15*s,'#ffb04a');
    flip.forEach((u,i)=>{seg(g,...u,'#fff',18*s);seg(g,...u,'#ff5a1c',12.5*s);disc(g,u[0],u[1],4*s,'#fff')})}
  c.trail.forEach((p,i)=>{g.globalAlpha=i/40*on;disc(g,p[0],p[1],r*(.4+i/20),'#9fe9ff')});g.globalAlpha=1;
  oval(g,b.x+4,b.y+7,r,r*.8,'rgba(5,2,25,.4)');disc(g,b.x,b.y,r,rad(g,b.x-r*.35,b.y-r*.4,r*1.5,'#fff','#c9d2ea','#59628a'));
  fly(c.P,g,k,p=>{g.globalAlpha=clamp(p[4]*3,0,1);disc(g,p[0],p[1],p[5],p[6])});if(on<1)box(g,-8,0,w+16,h,`rgba(6,2,28,${.55*(1-on)})`);g.restore()}});

/* ---- black hole: everything you do gets pulled in ---- */
add('hole','Black hole',{face:'look-hole,sans-serif',linger:3600,busy:(I,c)=>c.P.length>0||c.T.length>0||c.jet>.03,
make(w,h,d,I){const tall=h>260,cx=w/2,cy=h*(tall?.46:.5),R=Math.min(w*.2,h*(tall?.17:.26)),spin=Array.from({length:Math.min(190,w*h/420|0)},()=>[rnd(0,TAU),rnd(1.32,2.75)**1,rnd(.5,1)]);
  const back=bake(w,h,d,g=>{box(g,0,0,w,h,'#0b0716');g.fillStyle=rad(g,cx,cy,Math.max(w,h)*.7,'#7a2b18','#3d1642',[.62,'#171037'],[1,'rgba(11,7,22,0)']);g.fillRect(0,0,w,h)});
  const halo=bake(R*5,R*5,d,g=>{const m=R*2.5;g.fillStyle=rad(g,m,m,m,[0,'rgba(255,122,38,0)'],[.36,'rgba(255,122,38,.75)'],[.5,'rgba(255,90,28,.32)'],[1,'rgba(255,90,28,0)']);g.fillRect(0,0,m*2,m*2)});
  const stars=Array.from({length:w*h/1500|0},()=>[rnd(0,w),rnd(0,h),rnd(.6,1.7),rnd(0,TAU)]);
  return{tall,cx,cy,R,spin,back,halo,stars,P:[],T:[],jet:0,rot:0,boost:0,ring:0}},
pose(I,c){c.T.push({x:c.cx-c.R*2,y:c.cy-c.R*1.7,vx:.6,vy:-.3,a:.4,k:0},{x:c.cx+c.R*1.9,y:c.cy+c.R*2,vx:-.5,vy:.2,a:-.5,k:2})},
click(I,c,right){if(right){c.jet=1;c.ring=1;return}const X=I.x-c.cx,Y=I.y-c.cy,q=Math.hypot(X,Y)||1,far=Math.max(q,c.R*1.8);if(c.T.length<9)c.T.push({x:c.cx+X/q*far,y:c.cy+Y/q*far,vx:-Y/q*2.1,vy:X/q*2.1,a:rnd(0,TAU),k:c.n=((c.n??-1)+1)%5});c.ring=.7},
key(I,c){const a=rnd(0,TAU),q=Math.min(I.w,I.h)*.5;if(c.P.length<150)c.P.push([c.cx+cos(a)*q,c.cy+sin(a)*q,-sin(a)*2.4,cos(a)*2.4,3,13,pick([...'COUCHPAD?!&'])])},flip(I,c,n){c.boost+=n*9;c.ring=1},
draw(g,I,c){const{w,h,k,t,on}=I,{cx,cy,R}=c;g.drawImage(c.back,0,0,w,h);
  /* stars bend around the hole, and lean toward your finger */for(const p of c.stars){let X=p[0]-cx,Y=p[1]-cy,q=Math.hypot(X,Y)||1;const f=q+R*R*1.5/q;X=cx+X/q*f;Y=cy+Y/q*f;if(I.touching){const a=X-I.x,b=Y-I.y,m=Math.hypot(a,b)+1;if(m<90){X+=a/m*(90-m)*.22;Y+=b/m*(90-m)*.22}}g.globalAlpha=.55+.45*sin(t*1.6+p[3]);disc(g,X,Y,p[2],'#ffe9d2')}g.globalAlpha=1;
  c.boost+=(I.sv*.05-c.boost*.06)*k;c.rot+=(.012+.03*on+clamp(c.boost,-9,9)*.02+Math.min(I.speed,20)*.0016)*k;c.jet*=Math.pow(.95,k);c.ring*=Math.pow(.93,k);
  if(I.touching&&I.speed>1.2&&c.P.length<130)for(let i=0;i<2;i++)c.P.push([I.x+rnd(-5,5),I.y+rnd(-5,5),I.vx*.12+rnd(-.5,.5),I.vy*.12+rnd(-.5,.5),2.6,rnd(1.4,3),pick(['#ffe3a6','#ff9a4a','#fff'])]);
  if(c.jet>.03){g.globalCompositeOperation='lighter';for(const q of[-1,1])at(g,cx,cy,-.17,1,z=>{const L=h*.62*Math.min(1,(1-c.jet)*5+.3),f=z.createLinearGradient(0,0,0,q*L);f.addColorStop(0,`rgba(225,240,255,${Math.min(1,c.jet*1.5)})`);f.addColorStop(1,'rgba(90,120,255,0)');poly(z,f,-R*.16,0,R*.16,0,R*.5,q*L,-R*.5,q*L)});g.globalCompositeOperation='source-over'}
  g.globalAlpha=.35+.65*on;const H=R*5*(1+c.ring*.12);g.drawImage(c.halo,cx-H/2,cy-H/2,H,H);g.globalAlpha=1;
  const tilt=-.17,disk=front=>at(g,cx,cy,tilt,1,z=>{z.beginPath();z.rect(-w,front?0:-h,w*2,h);z.save();z.clip();
    for(const[a,b,f]of[[2.85,.5,'rgba(194,48,15,.75)'],[2.4,.42,'#e8491a'],[2,.35,'#ff8a2e'],[1.62,.28,'#ffd48a'],[1.36,.225,'#fff6d8']])oval(z,0,0,R*a,R*b,f);oval(z,0,0,R*1.1,R*.17,front?'#050208':'#2a0d08');
    for(const p of c.spin){const a=p[0]+c.rot*7/(p[1]*p[1]),X=cos(a)*R*p[1],Y=sin(a)*R*p[1]*.172;z.globalAlpha=p[2]*.8;z.strokeStyle=p[1]<1.9?'#c2300f':'#ffd48a';z.lineWidth=1.8;z.beginPath();z.moveTo(X,Y);z.lineTo(cos(a+.13)*R*p[1],sin(a+.13)*R*p[1]*.172);z.stroke()}z.restore()});
  disk(false);
  /* the lit ring and the hole itself */g.strokeStyle='#ff8a2e';g.lineWidth=R*.3;g.beginPath();g.arc(cx,cy,R*1.12,0,TAU);g.stroke();g.strokeStyle='#ffe9b8';g.lineWidth=R*(.1+c.ring*.08);g.beginPath();g.arc(cx,cy,R*1.05,0,TAU);g.stroke();disc(g,cx,cy,R,'#040107');disk(true);
  const pull=(p,x,y,vx,vy,m)=>{const X=cx-p[x],Y=cy-p[y],q=Math.hypot(X,Y)+1,f=m*R*R/(q*q+R*R*.4);p[vx]+=X/q*f*k;p[vy]+=Y/q*f*k;p[vx]*=Math.pow(.985,k);p[vy]*=Math.pow(.985,k);return q};
  for(let i=c.P.length;i--;){const p=c.P[i],q=pull(p,0,1,2,3,.55);p[0]+=p[2]*k;p[1]+=p[3]*k;p[4]-=k/60;if(q<R*.95||p[4]<0){c.P.splice(i,1);if(q<R)c.ring=Math.min(1,c.ring+.12);continue}g.globalAlpha=clamp(p[4]*2,0,1);if(typeof p[6]==='string'&&p[6].length>1)disc(g,p[0],p[1],p[5]*clamp(q/R/2,.4,1),p[6]);else say(g,p[6],p[0],p[1],p[5]*clamp(q/R/2,.4,1.2),'#ffe3a6')}g.globalAlpha=1;
  /* couches, lamps, socks, remotes and mugs, stretched as they fall in */for(let i=c.T.length;i--;){const o=c.T[i],q=pull(o,'x','y','vx','vy',.42);o.x+=o.vx*k;o.y+=o.vy*k;o.a+=.03*k;if(q<R*.9){c.T.splice(i,1);c.ring=1;burst(c.P,cx,cy,9,6,1,2.4,['#ffd48a','#ff7a26']);for(const p of c.P.slice(-9)){p[0]+=p[2]/6*R*1.4;p[1]+=p[3]/6*R*1.4}continue}
    const near=clamp(1.9-q/R/1.4,0,1),sc=Math.max(.55,R/62);at(g,o.x,o.y,Math.atan2(cy-o.y,cx-o.x),1,z=>{z.scale(sc*(1+near*1.3),sc*(1-near*.62));z.rotate(o.a);
      if(o.k===0){rr(z,-20,-15,40,20,7,'#ff5fa8');rr(z,-25,-5,12,18,5,'#ff8cc3');rr(z,13,-5,12,18,5,'#ff8cc3');rr(z,-15,0,30,11,3,'#ffb3d8')}
      else if(o.k===1){rr(z,-2,-4,4,22,1,'#e9d9c0');rr(z,-9,16,18,4,2,'#e9d9c0');poly(z,'#ffe13d',-8,-18,8,-18,15,0,-15,0)}
      else if(o.k===2){rr(z,-7,-18,14,36,4,'#cfd6e6');disc(z,0,-11,3.4,'#e23b3b');for(let j=0;j<6;j++)disc(z,j%2?3:-3,-3+(j>>1)*6,1.8,'#3a4060')}
      else if(o.k===3){shape(z,'M-8-17H5V2Q18 4 18 12T8 18H0Q-8 16-8 8Z','#7ff0e0');box(z,-8,-17,13,6,'#fff')}
      else{rr(z,-11,-12,20,24,4,'#fff');z.strokeStyle='#fff';z.lineWidth=4;z.beginPath();z.arc(11,0,6,-1.4,1.4);z.stroke();oval(z,-1,-11,8,2.4,'#6b3216')}})}
  if(c.tall){g.globalAlpha=.9;say(g,on>.5?'ESCAPE VELOCITY: NO':'SIGNAL LOST',cx,h-20,Math.min(11,w/27),'#ffd9a0');g.globalAlpha=1}if(on<1)box(g,0,0,w,h,`rgba(4,2,10,${.45*(1-on)})`)}});

/* ---- the actual couch: rub the velvet, bounce the cushion, find what's in the cracks ---- */
add('couch','The actual couch',{face:'look-couch,sans-serif',linger:3400,busy:(I,c)=>c.P.length>0||c.S.length>0||c.dent>.02||c.out>.02,
make(w,h,d,I){const tall=h>270,top=tall?h*.31:0,arm=Math.min(w*.15,46),cx=arm+4,cw=w-arm*2-8,cy=tall?top+h*.03:8,ch=h-cy-(tall?h*.075:9);
  const back=bake(w,h,d,g=>{box(g,0,0,w,h,'#f2a93b');for(let y=-1;y<h/62+1;y++)for(let x=-1;x<w/62+1;x++){const X=x*62+(y%2?31:0),Y=y*62+20;disc(g,X,Y,25,'#e8842c');disc(g,X,Y,17,'#ffd27a');disc(g,X,Y,8,'#c9502a')}
    if(tall){const b=top*.5;rr(g,arm*.55,b,w-arm*1.1,h,30,'#0f6764');rr(g,arm*.55+6,b+7,w-arm*1.1-12,h,26,lin(g,0,b,0,top+40,'#26aaa1','#158079'));seg(g,w/2,b+8,w/2,top+30,'#0f6764',5);
      for(const q of[.29,.42,.58,.71]){const X=w*q,Y=b+(top-b)*.62;line(g,`M${X-w*.055} ${Y-16}L${X} ${Y}L${X+w*.055} ${Y-16}`,'#0f6764',2.5);disc(g,X,Y,5,'#0f6764');disc(g,X-1,Y-1.6,2,'#5fd8cd')}}
    else box(g,0,0,w,h,'#0f6764');
    box(g,0,h-(tall?h*.07:6),w,h,'#0b4b49');for(const q of[0,1]){const X=q?w-arm:0;rr(g,X-(q?0:12),tall?top*.86:-10,arm+12,h+30,20,lin(g,X,0,X+arm,0,q?'#1b8f88':'#2bb5ab',q?'#2bb5ab':'#1b8f88'));line(g,`M${q?X:X+arm} ${tall?top*.86+22:0}V${h}`,'#0d5a57',4)}});
  const cush=bake(cw,ch,d,g=>{rr(g,0,0,cw,ch,Math.min(24,ch*.2),lin(g,0,0,0,ch,'#1f9c94','#12736f'));g.save();g.clip();g.globalAlpha=.1;for(let i=0;i<cw*ch/60;i++)box(g,rnd(0,cw),rnd(0,ch),1.4,3.4,i%2?'#bffff5':'#043432');g.restore();
    g.setLineDash([9,7]);line(g,(()=>{const p=new Path2D();p.roundRect(8,8,cw-16,ch-16,Math.min(18,ch*.15));return p})(),'#8ff0e4',2.4);g.setLineDash([])});
  return{tall,top,arm,cx,cw,cy,ch,back,cush,S:[],P:[],dent:0,dv:0,dx:w/2,dy:h/2,out:0,find:0,tail:0,blink:0,nx:2,ex:0,ey:0,pop:0}},
pose(I,c){for(let i=0;i<26;i++)c.S.push([c.cx+c.cw*(.2+i*.023),c.cy+c.ch*(.34+.13*sin(i/4)),1.6,i?1:0]);for(let i=0;i<9;i++)c.P.push([I.w*.76+rnd(-26,22),c.cy+c.ch*.62+rnd(-46,10),0,0,1,rnd(6,9),0,0])},
click(I,c,right){c.dx=I.x;c.dy=clamp(I.y,c.cy,c.cy+c.ch);c.dv=.34;c.dent=Math.max(c.dent,.45);if(right){c.out=1;c.find=(c.find+1)%4}c.pop=1;for(let i=0;i<6;i++)c.P.push([c.tall?I.w*.77:I.w-c.arm-30,c.cy+c.ch*.7,rnd(-3.4,2),rnd(-7,-3.6),rnd(1,1.7),rnd(5,8),0,.3])},
key(I,c){c.pop=1;if(c.P.length<70)c.P.push([c.tall?I.w*.77:I.w-c.arm-30,c.cy+c.ch*.7,rnd(-2.6,1.6),rnd(-6,-3.4),rnd(.9,1.5),rnd(5,8),0,.28])},flip(I,c,n){c.dv=.3;c.dx=I.w/2+n*c.cw*.3;c.tail=n*2},
draw(g,I,c){const{w,h,k,t,on}=I;g.drawImage(c.back,0,0,w,h);c.dv+=(-c.dent*.13-c.dv*.16)*k;c.dent=clamp(c.dent+c.dv*k,-.3,1);if(I.hold)c.dent=Math.max(c.dent,.5);c.out*=Math.pow(.985,k);c.pop*=Math.pow(.88,k);c.tail*=Math.pow(.95,k);
  if(c.tall){/* the cat on the back of the couch */const z=clamp(c.top/160,.55,1.05),X=w*.5,Y=c.top*.5+4;c.nx-=k/60;if(c.nx<0){c.blink=1;c.nx=rnd(2,5)}c.blink=Math.max(0,c.blink-k/9);c.ex+=(clamp((I.x-X)/(w*.4),-1,1)-c.ex)*.2*k;c.ey+=(clamp((I.y-Y)/(h*.6),-1,1)-c.ey)*.2*k;
    at(g,X,Y,0,z,q=>{const T=sin(t*2.4)*8+c.tail*14+I.speed*1.2*sin(t*9);q.strokeStyle='#2d1a2c';q.lineWidth=13;q.lineCap='round';q.beginPath();q.moveTo(68,-8);q.bezierCurveTo(118,-6,122,-40+T*.4,98+T,-58);q.stroke();shape(q,'M-28 4Q-26-46 26-48T82 4Z','#2d1a2c');shape(q,'M-74 0Q-82-30-76-62L-58-48Q-42-54-26-48L-8-62Q-2-30-10 0Q-42 14-74 0Z','#3a2338');poly(q,'#d98aa0',-71,-52,-69,-40,-60,-46);poly(q,'#d98aa0',-13,-52,-15,-40,-24,-46);
      const open=on*(1-sin(c.blink*Math.PI));for(const e of[-57,-27])if(open<.25)line(q,`M${e-8} -24q8 7 16 0`,'#ffd27a',3);else{oval(q,e,-25,9,9.5*open,'#ffd84a');oval(q,e+c.ex*4,-25+c.ey*3,3,7.4*open,'#170b16')}poly(q,'#ff9db0',-45,-15,-39,-15,-42,-11);line(q,'M-42-11q-5 6-10 2M-42-11q5 6 10 2','#d9b8c8',1.8);if(on<.4)for(let i=0;i<3;i++){const a=(t*.4+i*.33)%1;q.globalAlpha=1-a;say(q,'z',-4+i*9+a*16,-58-a*30,15+a*9,'#43142a');q.globalAlpha=1}})}
  /* what was in the cracks */if(c.out>.02){const u=sin(clamp(c.out*1.6,0,1)*Math.PI*.5),X=c.cx+c.cw*.27,Y=c.cy+6-u*Math.min(20,c.cy*.5+8);at(g,X,Y,-.12,1,q=>{if(c.find===0){rr(q,-11,-24,22,60,6,'#23202c');disc(q,0,-14,4,'#e23b3b');for(let i=0;i<4;i++)disc(q,i%2?4:-4,-3+(i>>1)*8,2,'#cfd6e6')}else if(c.find===1){disc(q,0,-6,18,'#c98a1c');disc(q,0,-6,14.5,'#ffd84a');say(q,'25',0,-5,14,'#6b3a00')}else if(c.find===2)shape(q,'M-10-28H8V10H-10Z','#ff5a5a'),box(q,-10,-28,18,8,'#fff'),box(q,-10,-12,18,5,'#fff');else{rr(q,-17,-22,34,44,5,'#3b7ddd');say(q,'?',0,-4,24,'#fff')}})}
  const S=c.dent*.035,x=c.cx-c.cw*S*.5,y=c.cy+c.ch*S,W=c.cw*(1+S),H=c.ch*(1-S);g.drawImage(c.cush,x,y,W,H);g.save();rr(g,x,y,W,H,Math.min(24,c.ch*.2));g.clip();
  /* brushed velvet follows your finger */if(I.touching&&I.speed>.3){const e=c.S[c.S.length-1];c.S.push([I.x,I.y,1.6,e&&e[2]>1.45?1:0])}g.lineCap='round';for(const[W2,col]of[[46,'rgba(150,255,240,.15)'],[30,'rgba(170,255,244,.22)'],[13,'rgba(205,255,250,.28)']])for(let i=1;i<c.S.length;){g.strokeStyle=col;g.lineWidth=W2;g.lineJoin='round';g.lineCap='butt';g.globalAlpha=clamp(c.S[Math.min(i+2,c.S.length-1)][2]*.8,0,1);g.beginPath();g.moveTo(c.S[i-1][0],c.S[i-1][1]);const z=i+5;for(;i<c.S.length&&i<z;i++)if(c.S[i][3])g.lineTo(c.S[i][0],c.S[i][1]);else g.moveTo(c.S[i][0],c.S[i][1]);g.stroke()}g.globalAlpha=1;for(const p of c.S)p[2]-=k/60;while(c.S.length&&c.S[0][2]<0||c.S.length>90)c.S.shift();
  if(Math.abs(c.dent)>.02){const q=Math.min(c.cw*.42,110)*(.7+c.dent*.5);g.globalAlpha=clamp(c.dent,0,.85);g.fillStyle=rad(g,c.dx,c.dy,q,'rgba(3,46,45,.95)','rgba(3,46,45,.45)','rgba(3,46,45,0)');g.fillRect(c.dx-q,c.dy-q,q*2,q*2);g.globalAlpha=1;for(let i=0;i<5;i++){const a=i/5*TAU+.4;line(g,`M${c.dx+cos(a)*q*.42} ${c.dy+sin(a)*q*.34}L${c.dx+cos(a)*q*.86} ${c.dy+sin(a)*q*.7}`,`rgba(4,58,56,${clamp(c.dent,0,.7)})`,3)}}
  /* stitched ribs slide when you scroll */if(Math.abs(I.sv)>.3){g.globalAlpha=clamp(Math.abs(I.sv)/10,0,.5);for(let i=-1;i<c.ch/26+1;i++){const Y=c.cy+i*26+((I.scroll*.4)%26);line(g,`M${c.cx} ${Y}Q${w/2} ${Y+I.sv*.5} ${c.cx+c.cw} ${Y}`,'#8ff0e4',3)}g.globalAlpha=1}g.restore();
  /* popcorn */const bx=c.tall?w*.77:w-c.arm-30,by=c.cy+c.ch*(c.tall?.93:.98),bs=clamp(c.ch/300,.42,1)*(1+c.pop*.08);const kern=(X,Y,r)=>{disc(g,X-r*.5,Y,r*.66,'#ffe9b0');disc(g,X+r*.5,Y+r*.1,r*.62,'#ffd98a');disc(g,X,Y-r*.5,r*.68,'#fff6d8')};
  at(g,bx,by,.12,bs,q=>{for(const[X,Y,r]of[[-18,-66,10],[-5,-74,12],[10,-72,11],[21,-64,9],[2,-62,12]]){disc(q,X-4,Y,r*.75,'#ffe9b0');disc(q,X+4,Y+1,r*.7,'#ffd27a');disc(q,X,Y-5,r*.72,'#fff6d8')}const f=(a,b,col)=>poly(q,col,mix(-28,28,a),-60,mix(-28,28,b),-60,mix(-19,19,b),0,mix(-19,19,a),0);for(let i=0;i<7;i++)f(i/7,(i+1)/7,i%2?'#fff':'#e23b3b')});
  fly(c.P,g,k,p=>{const f=c.cy+c.ch-10;if(p[1]>f&&p[3]>0){p[1]=f;p[3]*=-.4;p[2]*=.6}g.globalAlpha=clamp(p[4]*2.4,0,1);kern(p[0],p[1],p[5])});
  if(on<1)box(g,0,0,w,h,`rgba(38,8,26,${.5*(1-on)})`)}});

/* ---- deep sea: the anglerfish swims after your finger, light first ---- */
add('sea','Deep sea',{face:'look-sea,sans-serif',linger:3600,busy:(I,c)=>c.P.length>0||c.bite>.02||c.ink>.02,
make(w,h,d,I,old){const tall=h>250,s=clamp(Math.min(w/360,h/(tall?430:190)),.42,1.1);
  const back=bake(w,h,d,g=>{box(g,0,0,w,h,lin(g,0,0,0,h,'#17b3b8','#0b739e','#073f73','#051c3f'));for(let i=0;i<5;i++){const X=w*(.02+i*.24);poly(g,lin(g,0,0,0,h*.75,'rgba(217,255,240,.3)','rgba(217,255,240,0)'),X,0,X+w*.1,0,X+w*(.24-i*.07),h*.75,X-w*(.04+i*.05),h*.75)}
    shape(g,`M0 ${h*.72}Q${w*.18} ${h*.56} ${w*.36} ${h*.68}T${w*.7} ${h*.6}T${w} ${h*.7}V${h}H0Z`,'#06335e');shape(g,`M0 ${h*.92}Q${w*.3} ${h*.84} ${w*.6} ${h*.92}T${w} ${h*.89}V${h}H0Z`,'#e0b06a');shape(g,`M0 ${h*.97}Q${w*.4} ${h*.9} ${w} ${h*.96}V${h}H0Z`,'#c98f45')});
  return{tall,s,back,x:old?w*.6:w*.62,y:h*.5,face:-1,turn:-1,bite:0,ink:0,ix:0,iy:0,jy:0,P:[],fish:Array.from({length:tall?9:5},(_,i)=>({x:rnd(0,w),y:h*rnd(.12,.72),v:rnd(.4,.9)*(i%2?1:-1),c:['#ffd84a','#ff8a5a','#c8fff4'][i%3],q:rnd(.7,1.15)})),kelp:[.04,.12,.9,.97].map((x,i)=>({x:x*w,l:h*(tall?[.34,.2,.22,.36][i]:.5),o:i*2})),jp:0}},
pose(I,c){c.x=I.w*.62;c.y=I.h*.5;c.turn=c.face=-1;for(let i=0;i<12;i++)c.P.push([I.w*rnd(.2,.9),I.h*rnd(.1,.8),0,-1,2,rnd(3,8),0,0])},
click(I,c,right){if(right){c.ink=1;c.ix=c.x;c.iy=c.y;c.jp=1;return}c.bite=1;burst(c.P,c.x+c.face*70*c.s,c.y,9,2.4,1.5,5,[0],-.05);for(const f of c.fish){const X=f.x-I.x,Y=f.y-I.y,q=Math.hypot(X,Y)+1;if(q<150){f.v=Math.sign(X||1)*6;f.y+=Y/q*14}}},
key(I,c){if(c.P.length<90)c.P.push([rnd(I.w*.1,I.w*.9),I.h*.93,rnd(-.3,.3),rnd(-1.9,-1),rnd(2,3.4),rnd(3,8),0,-.012])},flip(I,c,n){for(const f of c.fish){f.x=n>0?-rnd(10,140):I.w+rnd(10,140);f.v=n*rnd(5,8)}},
draw(g,I,c){const{w,h,k,t,on}=I,{s}=c;g.drawImage(c.back,0,0,w,h);const sway=I.sv*1.6;
  for(const f of c.fish){f.v+=((Math.sign(f.v)||1)*.7*f.q-f.v)*.03*k;f.x+=f.v*k;if(f.x>w+24)f.x=-22;if(f.x<-24)f.x=w+22;f.y=clamp(f.y+sin(t*1.5+f.q*9)*.2*k,h*.08,h*.8);at(g,f.x,f.y,0,s*f.q,z=>{z.scale(f.v>0?1:-1,1);poly(z,f.c,-8,0,-19,-8,-19,8);oval(z,0,0,12,7,f.c);disc(z,6,-2,2,'#051c3f')})}
  if(c.tall){c.jp*=Math.pow(.95,k);c.jy+=(-c.jp*3+(h*.2-(h*.2+c.jy))*.01)*k;const X=w*.17+sin(t*.6)*8,Y=h*.2+c.jy+sin(t*1.3)*7,p=1+sin(t*2.6)*.06+c.jp*.18;at(g,X,Y,sin(t*.7)*.08,s*1.05,z=>{for(let i=0;i<4;i++)line(z,`M${-20+i*13} 12q${8+sin(t*3+i)*8} 24 0 46t0 36`,'#ff9ccf',4.5);z.scale(p,2-p);shape(z,'M-34 14Q-36-34 0-34T34 14Q24 6 17 14T0 14T-17 14T-34 14Z','#ff7cc0');oval(z,-13,-12,7,11,'rgba(255,255,255,.55)',.2)})}
  c.kelp.forEach((q,i)=>{const b=h*.95,l=q.l,m=sin(t*1.1+q.o)*13+sway;line(g,`M${q.x} ${b}C${q.x+16} ${b-l*.35} ${q.x-16+m*.6} ${b-l*.66} ${q.x+m} ${b-l}`,i%2?'#39c27a':'#1f8f5c',11*Math.max(.6,s))});
  /* the fish keeps its lure on your finger */const lx=98*s,ly=-38*s,gx=I.x-c.turn*lx,gy=I.y-ly;const ox=c.x,far=I.x-c.x;if(I.touching&&Math.abs(far)>34*s)c.face=Math.sign(far);c.turn+=(c.face-c.turn)*.2*k;c.x+=(clamp(gx,84*s,w-84*s)-c.x)*.075*k;c.y+=(clamp(gy,52*s,h-46*s)-c.y)*.075*k;const v=(c.x-ox)/k;c.bite=Math.max(0,c.bite-.055*k);const jaw=c.bite>0?sin(c.bite*Math.PI*3)*.5+.5:.32+.1*sin(t*2);
  const T=Math.abs(c.turn)<.15?.15*Math.sign(c.turn||1):c.turn,X=c.x+T*lx,Y=c.y+ly+sin(t*2)*4*s,gl=(.55+.45*on)*(1+.08*sin(t*7));
  if(c.ink>.02){c.ink*=Math.pow(.98,k);g.globalAlpha=clamp(c.ink*1.2,0,.85);for(let i=0;i<9;i++){const a=i*2.4,q=(1-c.ink)*90*s;disc(g,c.ix+cos(a)*q,c.iy+sin(a)*q*.8,(26+(i%3)*11+(1-c.ink)*30)*s,'#1a0a33')}g.globalAlpha=1}
  g.globalCompositeOperation='lighter';g.fillStyle=rad(g,X,Y,Math.max(110*s,56),`rgba(200,255,90,${.62*gl})`,`rgba(140,230,80,${.22*gl})`,'rgba(90,200,80,0)');const G=Math.max(110*s,56);g.fillRect(X-G,Y-G,G*2,G*2);g.globalCompositeOperation='source-over';
  at(g,c.x,c.y+sin(t*1.7)*4*s,clamp(v*.02,-.25,.25)*Math.sign(T),s,z=>{z.scale(T,1);const wag=sin(t*(5+Math.min(Math.abs(v),6)))*(.18+Math.min(Math.abs(v)*.03,.2));
    at(z,-62,-2,wag,1,q=>shape(q,'M6-9L-38-40Q-28 0-38 40L6 11Z','#8a3f8c'));shape(z,'M-26-50Q-8-84 12-86Q8-66 22-52Z','#8a3f8c');line(z,`M18-52Q34-92 70-78Q92-68 ${(X-c.x)/s/T} ${(Y-c.y)/s}`,'#5a2a5e',6);
    shape(z,'M-70 0Q-60-56 4-58Q66-56 76-12L30 2L72 26Q50 56-6 54Q-60 50-70 0Z',(()=>{const f=z.createLinearGradient(0,-58,0,56);f.addColorStop(0,'#a8509f');f.addColorStop(1,'#4c1f63');return f})());
    /* mouth */z.save();z.beginPath();z.moveTo(28,2);z.lineTo(80,-14-jaw*12);z.lineTo(78,28+jaw*18);z.closePath();z.fillStyle='#1a0626';z.fill();for(let i=0;i<4;i++){const a=i/4+.14;poly(z,'#fff',mix(28,78,a)-2,mix(2,-13-jaw*12,a),mix(28,78,a)+11,mix(2,-13-jaw*12,a+.22),mix(28,78,a)+5,mix(2,-13-jaw*12,a)+8+i*4);poly(z,'#fff',mix(28,76,a)-2,mix(2,27+jaw*18,a),mix(28,76,a)+11,mix(2,27+jaw*18,a+.22),mix(28,76,a)+5,mix(2,27+jaw*18,a)-7-i*3)}z.restore();
    disc(z,18,-26,16,'#f4fff0');disc(z,23,-26,on>.4?7.5:5,'#170b26');disc(z,25.5,-29,2.4,'#fff');if(on<.5)box(z,1,-43,34,17*(1-on),'#8a3f8c');at(z,-14,20,sin(t*4)*.25,1,q=>shape(q,'M6-8Q-22-14-30 12Q-10 26 8 14Z','#d06fae'));for(const[a,b]of[[-34,-26],[-46,-12],[-24,-38]])disc(z,a,b,3.6,'#e6a0d6')});
  disc(g,X,Y,Math.max(9*s,5),'#fbffd0');
  if((I.touching&&I.speed>2||Math.random()<.02)&&c.P.length<70&&Math.random()<.35)c.P.push([c.x+T*62*s,c.y+6*s,rnd(-.4,.4),rnd(-1.6,-.8),rnd(1.4,2.6),rnd(2.5,6)*Math.max(.7,s),0,-.01]);
  fly(c.P,g,k,p=>{g.globalAlpha=clamp(p[4],0,.9);const X=p[0]+sin(t*3+p[5])*3;g.strokeStyle='#d9fff0';g.lineWidth=1.8;g.beginPath();g.arc(X,p[1],p[5],0,TAU);g.stroke();disc(g,X-p[5]*.3,p[1]-p[5]*.3,p[5]*.25,'#fff')});
  if(on<1){const f=g.createRadialGradient(X,Y,10,X,Y,Math.max(w,h)*.7);f.addColorStop(0,'rgba(2,10,30,0)');f.addColorStop(1,`rgba(2,8,26,${.86*(1-on)})`);g.fillStyle=f;g.fillRect(0,0,w,h)}}});

/* ---- northern lights (new): your finger stirs the sky, and a fox keeps you company ---- */
add('aurora','Northern lights',{face:'look-aurora,sans-serif',linger:4200,busy:(I,c)=>c.P.length>0||c.M.length>0,
make(w,h,d,I,old){const tall=h>250,hz=h*(tall?.7:.74),u=clamp(Math.min(w/320,h/(tall?430:210)),.5,1.1);
  const pine=(g,x,y,q,c1,c2)=>{box(g,x-2*q,y-5*q,4*q,8*q,'#0a1420');for(let i=0;i<3;i++){const W=(17-i*4)*q,Y=y-(4+i*13)*q;poly(g,c1,x-W,Y,x+W,Y,x,Y-22*q);poly(g,c2,x-W*.62,Y-6*q,x-1*q,Y-9*q,x,Y-22*q)}};
  const sky=bake(w,h,d,g=>{box(g,0,0,w,h,lin(g,0,0,0,hz,'#050b26','#0c1f49','#1d4468'));for(let i=0;i<w*hz/900;i++)disc(g,rnd(0,w),rnd(0,hz),rnd(.5,1.5),`rgba(255,255,255,${rnd(.4,1)})`)});
  const land=bake(w,h,d,g=>{shape(g,`M0 ${hz-h*.05}L${w*.16} ${hz-h*.17}L${w*.3} ${hz-h*.07}L${w*.5} ${hz-h*.22}L${w*.7} ${hz-h*.08}L${w*.86} ${hz-h*.15}L${w} ${hz-h*.06}V${h}H0Z`,'#1a3557');for(const[X,Y]of[[.16,.17],[.5,.22],[.86,.15]])poly(g,'#dff1ff',w*X,hz-h*Y,w*(X+.07),hz-h*(Y-.063),w*(X+.02),hz-h*(Y-.05),w*(X-.02),hz-h*(Y-.075),w*(X-.075),hz-h*(Y-.055));
    for(let i=0;i<13;i++)pine(g,w*(i+.4)/13,hz+4*u,(.62+(i*7%5)*.08)*u,'#0f2f38','#1d4a50');shape(g,`M0 ${hz}Q${w*.28} ${hz-12*u} ${w*.55} ${hz+3}T${w} ${hz-4}V${h}H0Z`,lin(g,0,hz,0,h,'#eaf6ff','#a9cbe6'));shape(g,`M0 ${hz+(h-hz)*.5}Q${w*.35} ${hz+(h-hz)*.28} ${w*.7} ${hz+(h-hz)*.55}T${w} ${hz+(h-hz)*.45}V${h}H0Z`,'#f7fcff');
    pine(g,w*.07,h-6,1.5*u,'#123a40','#2a6464');pine(g,w*.95,h-2,1.8*u,'#123a40','#2a6464');pine(g,w*.83,h-(h-hz)*.36,1.1*u,'#123a40','#2a6464')});
  return{tall,hz,u,sky,land,x:old?old.x:w*.5,dir:1,M:[],P:[],lit:0,hue:old?old.hue:0,gust:0,wave:0,jump:0,puff:0,trk:[]}},
pose(I,c){c.wave=1;c.lit=1;c.x=I.w*.54;c.M.push({x:I.w*.2,y:I.h*.1,vx:3,vy:1.6,l:.8})},
click(I,c,right){if(right){c.gust=1;for(let i=0;i<46&&c.P.length<150;i++)c.P.push([rnd(-40,I.w),rnd(-20,I.h*.8),rnd(3,7),rnd(1,3),rnd(1,2),rnd(1.4,3.4),0,0]);return}c.M.push({x:I.x-60,y:Math.min(I.y,c.hz*.6)-34,vx:rnd(8,11),vy:rnd(4,6),l:1});c.jump=1},
key(I,c){c.lit=1;c.puff=1;if(c.P.length<140)c.P.push([I.w*.24*1+rnd(-2,2),c.hz-34*c.u,rnd(.1,.6),rnd(-1.2,-.7),rnd(1.4,2.2),rnd(4,7)*c.u,1,0])},flip(I,c,n){c.hue+=n*50;c.wave=1.4},
draw(g,I,c){const{w,h,k,t,on}=I,{hz,u}=c;g.drawImage(c.sky,0,0,w,h);c.wave+=(Math.min(I.speed*.06,1.2)-c.wave)*.05*k;c.lit*=Math.pow(.985,k);c.hue+=I.sv*.35*k;c.gust*=Math.pow(.97,k);
  /* curtains of light, pushed aside by your finger */g.globalCompositeOperation='lighter';const A=(.16+.84*on)*(.8+Math.min(Math.abs(I.sv)*.03,.35));[[.34,135,1],[.2,172,.85],[.47,292,.6]].forEach(([y,H,a],i)=>{const n=Math.ceil(w/9);for(let j=0;j<=n;j++){const X=j*9,q=(X-I.x)/70,pull=I.touching||c.wave>.05?Math.exp(-q*q)*(I.y/h-.3)*hz*.5*Math.min(1,.4+c.wave):0,Y=hz*y+sin(X*.017+t*.5+i*2)*hz*.09+sin(X*.041-t*.8+i)*hz*.035*(1+c.wave)+pull,L=hz*(.36+.13*sin(X*.05+t*1.3+i*3)+c.wave*.08),b=a*A*(.5+.5*sin(X*.09+t*1.1+i*1.7)*.6);
      const f=g.createLinearGradient(0,Y-L,0,Y+14),C=(H+c.hue)%360;f.addColorStop(0,`hsla(${C+45},90%,60%,0)`);f.addColorStop(.72,`hsla(${C+12},90%,58%,${b*.42})`);f.addColorStop(.93,`hsla(${C},95%,72%,${b*.8})`);f.addColorStop(1,`hsla(${C},95%,72%,0)`);g.fillStyle=f;g.fillRect(X-5,Y-L,10.5,L+14)}});g.globalCompositeOperation='source-over';
  for(let i=c.M.length;i--;){const m=c.M[i];m.x+=m.vx*k;m.y+=m.vy*k;m.l-=.02*k;if(m.l<=0){c.M.splice(i,1);continue}const f=g.createLinearGradient(m.x-m.vx*9,m.y-m.vy*9,m.x,m.y);f.addColorStop(0,'rgba(255,255,255,0)');f.addColorStop(1,`rgba(255,255,255,${clamp(m.l*2,0,1)})`);g.strokeStyle=f;g.lineWidth=3;g.lineCap='round';g.beginPath();g.moveTo(m.x-m.vx*9,m.y-m.vy*9);g.lineTo(m.x,m.y);g.stroke();disc(g,m.x,m.y,2.8,'#fff')}
  g.drawImage(c.land,0,0,w,h);
  /* cabin: typing keeps the windows bright */at(g,w*.24,hz+6*u,0,u,z=>{if(on>.3){z.globalAlpha=.35+.5*c.lit;z.fillStyle=rad(z,0,-6,60,'rgba(255,200,90,.8)','rgba(255,200,90,0)');z.fillRect(-60,-66,120,120);z.globalAlpha=1}box(z,-24,-22,48,26,'#6b3a22');for(let i=0;i<3;i++)box(z,-24,-15+i*8,48,1.8,'#4a2614');box(z,9,-48,8,18,'#4a2614');poly(z,'#f4fbff',-31,-20,0,-44,31,-20,26,-15,0,-35,-26,-15);const W=on>.3?mixc(c.lit):'#1b2536';box(z,-17,-15,11,11,W);box(z,7,-15,11,11,W);box(z,-3.5,-13,8,17,'#3a1c0e')});
  /* the fox trots along under your finger */const gx=clamp(I.x,w*.1,w*.9),dx=gx-c.x,run=clamp(dx*.05,-3.6*u,3.6*u);if(on>.4)c.x+=run*k;if(Math.abs(dx)>7)c.dir=Math.sign(dx);c.jump=Math.max(0,c.jump-.035*k);const mv=on>.4?Math.min(Math.abs(run)/u,3):0,fy=mix(hz,h,c.tall?.5:.62)+sin(c.x*.02)*4,J=sin(c.jump*Math.PI)*30*u;
  if(mv>.7&&(!c.trk.length||Math.abs(c.trk[c.trk.length-1][0]-c.x)>13*u)){c.trk.push([c.x,fy+9*u,1]);if(c.trk.length>26)c.trk.shift()}for(const p of c.trk){p[2]-=.0016*k;g.globalAlpha=clamp(p[2],0,.8);oval(g,p[0],p[1],3.4*u,1.9*u,'#7fa6c6')}g.globalAlpha=1;oval(g,c.x,fy+10*u,24*u,4*u,'rgba(40,80,120,.28)');
  at(g,c.x,fy-J,0,u*1.05,z=>{z.scale(c.dir,1);const r=t*13;if(on<=.4){/* curled up asleep */oval(z,0,0,21,12,'#e8742c');z.strokeStyle='#f08a3e';z.lineWidth=11;z.lineCap='round';z.beginPath();z.arc(0,3,15,.2,2.7);z.stroke();disc(z,-15,6,5,'#fff');poly(z,'#e8742c',9,-9,13,-19,18,-8);for(let i=0;i<3;i++){const a=(t*.35+i*.33)%1;z.globalAlpha=1-a;z.save();z.scale(c.dir,1);say(z,'z',14+i*7+a*10,-22-a*24,12+a*8,'#dff1ff');z.restore();z.globalAlpha=1}return}
    for(const[X,p]of[[-13,0],[-8,2],[9,3.1],[14,5]])seg(z,X,2,X+sin(r+p)*2.6*mv,13-Math.max(0,cos(r+p))*mv*1.3,'#4a2010',4.6);const T=sin(t*3)*5-mv*3;shape(z,`M-15-3Q-34 ${-16+T}-46 ${-7+T}Q-38 ${7+T}-15 4Z`,'#e8742c');shape(z,`M-46 ${-7+T}Q-41 ${-13+T}-36 ${-11+T}Q-35 ${-3+T}-38 ${1+T}Q-43 ${0+T}-46 ${-7+T}Z`,'#fff');oval(z,0,-2,18,9.5,'#e8742c');oval(z,8,2,9,5,'#fff');
    const b=sin(r)*mv*.4;at(z,18,-12+b,I.touching?clamp((I.y-fy)/h,-1,1)*.4:0,1,q=>{poly(q,'#e8742c',-8,-5,-7,-19,1,-9);poly(q,'#e8742c',2,-9,9,-18,9,-4);poly(q,'#4a2010',-6,-10,-6,-16,-2,-10);oval(q,1,-2,10.5,9,'#e8742c');shape(q,'M2 5Q14 5 19 0Q12-3 6 0T-6 5Q-1 8 2 5Z','#fff');disc(q,19,0,2.4,'#1a0c08');disc(q,5,-4,2,'#1a0c08')})});
  if(Math.random()<.22&&c.P.length<60)c.P.push([rnd(-10,w),-6,rnd(-.3,.5)+c.gust*4,rnd(.6,1.4),rnd(3,6),rnd(1.2,2.8),0,0]);if(c.puff>.1){c.puff*=.9}
  fly(c.P,g,k,p=>{if(p[6]===1){g.globalAlpha=clamp(p[4]*.35,0,.6);disc(g,p[0]+8*u,p[1]-6*u,p[5]*(2.2-p[4]*.6),'#c9d8e8')}else{g.globalAlpha=clamp(p[4]*1.5,0,.95);disc(g,p[0]+sin(t*1.4+p[5]*7)*5,p[1],p[5],'#fff');if(p[1]>h)p[4]=0}});
  if(on<1)box(g,0,0,w,h,`rgba(4,9,26,${.5*(1-on)})`)}});
function mixc(q){return q>.45?'#fff2b0':q>.15?'#ffd86a':'#ffb93d'}

/* ---- running the scene ---- */
const pen=sky.getContext('2d');let I=fresh(),def=null,c=null,run=0,then=0,active=0,held={};
function paint(){pen.setTransform(I.d,0,0,I.d,0,0);pen.globalAlpha=1;pen.globalCompositeOperation='source-over';FACE=def.face;def.draw(pen,I,c)}
function frame(t){if(crowded(t)){run=requestAnimationFrame(frame);return}const k=clamp((t-then)/16.7,.2,3);then=t;step(I,k);paint();
  run=def&&!document.hidden&&(t-active<(def.linger||2600)||I.on!==I.want||I.touching||I.hold||def.busy&&def.busy(I,c))?requestAnimationFrame(frame):0}
function go(){if(!def||!c||document.hidden)return;active=performance.now();if(!run&&!calm.matches){then=active-16;run=requestAnimationFrame(frame)}}
function halt(){cancelAnimationFrame(run);run=0}
window.scene={paint:()=>{step(I,1);paint()},
  size(w,h){if(!looks[look]){if(def){halt();def=c=null}return false}
    const d=Math.min(devicePixelRatio||1,2),D=looks[look];if(def===D&&I.w===w&&I.h===h&&I.d===d)return true;
    const same=def===D;def=D;sky.width=w*d;sky.height=h*d;
    if(!same)I=Object.assign(fresh(),{want:+ready});
    if(!same||!I.w){I.x=I.tx=w*.5;I.y=I.ty=h*.5}else{I.x*=w/I.w;I.tx*=w/I.w;I.y*=h/I.h;I.ty*=h/I.h}
    Object.assign(I,{w,h,d});if(calm.matches)I.on=I.want;FACE=D.face;c=D.make(w,h,d,I,c&&same?c:null);paint();go();return true},
  touch(f){if(!def)return;const r=pad.getBoundingClientRect(),p=[...f.values()][0];if(!p)return;
    const x=clamp(p[0]-r.left,0,I.w),y=clamp(p[1]-r.top,0,I.h);
    if(I.touching){I.px+=x-I.tx;I.py+=y-I.ty}I.touching=true;I.tx=x;I.ty=y;go()},
  lift(){I.touching=false},
  power(on){I.want=+on;if(calm.matches){I.on=I.want;if(c)paint()}go()},
  act(o){if(!def||!c||calm.matches)return;const T=o.t;
    if(T==='click'||T==='down'){I.click=1;I.hold=T==='down';if(!I.touching){I.x=I.tx;I.y=I.ty}def.click&&def.click(I,c,o.b==='right')}
    else if(T==='up')I.hold=false;
    else if(T==='scroll'){I.ps+=o.dy||o.dx;I.scroll+=o.dy||o.dx}
    else if(T==='text'||T==='fix'||T==='key'){I.keys++;I.kp=1;def.key&&def.key(I,c)}
    else if(T==='back'||T==='forward'||T==='act')def.flip&&def.flip(I,c,T==='back'||o.a==='spaceleft'?-1:1);
    else return;go()}};
document.addEventListener('visibilitychange',()=>{if(document.hidden)halt();else go()});

/* ---- the picker ---- */
const small={
  neon(g,w,h){box(g,0,0,w,h,'#21122b');g.fillStyle=rad(g,w/2,h*.5,w*.7,'rgba(255,61,154,.6)','rgba(255,61,154,0)');g.fillRect(0,0,w,h);const k=w/330;g.translate(w/2-195*k,h*.5-262*k);g.scale(k,k);for(const[a,q]of[['#ff3d9a',11],['#ffe3f1',4]])line(g,SOFA,a,q);for(const a of ARCS){line(g,a,'#ffc928',10);line(g,a,'#fff6d4',3)}},
  cockpit(g,w,h){box(g,0,0,w,h,lin(g,0,0,w*.4,h,'#0b1a4a','#24408f','#3d6fc0'));for(let i=0;i<40;i++)disc(g,(i*67)%w,(i*41)%h,i%5?1:1.7,'#fff');g.drawImage(ringed.c,w*.5-w*.42,h*.46-w*.42,w*.84,w*.84);g.strokeStyle='#7dffb0';g.lineWidth=2;g.beginPath();g.arc(w*.5,h*.5,12,0,TAU);g.stroke()},
  classic(g,w,h){box(g,0,0,w,h,'#1d2422');rr(g,w*.12,h*.12,w*.76,h*.5,10,'#27302d');for(let r=0;r<2;r++)for(let i=0;i<5;i++)rr(g,w*(.12+i*.155),h*(.68+r*.12),w*.13,h*.08,4,'#46534e')}};
function mini(id,cv){const w=150,h=170,d=2;cv.width=w*d;cv.height=h*d;const g=cv.getContext('2d');g.scale(d,d);
  if(small[id]){small[id](g,w,h);return}
  const D=looks[id],k=.47,J=Object.assign(fresh(),{w:w/k,h:h/k,d:d*k,on:1,want:1});J.x=J.tx=J.w*.42;J.y=J.ty=J.h*.5;FACE=D.face;const m=D.make(J.w,J.h,J.d,J,null);
  for(let i=0;i<46;i++){J.px=3.2;J.py=-1.4*cos(i/7);J.tx=J.w*(.42+i*.0036);J.ty=J.h*(.5-.03*sin(i/7));step(J,1);if(i===38&&D.pose)D.pose(J,m);g.setTransform(J.d,0,0,J.d,0,0);g.globalAlpha=1;D.draw(g,J,m)}}
const shelf=$('gallery'),names=[['neon','Neon sign'],['cockpit','Cockpit'],...order.map(id=>[id,looks[id].name]),['classic','Classic']];
shelf.innerHTML=names.map(([id,n])=>`<button data-look="${id}"><canvas aria-hidden="true"></canvas><span>${n}</span></button>`).join('');
let hung=false;
window.openGallery=()=>{if(hung)return;hung=true;let i=0;const cards=[...shelf.children],
  next=()=>{const b=cards[i++];if(!b)return;const id=b.dataset.look,D=looks[id];
    const draw=()=>{const keep=FACE;try{mini(id,b.firstChild)}finally{FACE=keep;requestAnimationFrame(next)}};
    D&&document.fonts?document.fonts.load('20px '+D.face).then(draw,draw):draw()};next()};
shelf.addEventListener('click',e=>{const b=e.target.closest('[data-look]');if(b)choose(b.dataset.look)});
document.querySelectorAll('[data-look]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.look===look));
const ready0=()=>{const D=looks[look];if(D&&document.fonts)document.fonts.load('20px '+D.face).then(()=>{if(look&&looks[look]===D){I.w=0;glass()}});glass()};
window.dressed=ready0;ready0();
window.lookIds=order;
})();
"""

LOOK_FONTS = {  # subset to basic Latin; SIL Open Font License 1.1, openfontlicense.org
    # Bungee, (c) 2023 The Bungee Project Authors
    "pinball": (
        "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"
        "LcuaLXIvBFx9qC9ND8vGnOwGAA=="
    ),
    # Michroma, (c) 2011 The Michroma Project Authors
    "hole": (
        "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"
    ),
    # Titan One, (c) 2011 Rodrigo Fuenzalida
    "couch": (
        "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"
        "H4v6EDMAAA=="
    ),
    # Grandstander, (c) 2020 The Grandstander Project Authors
    "sea": (
        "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"
    ),
    # Sniglet, (c) 2008 Haley Fiege, 2012 Brenda Gallo, 2013 Pablo Impallari
    "aurora": (
        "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"
    ),
    # Pixelify Sans, (c) 2021 The Pixelify Sans Project Authors
    "arcade": (
        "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"
        "k0HzzvhuMxr1a5C1So6vv1XMpDF94AAo5GQBAA=="
    ),
    # Audiowide, (c) 2012 Brian J. Bonislawsky DBA Astigmatic
    "synthwave": (
        "d09GMgABAAAAAB1MAA0AAAAARVwAABz2AAEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAG7pOHBoGYACBFhEQCsQctgQBNgIkA4MAC4FC"
        "AAQgBYIQByAbmzxFRbBxAEDoHxBFsHEgAuG3iCLYOBBB7NOS/w/HG8NT9bA0zEGOQi5fq8aoLfmM7lCPMqIcORsVWHn0cNE68Aut"
        "ZZGVRchq1af32Zh/ZX02wmy07/xr42sfFbRXJHwGjvNRc3n4/yPafetvo+GWDWixqNPxAtxWwYSiSANMOOBmhue32VOfuFTXp58p"
        "aaPA5yMsAKG/RIuFpAoTE2bGQi903SwvKrxyXHm7Ei/0Ypte9P/N+d+dZCY0aYMFTjFtCsjv5SEZ892iUXvWiT1rVxk05gfA/tRe"
        "jFxBAvucefylF/u04IywpvUyLHkZmkutqbEjNz1JkmXVCBT7AlGeChzECx4nnxuF234gKwa7qZVDFS5gA7OD43u1329fgrmriHhS"
        "y7QvKaFfSzAVTJ9jAv9fe2t2z252dCHUr1UjR2jIGuEwpmnirUcTcs8nOt5+clbBut5VxKyQ1Egc0mdhPP9nM213ZMlMFXBnLhrE"
        "0lXz9889LcxK7Hurk3lNsEYYrc43pzNhidxSJIXWiFWAoAqXcbp07aW60mW6NkVdRr1H+iV1G9zxJ+qJivrmBprj19C2/xKKSBAJ"
        "IRySH/Mh3qQLdXIZnIeQsMDjvQXghjR5Yn68DdaDJSCALwy+f2ymtwLiEaBYQFlx7eJWGyw88OqvfeF7d/0Tk1CHNRwxEq/E2bjW"
        "PuWtWMx4KrM5x3IiT+a7Ga1ldbsE9dbbSctaDzQfebP+6mALWt89fbEf638mNbbZPjvn/Nxc1X9bINzYx/vGslfJfu3advuO7fno"
        "X/Wz/eOED+9oj+24Tt/ZfQ6ex84rOHD7WKb/13kYArR+e3DEcHwRgRoZtbqompvboetuOnbfY+cY95hHDEMO01GaMNb3pkbqom2Q"
        "c3kKeAspWVQRzT5dxiAxHQty2La1FWZkF46xuLqaTC5jDsCyBudsj0j6Pygyz1aa/TTDNRNlU82cW9rH49ogdQuqKDVW9aYbrmsM"
        "LrfaEplZpFKjNCEOMVR8Uhs5nydMjtDxSetSIOX2Uo/0yDGUmBiIAwCQjWVFI4yvLvUdLeepoiEMAR/IxuIHF0UiBS6X0lE3cQ3X"
        "mnyumnvYoziwj5u68LAihawxXWVOj6KWBIqrj69YAUtBWbquZObFL7vPvNGUcLVeo2iNKkzGMLRENiduhLdU3Jo8Ke7DLayUU9AF"
        "qBJEPsfAA2rCXtU7Cpn10CikfERoeAuD/2ERXzgvgmaQUZpCX5CHgfAnsF1pxGlGuUmpyXDl7WfU0JMepSldtyTLaQfrIaiNahPu"
        "/fUoMTRHUJLMNgoIDkadUA8peIHs5i2kstlhBs+yyWBYkzCwUqAWfvIcH0QiExyogEB4lKQFqdKyf9bJM7yJoWTLzSxZeutdB4xZ"
        "gxTp1UKFcATkyb/QUjIjDaXnRzT4U8/2NPJq4kkzh5bWuem9U2TiZ3Uy0JiuMSYXCFvMIyrg4CBF0b2GRFPSpyYQ3yCeTdeIaCZy"
        "ExWmws5TM27kZhpLFW7rDd6A3KMEHslEu6Gx2PlMwCe6Cx7qIpKjoLSYXXeiSs40pvi9KY+SAOvoJX9wqEHakbTb1FGZ2TMzmrRf"
        "VuwmS7paknLGdXeJhey0qc0wAnzM0LfvbzbISsa0XZZpkAnKMhdEJBTbCx7M7QfeBCdlA+WKbcrtpSgwNkejYDNMD8eMaYkMt19T"
        "VLwzXYTcnljt1FsicOmAQNDtlIOtibUJ00wRXGTs1lCoIZy3LzY2zQUfwTOIuZi0bQ0qHcMP+ZGxfhINzFQkMFZzDcXc/rNPNHlc"
        "SkytfNcpStsbY4BEkJ1duffDowx5rpGt3YAlJO3U12SQSRj0+9Zv/ohXyEeT/sznM7PDnMzJvK18/VxvdPxzOfX3PdMqcXcBCeNH"
        "xQiehNLSMzILZlevUbtZyy667LqbbrvrvsfeE1gyjlRJqIKrqrRwW9ARJ7IwBZzDUqIoq1T4qgo1lS31CgVoQnrCHBEXol0xEFei"
        "0iwlSymSJnN11rYcVf5sC+xVri9SlCDlKdg1oOVUR0e36HmfaVA+VBrBx0NggvpUYU620LHC/+aaYkO3tWNnz96FgwtHyInkTIZZ"
        "PnMiKlItmkgB50IiEVRMxDIqS5UTKIiV8moZ0yHpkvRI+oiBI3PnFiQrkrV9G31bsR3NnuxAduQ6UZ1ZeBbEgZWkKhw12LXSjRLm"
        "AEoyZVAVIhOTBfhCiBjC8lNWJgcrYJwkpSTXJt2YRDgKJb550MJgK2xUpPDASR4oaka5+f3YaMSruI4SZ4LEknLkXzyotHAWWhN+"
        "rXKj881CYpFlLdaxXkqvkqgF6cTqFj0G/eP+WUis6lu2HcceddD5x0QnMSshAeGnKBz/FJ0r+a1MUTWlA+uCHoMEhxa9toJtHdvJ"
        "ClJKyHYt1nZ9M0Tec/UJZUIAACYA/wIAS7aEwtpfErFNEc2PijVc1vDPn7d1Y/c5rDj0EeA1WWBXt/zVcqmj1hW9/gFuobbqX2Ou"
        "/XCTjKeHDi+FI+rMajB4py6U7o1hQesRQx30i3TehmP5sUSWcNqQKnyghhLYQSJPVBTV/CCanfLdiRifSGvnbSRWVR2CK/dxHONF"
        "5r64czUSjIJSA8uFBYkKmLs9VqqVPEUJ6IEmrH9dxWH1iPTmlH9uHmHSlGojpRjADfOwwxqB9zlzC3rNAWj5DTIv48o+W+nWYBDB"
        "TuFxISeJ9ptQSovPe2aNWOhBLr2yzcWerf+xrdv54pqRqlR/RHk0Ly1Ywt0v2+z1EbQ5BdZZtZnYSatOX2wLaFEGHjjzQKM0cekV"
        "oXB5GQBxcN74ZD5X9uXFnLf1O0Etdw48tNTvLhtM5loj6ghUt8NspncKcNSymO8ZQ4MQ12rn6xnJ6cHcXqS3HbZR2vVlrnZHhWiS"
        "YwKAgqx5E4UtBQ9QLcqyiIzlWW1aeWEnuRm0QF5t9H+QiN2C1e8Fenu1BbfKprVV1DnRGR0hp+ljsDOa96JMVUpu1XgaEeZ8z5Qi"
        "D6qhUD9QgUmWlwz40ByIKpYyMv/tMKMD9cGKKirXvNRylZ8DzXjczVHJO3NLQVqZeJHKoCYmxY0fK0Y5DRzKJfcWzMRDRM9XBAU3"
        "YlsA/fyp0r+PI+w4sXMVTVhX/hEekKan5e4CEtn3RTpDv4P/bMK2jyWftnTdso20npJgPBgcOWQmEvra6WWNs8bF/qRc8jEjNxJk"
        "RdLftTfczIBLAIMS3wAQ+OlAQjlGvqa2WqHOMDyZWnMLqZWtzN5R/uysiIjWiiX9uwYr8sA/XyShZB5eAAr1l70Lff5AHkYQIBSO"
        "RGNxAICEBZBMAaQz2RyAnS8AOCut6ZlEwihDAyCD7f7zkdjPBvAKZsKhSDYaTBEj9iF1fiFfdFboVALkJSkI7wY1LyZK5sUDvrj1"
        "j2oTf9Bfrs32r/GAAeTXoADo3ssXB/avTwmAQeqC4UXWza7zV+sNzFg/nn//c1ph7vqa4efkd2YNEoawmkmGrpPYrwKYeu5alf7M"
        "m08/+PHK6KrVwdy7LzL+XX9v7+z7VbagEsfXAsz5cO/B8NDj9cd/Q3Ttzq0nvmf+dy9eXQFgCRgqugIAAD4BAPwJfgTST5SLXEVO"
        "IETclci2jKFCTAqgxPVg9DHFygoLP6wkR5of4h8nPDWx+fc5GlqWLmMcDwY4J6bkbEUuq2pBwThh6jQZiga92IepI2OviGncHww6"
        "kWC+KkTkqJwxDWw4+XDOwWpLxdfdqxR7s6Gwms+pZTkUsGXVa3ZxH5uX8KmKozYqU2wpjzFTxI7JE5BQUblQ8Aaj/cYXAhGi43GP"
        "0w/vrrI60kIL9C5fqMeGvD98MpmJPEcpookDS0902iheeDf9oItUCnAnuVIIXLicH1WxGj0dK1EnlNGRiTYkR2/94GVaYZibz9Tp"
        "SEwCPQPCsY144DEszQOnqOUOPLRsHcQvHDLAYWDLSmsdh88+hC6KYrUN0WciuwS0HB4cyDockgoGhoYjjI0ERoT+BOIyKm6QWUXg"
        "BqFAjAKbKCDfIgH+V4VOVXEninvisfN2W2hk51YK+dupCw5ndHz/7tVF3mKhgLgPM1ErXybQRNRRqISKKRPupLYnO0StAGIgrmyA"
        "r4uenTEpfaESIRKKqwLXypxyZsYvE6CWJbVIbANhwWUmYZmiVF5pfjHPDEjhWBLwAm7L8H3lRINc6sLwIAs2UCDZ5toT18wQTnCf"
        "5NraDAn0zxAjGZLRgBkSqzMpNw9KCTawf3ma14bRcp6k4yiOnW4DpMUFHa6OlEDootWizopLF4bGhUo5BBTFuXrIl8MShFJi0r3z"
        "/9g+XAiaatCLDgDolIoV02DlsrjgvddRF8sABQ0ndMikgxbzao0El3D6knAlwcWeIXYk1lQ0nImlDAkXS23azOKyqpZTjMgQrVr2"
        "UhYyOnu8dw15wdiwVCKRwD8Mg0mocRLnoBaTMkYmKriYylsQ45ECfUwHK69ZT0OorZDXjFlz7zp676mfInf80t102t/Z8lN+4TUL"
        "GqyLMOstO9lm3DGhlNmWmKykDo6CLBEvzsi+1m7cLU2OZI4FD2JxTrEPs2AWhwRM3cU9tVyoM3g8qHSj4lmuaFRejE1UbufBLoTY"
        "Xixs9Wt1VpGYHAsD7ISgCUGUYvE4dymIm3P3yD9O9anl5sKXnudfcXN9QCNcH/xI6w/vcLiZXGVepoNDXFrA46PSnaskgsrJOMkS"
        "nPiWf+IBky8z1Kyy18fqe8JPl2J+VoINSfSFqQcRwrI7uMNUY582XWjiXg4hUL+IhJu/wHmoYBIXaB6WDIEGJrIpK97YgvLsJYA8"
        "Czyj1Q/ANw4MHpPZ6VhddKwsRaL8gkXMsKiiox/pDFRm4emwxCRilBo4D7ZydOCoZYdTJGSUVU2gislboTdpvwhG1GJxzfPF5yvu"
        "fRm+mJxepp0c0eznKC6J65phLMVSRTmF+xFzFr+PqctSMbIVVH7nXDDazGQOLAU7BH7gneGXq7VgCiCcZwhl4xiTdctQpuL/KKFe"
        "Xc2l0sFpvdodCjTFRKBse5KyANNVzYL5T2FS46fqWhmlQZohfuVlpsLBvRxSMj5+2FaMGNVYyIv9LtHisk/GNujloZGYE80OrCyl"
        "K/pxzQO6gPLnuUfQRaLr3z8lS5dvLrCWKiUE6lPAxh1KvyTGziLbNNU/w2g+LjCmw9VdFS+y9yWZHl2IFC47JEBXRh3bh/Tb/eRA"
        "iwNb833mREI1rvkdOXakKavp+QyJGtOLRWvW43qk3oAaaDCixlsO62E1qzMeVhT1y/R8yellXrwfBxebqC8PwEsLsPwVh/zkYtuL"
        "mu/df6tBCWpz7ifg4dMXGzBgCz1Ns2OeE1OiQEj0dC2UV6UTwKnxIF3bRmneRlnykwgYLhg0Tpi28nXpGUgXL99MU6b2AZdVn/rx"
        "a+aFERonKylj/FqVTJNdvCr9j7k/5n+YSrjwh7V/6z2nfs5JsW4cKHDwix5Bi/LYBIwO5qYIF34v3VPG/0/13QnIOR3l5R0cuaII"
        "V5Q3NTlkq6jowBRyFi6voPnXDnry1y2/PUdf3mxXvK7byZF7OEEFeQ15Z7ZPHkAE1CiCLFK1pbpayoJthiLYdLoaG+D0EAHfMSF1"
        "BiEuUIXAQA6EVotIXkytKFRTtElUZ+WAzFyT1b6mXZfXrDqX0V3olA37jB00DJ/DkZO//LWE/w/HOecs3CJBG7kiMVpVKChCczea"
        "NoutWfxWgH3UWl4ORNKq1vpTVU8J3qmuEbzdgeDAq2B0qeWXBSvvLz0reyTnOZdL0OEEB34OH7C+mYyqPQGotXkMCJk8drVazB69"
        "QogC9pgdEKUHYz8AL491XFqceaHBsSz4ALw21nZpYYbAXED4oc3h+MHhnHNer40DFH1jC8+Fgc5ymLfv8AbeucOgodlmyztqGG7w"
        "DeH7MrUR3aKABFrC+mHkJW1zQ67pc8c/sW2PaKcew20SNIXdFaXtBWIQEYGOfLuN16Od06r6lbaO29V0sUtKC7rwxguzEw+8Vf/s"
        "zRX8NaRjCH/N+56qf/6mPXvpZVAYv38e3gbbbWDUg6/pyUaqgafS83xkCY7R0BYMY0ugRKyfUM/jq2j6ZCMt5FXuDlh7MgrVJINm"
        "H+UWGZgMAXYHddZeeqEYijE6eitMCE9vq2WGhNhDvS1QmgwI+FHiIkWITEIcwQmgTM6mJxtoeqlvsPhJ+CSrmBFEMQ7u3a20BDJ6"
        "C7+5BsNfcEyomtubUWdVjnrBhhn9I4U9GYGxGOTgKvmYWbfOx3ThKn/eqO1jWwlqCVexD7lH5hgcW6MnH0jXsup9KEX/pD6tIMIW"
        "dr8Y0K6zJcoSGWsjjJyz+3HIoL4EbHc08/IfS83tpddZlbu9wYxkE83AV+1OWWXJCHmUo3UWsQrXIfGT9Tyena9JyEVRLLZlqzZU"
        "8DpUmAW1Y3Q0xJGwHBgHbfmIXV2gZnaaKzIvMtTszQwQb3oiREs2UjejVvQYYQbW+ZnOYhxqqtMCArzDXXBXnD79/N2hvofohmQ9"
        "TcXjGci+otsSlGy4ZNMVmaOMEGrGbgAJVRyeD79QXBPopp4opPdaA7uVnltz8YGMdHGiEk4IxThiKC7szeA2xaiH9nIYt1NmkNQZ"
        "irb0v0NLiaYiUYoAOB0AOiYccPLYtoTnn433HcGRBVSIqFwPT7DfXKEmeJAGfqV3y8EAcH29mUkK4JWtgpJp4gJFSNyLCKkLxGpm"
        "gGzHBa0lLBnjOFv+lLqY7yZ3qyGarj9kSENxQgQ1pB1K06MsHnd2oiyB9efj60DpDRCmGZP1VBWPpyf7JS+A9MzDMIxasOfY1eww"
        "cH1jGyybPnF8urT/OcHh5/pbAXEt+3wAqpndpbYupnrrxFZ1Geo3YXZpgImCYwQswaQPe5aFKe93D1ydjVo4F4FpAucSuC2y1fsh"
        "iN/w3g6cXw0ShZRGmso1IkPyA2bLHyFgxEWqAAEpU/pxHIL4wxDfxMGxyeOZPwhosWGHc5irexI+ybSyGQRQ4wBNStXjhMfV7Kav"
        "3vn9HWyr/AVw2sLbA/Eb4H4yaHoBEKzEqdzE96iU64mddXOtMHcugyO7LJ2o/+s0Hcbnd+3Vpz91BJMxgBs0EHWUBeSeGOpm91d3"
        "0ZfJyhMVaDWJz0DkS7eaAelg6fSJE5/Z+h3907bawmXTg6sHyj6HFsDwZ6XslUs/H4AaZpfN1sUsdoCprWYU4JB9NtP1srg0N2mb"
        "FvsL6jpUQ/UaPenATdnbRekGn4aE4hwLyoCM0smvto3m+XHcyfSvq2Mq82fp4dxw3L9zmymt4Hb7n28AlRq7454gzGeUdnNi482n"
        "oTpOT7qQrkXPrj+/jLykzNP/8dMlrQLcTgowQdX4eU1Gh7DSUlSebV+TMw/ni40lOK189ALNKhzP63IbT4VCxpNdnvE8YQiGcGMp"
        "Xmy04tbYByrXVuSaxKJKejsoC+7fuh/uF8CS2wA4RYNEIXsBwU2XqMfx0Zba45vf6ZmEk/VbDlR6G/geRE1Y8eZ+CNz0wzmhmv+j"
        "HP3bpBxvDTV9aGn62aWgc/ZwUryotb11RJletPHlxI1TiSuuUwoUm3uT6KIly15++NC90AzKibwD95q/E7Ddhx/93137ruct58N/"
        "z/39yP2W910HsE89VdoUp/s+JnxcW/M3nJljtq/gV7kpGZeJyDSr/802SMEnAla6+pvl6sPYmWcb4N4MUc7d2BXFo9jLzzbB/cDT"
        "gRxL93ogc61POJC6SF6tSwWEWsTOjkMOgTuBvvaaAm9Nqm41OZp6MGEdwFzr4UEkTmxHgMZZzaV3mf07Fa4It4vuNyt2uhJv98P9"
        "EcH4IiYq5uVPYSeY29B55ubfN2MWASO5PgepdX+PCN2QlTfdB/cxn2BEWL4CB2t/fgQiSIVzfRIw/mLRBx1cSOFtvAhfRCVcO2rh"
        "PA8MLwYkZP8YGAdjLWMyPdLBvLy4w/ORezRuBE5xzKgdk6ERDEP3QaA3Tllk/G5AUsTPvwlv48jxzKk/DM0YMP1egKQFU0P1Bzhm"
        "Rk/D0xKyj6eBZDhWDQykWpV0KBT0T+FgEWYHw4FaOFNmbu2X2AadohGA6cYXAJycnIkDzDU2nZ6EgBALwT30DXD+VuDPQ34NKhkk"
        "zv2dgqAEgNblf2ZzkT79Zz0n3T/u0rB5CUuQ10MPWBW7vaH4y4JACCdRM2bE4BOIgL2ARLid9Ha9QwdtctDL0bC593jA2AegrT8H"
        "X6eK4qworerAzyN31AYM5AApPlWCk98zqrDUZfQWxsVwTWigKFAyxdhxMMi0cyUDJWxsOkwHH5kzmu8rFdoMdGAgG/vwbleEp+vy"
        "nyB+GVNhZnQSTnLftxgo79jxtr0An8MsKKzx7LG2bsZLSTWMkq3bK1UBErMXdq+tvZa8JGn8O9LSPcbdBZCtwV7DEjAjNDoTnK8B"
        "Q19v2msGUX/9lLK58kcLbFJ+7s7Q0oO3N9+J7l1hPoYssAXIU5BRdc1wZGTocs0jyqurpGB7lL919/0rjv5y5q2TEweNUuICW0ic"
        "jROh36QgM2wd8TFYGy9+Wp2o0+aIMv0m/Y6Hg89Vv8J0AvNN/of/rtxUXdpW2lazYsv7f3vSeCQeMCZv6vSZuv4VfiRSvnzvwHdQ"
        "CzYFFGd+WEwsvmwraYLhLFHe3Wii+h2LpQleyRRlA9Zsd38K/vijSGyVJjeYs4/SyXVReWvXJvYnDGZXJJfRjHyBgeaT2DE369vy"
        "x4kIKNGTXDPqtMqGW8onCjT9YGw+HiQ0xQPO3UlESIkiqBuLqZTQfUKDkV9Gq0jO7o8hDK5cC3lUF5fWGcrJC2qqYovPtS5NHYSD"
        "hj3sRnvRkCEh5tpllMM9GaUIwJoM7OsNsn1LnwLGAURLmUn9m5mQKqBESzDkF9OC6OOPV/z2q5Q1j80udGl052Plv/2mnbyslOdZ"
        "weqXq8/Tf//1ye/nMirZJC62fKxSLShVfxl1Mcn+Lfr9LGfhFvv7WyrNIpX+AjyrZob7/ZfYwvTBhfYZ9fN4fFuis6Z1pqWt31x4"
        "ZSvRyfr+UbBxaPaHR1lO4sbmopkL2xn0ed8Bxn7i1PsT7+o31fI4KdEYZSPQGRytP7QC3GiX7pGlqpOyBGPk8cz7ySKqao00/QKV"
        "II0oUvEkytb7yBPZGKHcJukCB2juPJG+TrFRl82PkBTrPsjS8NvqqlZqP0cfPPZBXGOwbFnin/hOczhpbqljvf5xY7pq3QfZOv6P"
        "BISALJ9dW0U2m9H0CFkmR9MiJLOXkxZ6LMRqIjs1os6yCIvcpHF0impyQtS/JHBXPRx3cxMjRrYBRp5eWMzx7Xz1Bhq+UZW05dcl"
        "S5cAAAB4+5DMAwAAEdbS3v+K/n1i2WjCPABgKYgdNMB/gOFlPwZV//sJSb4w5xyxhwE4PhKKQDHhZ6CLrwJdcduARt8mEZZ0aaj1"
        "TD0hOHKWU6M5P6LYeP550cgy1W2MvlnUMWSS+YP//HRLP23nmOj2qq5tt2/+MrT77dvlxud7B67o6m87lFyH5itZO9A96sB5eNbr"
        "Ov8b/m2xJ+m4800c8176qZd1bP6VEAjFqiWviGkeJc0fjYycgY9WzCbYjAj2zzxzWD3d0zV6fMTcST0Zczx2+WJ29qsHBPdfHTOB"
        "QYhnNPVWu1Kw32bpAez5bP/U6Dha+AMS5jdq75GX1/pcZ2f/l1J0yCtxliEm5WecrXFXWyVxzEcU8TBHcyiao7qapE2LnlmlfnA9"
        "uU5QDOCNLglsoEU5rR/manFi+jrgEvBSg0btmvnUqBVEksUtGwkbEwsbiUs7EnFncaq/W1w+qQazsE+LOk6tWmzrlvTxIiRFZUH2"
        "NsDZmHvGQkV0ZMxUsqkHnb3bRfGuUeVLDYyr3jwkrXyqPdzIq6VKs+3oPFaSL5bESIsS4C2nKBIK5LvTeCx5/e44ZW1XS9UAAAAA"
    ),
    # Righteous, (c) 2011 Brian J. Bonislawsky DBA Astigmatic
    "tv": (
        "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"
    ),
    # B612, (c) 2012 The B612 Project Authors
    "mission": (
        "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"
    ),
    # Saira Stencil One, (c) 2019 The Saira Stencil Project Authors
    "mars": (
        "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"
        "5Qbd7KpCMVKdS7u6p8lP+bWO5jl83P34TnW3AAA="
    ),
    # Lilita One, (c) 2011 Juan Montoreano
    "amazon": (
        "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"
        "IlGl6FKWkI2xFOarhpvV7aadiwc="
    ),
    # Pacifico, (c) 2018 The Pacifico Project Authors
    "hawaii": (
        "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"
    ),
    # Bangers, (c) 2010 The Bangers Project Authors
    "ufo": (
        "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"
    ),
    # Fredoka, (c) 2016 The Fredoka Project Authors
    "cat": (
        "d09GMgABAAAAACNkAA8AAAAARjQAACMIAAEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGhwbn0gcMAZgP1NUQVRAAIEmEQgK3zjIFQE2"
        "AiQDgwQLgUQABCAFgjYHIBvKOEVHa9g4ADFwD0VRmTkjijJFGZf8f0vgRIYUfeg6dbdEsQg1Wq2YiWIoOIR6a83DPOTpvgp2c9vb"
        "sZ+ytMvbFpRRdLYdHGqH4hCOuWEWFhw/c3QE9R8MBb5CEPXUdr1yzxEa+yR3eH5u/2fJiOW9q753zdgYG/TYBggDqZKNbiMR45kv"
        "FfW9NhobVIzEqJdg9JdZxbC/Dulh8YWngGxHeNfW1zQ80fdD5r77MKC6wvXxCNkdwtbiqnB0pRAeY0HImrhEJv9wv1+thEKohPol"
        "47KIyVAfYnuoHmKH2L7YId8OsaM5/aZAduQUoQ4V2ZjTtc9NtqoAqxE7PQr1DkrlJgPWgdkPuZl369FuR/TFiL9Kly3Spm6jydw1"
        "KkAgRExepQHVG/4Pzun93Y0go+8EyQn1Cd9yYJDwxi2P+ECFPABAKIB/JdaGmDRap5knEvchr271DahiWTwDz9eyZu9Vk1JDdoyQ"
        "Kxw5Kj/XOzdd/34NQ0hNyk3OG0hZnUY4Coc6UCkrLOUpZDYOpVGS+Z9LbVLMDa9V7RSycAVhNuf+/ST3k5/jUtJytgKnKVGSMcu5"
        "rmqgOnXX8jgdEFsEYfVUQU1IuTd/7+uekTjTWg/GSOkV3/qcb9HqumdLRERERLyoj2O0aaDL5KOJK0JkOxxgABBgJ9gaMOSyCxUC"
        "0/55fvRiYFfXU7IB5Xynowlw4AEAvvxT5LeQQ84O2poAiQqQdpY44pe6CZbfcK62YL4Ok5UG3AF6zdIwPMxcTA/mdywRS8PysAZs"
        "DHYrjoJT4dbj9uAt+N/x9wkcgowQQmgiLCD0EH4nXCKMED4Tw4gJ1++7iNhNXEvcRmSDTyDwDH50gKNu8Q5l79s4EhbAWDoAKqhq"
        "l9SDR6sPn3YyayIH4y2SRHnUJNtWe0lhNdzES/wkAKQ+Ow88HiggWcLk7AKyyTonCoYSzsGpcQjn6Dr0aQE2Jdwu3iMRUskAyftY"
        "JpUk7XVd7HcZOBn3mGTOxyVax7jVdpGDOeWy5CGnx0OfGydwxONLmTNykoycaPjYwviUAAFBKu0sjGIS0tXZU5ti2adi6UcZUMZ3"
        "mpIlWBtbZb9IcTxPuWKnnFyVBeGOTLSq2CwSPth1we02flWIN7XVQJBoLWJngrMeHNnB39malVhJSMnI6RmZzxMIgoTBwD5i+ZTg"
        "4R0BDIJgqsWIwUAQBEEQBHUlCIadFZjIJFbLCbM4WePoLMXmxLcOmKgjCKImLwKBQKBCkZalU3oGRibmuJRWPnGbbJ/r6OVkuZgH"
        "HnnieS1P9YG9yOSAIBnggSgsxUZCGrMg1zwWtNKJ9L4Mysi0dq5dALsCAFwOklLlOQTClMRGQqpZSg/UykbFSRt00vtZNtCXA1tX"
        "KKDfFRCl6JdEq9dZ3+OxgWNgya46o07Nlgq5csuyu6fHULlSqGQwpSqX+a3geUBgreC0uC8TItBFIAt9A9LcYLPUBEdO7/LrhuQi"
        "VjrR64tfvpZ84XAlR3Q1TXPBeruGHAeM+lNF5O9X+Ueof8ykUCGtUCkYBDq2XEgsiZGSkdMzsmT55FRNNgOv2eeJvUJk8QxXV6y6"
        "PLtJZxalcnUZOPuY34bjn1L5z8TWSq0oRyuXuMUNhR2BV6vHazFBmfvMEaSVBJfF4m14osFxeriWtWfOs/NwmM6/ytHVjM4FCQ+4"
        "C3h3tNSLcP34dtyovl4/QJ0JqPWzpnLhllV4l0v7zRtasRiGsxsdCSRpD1GWRmd2sFYNq46Bm7sDV293YvRC7dFrqgFHbP2r4eZv"
        "Ama+qMjjYgK7QVnmN7KoIoFLM/ACqqtaMZvKDakzRL/cywofa/s9gauodHATV1OdXp3FlCvMTYjd40yUS6OqLkI9DXaOEiFEJaCZ"
        "3fx1bHms0ltxBamqj9GKYZMmjj68XaatlzVl5oIgjzvPhh612ofpVwE5ca1Iz5zuXXt29JD6YWhzoigqSqEuW/v6hru5F1ZrjXP8"
        "GtTSRDS9uotiOaJkYFt537iv0E4rcFcpd/UjjzHQclcHkDvYJv1KZNTv/pjfusorwix1o3JeFG4v1+8CBkrnDcQUO31qSzwf+uk3"
        "ATB4cPACUFDRQJi4ePiExBSUVNQ0AukFMQlhkykLFhsOjj88gdsPIqNAsyyQpWJaPK4l4lkavsUQWjqxxVIoiS34UrPF0ViGQAvT"
        "W7YgS2CyfkIsk0195Ai0X82CGYCzZL7tBCm9MQ3FEA3JUA0u0EjY+pErvm/8FSvCQIZlfExAgMWK0gfGF0Y7+Azs6ai59v9aLRjs"
        "8ofphbSS1Z34/VvaIn0xUPc/IwAMAAgGwGuSIsIP7jYfht8NqNX4Xv0VZ6PyC4cKAys+rRLLlz8cciURHYMPuNIXC4cfgSUTfRkK"
        "CTkqLR2IQTAms1gcdhkQ2dxCTCx8HT3PJ+PTlXCeQ4akvt4UxE950bmK6x8KH1eWtQHRB/0oIr/rDB9B8hEA7GM/GIDkB8FsCi6d"
        "/qQYn9R+UVEJjpKY2S51GAHch0+wEZg/ObhaAq9DSboUPmtBHn9zVNOBAQBM2u+owUDW4tGwOijD1SfYooAKBUjFUazGwZxbvO9d"
        "vF3b84KEi1WoxFQz+xfuJxlEsJmg1LTaSAC+LJtqhk00AOjDQsy/0ypOpnHyuOXIkmK8BPlsnGIlsnOYoECheNnSJcngkqxEqlxp"
        "imBg+o0CAIBSAABwHADfAdQ3gPECACACgPPzS4nN7OWYvcH6eg/N+iUOUGDb8tVlOPh0aKiHsQRuADEQEhcmFGNARBDubP9U4UmR"
        "8M7WOtkjZQhUXXt7ZVmBlsCBqifECm/FOCpKbGFyY6YaPWKUJh4pjvRa+L5B2CLx5dDxOWJszkwoVGQcE8LwpCqxplUdxpMEM8oB"
        "hP3ulC5FoFEpo2menxORtSzxaUcRTL/pHEEwB1R/nBQjxFhBbuY5mmuacbDlKr98ZeWEKE+aRr3dXisfDAILRFzl1YQTxHAwDgK7"
        "OL1EnceKOAnhsexBMdQHMRN5xK1cdpDmrJYIiNr2/OWUSUdKwcFCIDIRYwXE4vQSKM+ugIJYEHPO4NRLa+piEDMkuVyaXAWLFSjg"
        "mlR946mud2yfwDmRVMgDEDmU8Hxt+J2jAbenZXX6SgC4r8oqzlSoK/V4QKMVLBrIlxPB8iwVxbkV6CgXqX1epRcgWG3Qp8uPIPHS"
        "9gsAd0vb/n1v0qM9AG56qURFTEH4EMgkpQwgoh/60eAqVpw3GD4oZERxXv0CVaoWtDb8IKrR0Yz6jsnKHNW2qamVbNSGznrsNjDq"
        "UOBvmQ49tGE2ka5MZvGrIjnJn5DRNH3bTxXgNBRxxh2+OG1zfk2vZgOavgz0k+/HlSf7GVRQzHhCnS8KCv09Np57T+ieqOAV5fNH"
        "NKcbmqq5V3Fxwb8KzUjxOCHKNUlqo7isDlL21s32r9fYrJIIVUam58+TAdTFO41NFRAJ7QAg9/qrzLm+ivsLe9w+/yFeMKC4/RSk"
        "Ka84S0OIyARgv5msez/c9mJe2mhZ+j/VskfaIokk5RLVyHUvFPg4n5PsJhYp5w0kSZt8L2FHb9Mc6n4+BqxmGTa3AZFRL+pFfng1"
        "tauI59UvQDX3SeHLE6pMtNEc7+CM4U54qWZYOm/ggnXyrMbI+D6KRFJzAA4eh0kHc2awTpJdRMrOZXJvw8tMwBkRrMwkBqBfBmAD"
        "05Iw7LeenqX7SwqCSficJCgJkeJb9p9iHwf3THykqiXMDsSuXiQ7mwyuBubtM1m0oUNgQuXZFfCDYqv53hlHloC5B/jix6X5UGRD"
        "qMJUgoFgkOK7lfXNchKLxQMAdXX1vXZi+wHE8Cmr/UYoZ1A+f153o9Y1mk587hRQ+lD3Rd9OOgCWZEbvUz4kAU/6ESn4kdaubMWp"
        "xxhGwoaSQhR/cLAOzVMD6D0/tVWCovNIHIhONpYEHLg+VBICz3St1lyqNed3U7DDtVAldK5LreWBC0GKQlGf8GiXKa09GtpVz/mX"
        "POC6WnyJ7oQ8tiGUhpDyvjcxcv+oUgDWe7eFqRXikaXSggTcfSI2QLAsXtD6HpVPXuQ8ctI7QANBFDm6zO4EsEK0wJxBOIe1qsN+"
        "RcZ8wUSTNCx3qyEsli0o3KyR4SoXLg0pB6oEEbEsIXGWEmUyecpSTstPWTUwieG7GKmuRKBM2CCG0JZCq5CWSWkNmcsFy0SUSolK"
        "2Uzx9ls4W5RZvPnS1pklyNBLc4MF5VM4qhk7MNTc5qsP/RHzcbC6Khz69Ql6VGOfFDQh8mtnUfwkW3GTDAhAkVjNlBsYXmi+l8Wr"
        "STAzDkyLsikqTmO8WjesLuzo0kiJ4TA8UlUDf1wsuKPt/KJxy935zEHBzHyMNGF324hCddDaWAxUz1e9OLoIZwacR246dlVpHR7u"
        "zmATQnvZY/+upT4pLSfCuzzsm4bxDzMJnLI3HO+2KkjO/eRJ+lGPapim8fi2haeyFhIrfqktbm3zVSeVmPWiyxlO+jphDKUQJwcg"
        "FkwIMpnCVXDozK42UGKs5SzMJZJZT+M3J81p6uIw5gF7fNurlJQSmWtgUlduY1qESCYZXLyuABx68nrTpGDHlCW+wXbffWMQ4yxi"
        "ZvLxdEFY976vqgOQeQOZD9X1SdIPi8RIlLhZnA3jlaaRwznIExXIGWDZwFRzLWdMxFIiUfU+0HrYN2wXh/dHbPTu+PiI2AbZLyuZ"
        "qFwhSDoLHU7PARKrCrwGw2qxKkAs4p/DmEgr3LViOcfJpl1QDnIph/eBNJjiOI8lATK8dPSut3J+EjfKSHN47Aeao0J7dusOxuHj"
        "UTc5aAOV3KhRjVt1qfaHsAnubSTqHn7C4vpFe8Bu1MJZ4IG/3wqaLzS/khPmKUd6JPM4eLoNorLlfXDmLxJgugZG9aVdG5o2ClD4"
        "QjiwkqYAV3swUsnaVvXADXZpg1r9lJdGBnb+ZDAqyY/sy7qYNg8mlGfWhiW5gvoNZhzp9QIVTOtiPtue80CVla7yFZM8y4bs9obn"
        "ehogcBnGOdLpQNeAkCRhN7uTYboD45I78B2GCbO55GDsQAcwWToUWlBlQqFLc2orkPL7BkP6+O6jqNVWz+Bxo2m7DU1CI/+o0RRv"
        "64uD7JRG7lloVzaJSShvetZ1DT3rmJI2iwtu8TnNs7GXJIwtZ9dqc7HtmoQirqtR63CDX9epaCivZFRObBc6q3fxHKJB8bCvoE89"
        "o7iYqWhCRhyLJZIL7l9ywV1TFWIFvY3r9KAdFvwc1vQVoGAcB3r3WUUWYq3HeVLW5qQAle3vBCKdrISRlo2cVH0rqwRhq0SY/mCN"
        "7u1TZSPpmHQZ0Uf/hTY81MY989s1CasJsSAeDdms1kYxQw5oM8a/eiHakpzn1QHgcB97q6fj3VfI8wwh7hbEnJKzpfYOd1OmL8r6"
        "YjZuhjBWpNRyXT14LEjWqOsohGkiXV3Sr+cWG5wbbOufeNUDxFbUeE4M1kxqfIToTzNqmUsOngGYv2yDOZHZj0Ifd1w0vtWU5sAR"
        "WySfPG6WduN39yc7zrW0sXkt/EsN/FRMbx6X/935W975e7WDu5WEvKmARXDZG/R95IRQs4tIWKW47dj1QEiWpA+Ml+r6e3rpujIJ"
        "8ydRTqu/UHYQkT+RCf0yfNfDMoF2OZhF05XyXaEpubqO5ERdS3KWy1LOCzQls99l8z4SA+YveXOSGpD8vuLXgzJ5AmenPMVkRpJ3"
        "JnBkoi131q+vD6AMPliy0p/5gdd+LZkF2klyz/ewHGobi92TOM3kcplmOJNNXS73dLOzcmWtJSfYmBcebizICQ6tATNIiLcckuvE"
        "uqkwq1iBFCvgoNmXYA9fKuaPMS/MN8Bs99mgd3BapH72RauE53m7/oXaRsA8mnNGqLs8ZF6q0zyz2D07JBmIE/wd7K6op7DvyiVv"
        "7lFJBdp5Lj9eeEFwcIGfv8ldGBoGz6l5M7Wevs5fIuEN0g6BvhboGmdX5vSjDl8gIqGedkgGt46hqKeUKYPKxi6iY+XaCR5FVYpw"
        "bthc0GaiBy7dTiqw3KR7/YSGep/sM11Q0chPbz3fRmase54VPQCxRA397AbmRB8UGWqHpprlE+yOQgWYPsskBCrzmod7h26bqGqT"
        "iHLBc/vBzecSfrvmL+TynR2IF3Sru31B//ATBn1IKxFHDdJBRzibpw2WQy39c5cPVN0Jot4NmvJ+DhsZa4MCohXc9dsOVS77J+Sv"
        "xUzW4tvxP/xdxQUe0EaSb5oMo9AsvOkd2+Tf1kLfeBHUUwbJoLYxVPCoV/1DyWAGNDESZ1rcJZZZzuSQ7qLyaaHjvMtzlVpmpySF"
        "dLnKpoY6V6jixQkCp04jdCbGiVVKm5wocmo1xeMcYjAFUnpePxc12cLEGN2EmGipmBiVI9J0zVm7LmXVbNbqs1LBlA2CLnBjjmLp"
        "D9y/uU1JQaurlRGrL9WVmGJ1l5oraeEMxKC5HZestSpV8SFCIm7xaSRkrBySQ6Vm/lLnCMdFaydYNZzxRluS/v2uefSXtAtyHmjZ"
        "/nEzs2ufz+zANutiyrXOUa6wtkfQDSgMcyq3YjSf0IJx2Oxm3PT7POntNj7Lr9zOCKhe4drkkUeGT6gKcQTaqUNr4/dnt3T7jAy0"
        "+vFp+6z9FPYTyXPfq9MP8GyGqMCcZHMeBxh30fs0UrF2iP7HC6h0BEW8mdDzNbRhnkTCG6KBHHpSU1iKG50Yo4XLxlDFWBlToxNk"
        "2MwWvU0nTw81MGZ5UfR+KVNnVXSmuFpCQQNJUDH3lcpLyvg1duPKHQM7967apPh1zebRV2h3FRARef+ehQ9IznJ690lrF09vq2lU"
        "n/2XL/bsV9S2TGtfXOfYf20SdtoBCfPMCQH/7Tm4raOtA3/9PphEKue/QIeRQ4aAbP6X5ho9THYLAvSHh1HFl1AvoB4aRphfQpC4"
        "Pqwh7Z+oE1CbR4GOlcPH/o0q/kX5rfnf4Z/f//7+7XEzcPtJBmQBWfGmvhdQ/Ey5wh0KdUu2SsjZecZdGJiVKkOLWUxw1AdVQ98W"
        "CHJV+kylNQEpCDYi+bFxGUo9GqJdMsNHpUA85XABVD7yzzLe5qUC4c8DPOH5XiF/62MQ4mN0qgzxnAKskVtgcCQqjLpMpTUOyTea"
        "kEJrfIbC9oNgoPe5D2G/gH92iVDwy8APy5CxMsjKbB1BkaFMrDthDIgDdIWSlNhAd0xMoCvZWijRor9/tSBgFd6vf/HVf/+3tGkV"
        "XXi1VyTsPSegf8Wz7y0KoPzH8jqKmybO+wN8BoGZCms8Umgy3E+gIVFhdHAKANY6MMYnqoQ/8DcbMVK6dmaZjJnghuxDKDpSCsdC"
        "ZR4goSdUBFqdogn6ZEf7JHtqRDZSx3OIQ+PUz7k4SMAJWZlPaLnT/X2dw49DyGduUv5Ke0xjFKZyxG83gF5f+VgZ/J+MafMmic2Q"
        "IhVF3QqIjF0+3u8q1Opd+rRpIQ5iFaOyNA7cjZ1ytESJ7AK+w/J4+i90Om3g4C0rheKe7RYyRT8Pc35VKxDkZCm0OFydHx+VI7Ze"
        "C0xXxDjkeUajPDfGnq4I1P2jiKXnhzrFDeMiVN/yflwsECzexOevWiLg/7QZNJMQbxkcC7dmkmdcCl9gzFbGlMVENI7rg1v/U8jx"
        "ZXCfMKxagDZYT8OtI2AyCR0pg1xwqRdFPKXMIqjsHhKpGCuHmW1eZj1xuNwLNEMMVioiS1VC5KHvccLv6M2jcsSTAX0Tocp1RGQK"
        "fLL8tC8DtVSd7oVO9xIMznxs+DOX/Mn+y8Jc+KcGNxVku+vISBmsb64PDuQjr3k360vBQ5L64en9AXbjJbh0DEE8rfBpGrJ4lBww"
        "TyhHxPNK7FWPZcBuuMSLogLpOTj0/Wqu1L7247+dtbKI9Ah1Y+ruxA1T5lnsFl89xWJ7P0h3w9/jDYahTIZ7nGt9bO77x/w9cKkX"
        "tPtYezklUMs9VPLXV0woU7RtwTO2wSkz2Xj55n6oLOpcMdIG9YnCJwqFK2qFh1cOOLSgIiTZoXVHWJRF48YVqcyJHXHxnYnROrfT"
        "USgL6uGwxajkiJ9E9OSoGAEsEGR0Kgx2Th7WyM03xEXErRUEByP5VlsG8uwyMlICBcHpHkRsa8vGto7Mr4iRiHNLBCJ4O6MA9yL5"
        "ucspsMZlKnXGRIUhjptvxHLyDPYkhWAJb+AXQccNNP7s9F+199ypCsTbis1OsT6AEU86HASVjIB2EjpSDrng1hFU/r/Jvn0Qfni7"
        "wH/1mZkemjpfSB+at4dG3VByhnoDKhsFN2j8J/0z5dyEK79MNZ94TQFRkOAO1f9i3WUVPH8oMxM1BtryZFaGSS30vSnm/D7z+Kjt"
        "G5g++bAf+fkqtmlt14tBXVpjFlCTTInM/7MSjD1wsxdBxkrhpbS4VRCZxdZKkWLU+yQYjvPFki6PjJXkm/vgVg+d/uA9Quc8gXB+"
        "rbDfJUcgdX/sklGEf/1vOemc3EzaCTgBHPr3u6ug55kZ5zjN+GagOdTe3Q12VXTTwSNf/onz4UuKqkHVguL/70w6Y9sXfuUEl//v"
        "I5VtX/zB/64W6396tWRCxPVdXN6OJ+Pte217Swd6wZWh7KN/xUfnyT/7O+KO3pFH5z9f/ZXQ4f8Zic4PebGjwvHxuSM6L+SvY6D/"
        "n9nn8R8MxK+/aTv7+mMIcVbgh8eV6YsV1ZsztpJAMUm8WULdMnD3xkpIUYykgycULlkloW1ZefNmH8xOQ5FiJgykkG2CNtIpKyJX"
        "BOnIZVJXREqRLjamUBfulLnI5fogSrk/IknK09pWSr9uXs+gExzsCV8oBYVdFGfnTKACqp8ao1FogEaD0aIasHHrmb9/OhQcsGzO"
        "vns/bzEKQbmP6JKIUfzsvDwnIjskIWQrApMGlLzGRXt5UMmoAn2TDRmkhbaEInVUUmusvdWp4yc9/eYHHunvm7AyTSFPt8BAwDC7"
        "ZOMiVSm+lizOguEO9awziAy/ls374ZgINrtQtCiEyY9U0JmpaVy+rnopNjAO7n1BvzYCJbJNkYXIDXGSApljuH/ff71YYHdUd0aB"
        "PaRKztcVUAbM+AUwc1MOdS98K85zirbxGLO8irWROiyH27zglam10x+edFxT0sjXvwAiB/wUFOz/iCcoz+ZxKrM5lJxHpq9SaEf7"
        "Sb05VIVM+MNj6XMAs9MU8hgCYwe5Iuvff3yIgZnyWCuaoY+PbqyzAjJ9fKM9YmbBePlse43bOVERD71JQ1G3Eg5KYHP+/4R6XHli"
        "K9daGRpZFB4bWVkTkbBEmCHnsCXBXP53sUweZAfHScjnGZBFUK13m3MMCUTpK0iZhqAxbxglqKecqZLlW1wxxZYSmVvPWPIZQFBi"
        "S6S92iE2bVx11ZEdsDNLEhXlrrHYYistkSXRrCsGxQLEdG7VRkhk0eQkROSK9d+I1lZyeZW7xaI1nTxu5x6RgUMVwLCWymGL+TCs"
        "E4NWX8a7GBRNtcBBCRz252u0f5S7LnJjtn7cMFtUZXWEI6XJHjGjcLy821Zi0pvzm7Alg8mXZQiEpVIeM9gGGnz1Jp141CrSy/Wi"
        "ezHANB+s2cZgPzNgTmlXcyoPmGhQuUqtZxwwMkg0tlWZegQ0GQLtgc9ZxYGmqqN6cUSgQ/cbPQthtKzebsVjTvfPrhow0kQnDFK9"
        "7ICBRqYS6M6nHWb3BaEayX9WidEbBFcoweTryOsmRhqjeRRF7zUz0unNd1GPcUwHd7BVwSOBt08MvLgqO95IRwTpcDHDxVMs08LX"
        "6c5Jyd5VA8uE1eyXp7wOtt5WHhrmilbPKNwcs7peSZt2W37vMhmqZKtNjx+qUIFHWxXPFCEOuB+/end8inXrgz0nh3tS9V+xu4b+"
        "mxjpOPaG0DeIfDgehjwFvSRhn4XeniBypierBqkORsf9Y0xKjwrtp9kZ9ebW/xDx5STm/GW0OnPbSVQ8HMpcGCrWFkflLadY6B2h"
        "4gh3UdI8qplSIDsyKhMM+gXt31Py5efHl85eRu/4DnydOYgLn3lmLn3a1nzD2bAphKlgW+BiyfweS/fLBwZDLzZ4BuEhSB6gDEfJ"
        "ZMnDlMfUw8BSmW6YBpzHKct9RWLfdZQpNASVCLnLKYC32ZRhiXQrJzHm22Lp85VTIksyQs20HpJA8K6TSuCZU9CfJqcwusTutVza"
        "cpJQQOoDaZup6zgCIWkdlbtH7KZ3pUxGfjKn8AmUee8EAtJ6qjkzNLJEMYUxz2aD5ismRbnTLYC2UVZVl6IAR6nf+Tr8fbgxUvGT"
        "eBLBP4u7mgoGEWdtrowxzBOJeJcBqdNKWy9x3ZmvUi28WyQEa30j5/rQhzRiiWYIpGykejQSscZDI83V+q4TFv29isPp+cslWU+z"
        "ziO9vKwRiTTDdFlVrRM5RV2tzvIjksxPxNIYDsnfxP2eelRRVDgR1GyUecoYLKjUI1tJ6XwsFX+YR0nfmKFRHyWiJ2cF4jeS530U"
        "ST7OI2dsTCcv/yCWfqB70oMMlUIsRtmQHLCmUJpxW5NYcO5VRH42F2YlHcQ1D1KbR48xznqACwZTrIPk1ts6dV7Tb0W5m9ozQxdW"
        "Vyyx5BSvCKktC1ucl6iuj0/MRjSxqYkBBH/8xMYHTGEVC2TEcXQQIo2VXpdwXHtdXt5/Yv4JVBnqfw6iz65lJ1iiUFeSrV4enz3d"
        "Gteamhs6qT46lTN5JYfP7vFJJNdKTgmJlI4X4/zJCyV7hT60x0sBgCm1OkuBXc6NFacOIN2cSEN6kdoRnqHUJYWI178+Qozo2p8W"
        "H2Z2ZCPi3yf6MqTxxzP+OOorZ8h1t1X8SWW9f566zptL7fvhwMEjO48t3DHTSmKlzqLntkR07iIxN7BZ1x8wAhKXgqprwmWZEAxl"
        "LBOJ52XcPimw/qo8qb6IFU13tfJ4bePp0cs8zf9o0I2i138f8TrYPJ0fxB5KYMQUTL5Hl0lgpZ/HQk9p234HXfSQ3RtsHTGRJ44M"
        "+k+MXgmTLU+6/Jhj4y+vj9u9CXxypSeaGXGMxhMyvuP0OHrzidN/0IYCpfLINwwH441OLtUN0kGWhDyok0o0p8gCyimNVKodTA00"
        "7knKyceWyEGy//byT9LArKF335/lOqjzkWynVL2f4vwDKI8/u58tqxGy0vrB9qHZv/vTWMLJc8nPw8eUAP5k1XvpDil41Anp/Hf/"
        "7i7t84qOlUb5kSkjS6+/m7svRU1h/lacEfAbjpVF+ZOpI4uY0uLePmjjjZsxqxK8DaXopmfFpgfu7HjvzAV1dbV1K5tGcrKb3q7q"
        "WTGpCJyePv2COaNq3YyA9PfLR7HTjzc2frST6zaKKrKyJ5SPTysszcnLL01vkhKReax0BossEHa8jndVZOYUlY9Pzy/Jy8srSW+S"
        "jaHIa5kUhyzgwejkj8bgzm/X/vVwRdDnrj/W7ACAqBixs3R5/vqQMXE5BwMALPu/RxuwxaNRf0k43EMAgP82blwBAIBb663OL0u6"
        "V2hu1wBAhAUAABjg31Ue/DNA/b+Ctfqh+dKIBWeQT+opMwcvP1GljKkBq3+eJj20HvqFHJxk4YVmoU0f8Vuk/hBGcugbp79T5YyR"
        "YWYBdnbQ5jJx24+a3XiZyTepoJiwraKy3kti1iW52LUcOSqzGqjXJk/7knpnqkDaJqfKFKoThIk9HSRKUG2grnN49RNaDJCEoOYx"
        "cvwBLUHIEWAlCqdmoceGWwYIilFjaCjEM3tSbmMTXmHAVXx3iNwlcI2iXutKAdVN5HgUowJJ5aXUTwIalaQGYpsGV62ACCfpldJq"
        "Kr5DOG0cVg6DXaKp46D6wKmTvmQQwJ2ToyWql8LGI/TYUz8yvTq2UjP4qID3ScDVpRKlFs0GfAEAG4FyOhbFxgUwAATon4EBfo7P"
        "IACaCzwFu/IbHJq1mKJNrWo1OkgEMzCykMh2CZUhQVsvFXioV+qRHprV+VqOCjadvdRIaNPuqYosdGhpGvFfz9XVakEHdiqjV66V"
        "jYLUKFUlTbHUjlcLYguB0iRWUsucpPoNpCEIbfJ2uWTJG7SCXrKC2KiWfZKGpqmSQqNSp8T9N/hewXYA"
    ),
    # MedievalSharp, (c) 2011 wmk69
    "dragon": (
        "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"
        "bEWeYnR6fNbJNHpNkSxKfy02PTYrNLldbo2C9Z3ni1KLq2CQyrB6/6wL537fXeEZaeyygFqQDx/lGaXtHw5MgLLz4UNdxhTBPW+w"
        "mmWgFxIrQiJYNfFleVliD6dxXg6ZfAcKQb91OO/PTdeRdL3tud7LGKSO3FCekMGzUioTncT4PA8T37hmw4ukxwPfDouS42H5uEuu"
        "xXmwpRYuCBN3BryCq6CndF7OEFMngfqfXloZtTK0gH7QJ4eU7pQSkOTVkFiSY76TuTosn/x49NGSzj8jxqyVF2qFlBKYkNbILROa"
        "3wd/OXHC4GMK1kSOnE/SBxpI6dEBLofXpawh96S6FRgj0jDB4nurSBWuWZhCJdHEMvmDWZh3fp4i2/lyqLUpypFR0ULXHEsOVJeX"
        "1IoqmTyKBBIJ3dLpi01SpCFJ6NkAitB7SehTxhClYB36SC35XXnM7tg2Gt+iK2v2GrRdl+WjZjilopgMrseXwXHiLx+PJrMqQ01h"
        "v315oJwjCpGGfhwAyljqYN5cNruOZAn2jB5JjHTb9AFfPLwuABw0cdO9ohCIL5WQbtTpp1S16d0Nq5McCs9BjdXl15YyDrt+pYH0"
        "oke9pEj9W7dyJwUMDTLDoh0jUkOW0duAkwxblwTwd3pHh0otH7GDSTllXu4hY/g31BJ7O8g0ginQMScNGzjWNwuzlTbT1bRzfYLx"
        "4Pg2avxo3auI1MePy8/cJq+czpjJZMgkBT+0cddgmlnPY6czP5PuDm/1y2LIu9zEP8TS7aR8qV7VlndYxoUjTL7imM4oPwutZrZQ"
        "1YeXcD9Y5P7buKBgaDmGKH7vwkyuVZBK+CxOTEn2THOQRJU3cke6zgze7audT2bYW5vfSbB+623acVZJ/JBv+nfWLcBKXlE9ZKKm"
        "idgLT+JnEzr74u4hBw+O2kNVriX8xfy2XSjV6jOtwne/RjOmseeKyj3Kr4DPKLFH04Cn56GnX9h3z8Lc26f4mXGAEFaHkcQ4fdzc"
        "nNz1CizP537YZfmC5RZcGiXLXwx379s/ykhJ2lX3+deRjZyTrN8RM5B0aAnBa4ZZHHNIVFZ5qL4Qz1EASWiO7EozomNrxbg22VAV"
        "qPaXR8377qTshaV8ZceBPd/weGZQ6XycEWdyYHrUPIY/+yr7AFsNdORbdUcYUYwzxM4Z0p3g+d73wi4rFhS34FKBLP8X9779YwwT"
        "W7RQ9zm4EtnIPaWHqZMr9cQdeyhJkqcEEjzj1SapWR8p1YZKDpWCm7wHTpYWsq2vCVogEyrDCiKIoxbFIUO13tJTjyhQJGiyrRUB"
        "GaMAUF3IBDVtTFnOx8W/d/Z0jtjcSvhQZ9b4Cv5//F8w8i/kZgCAC4AWwv8Nwnmd1QnMHbjU1LIF0B+BDJpxHzDH25rP3NiA2eFA"
        "yxtg6t9pPVNuLvsEzuP3DR1pJSMFDSe6+s4DEGotZ9PVv8gyLGhpY0rZm/hDgOZiS4OPtS6hhDsry8C/YGwVoxmY7YdkvlDUf+5q"
        "vlljaJ5NVn3M5qjZ4bXMsxQHpuPCcrwUYs5b3j34Q5dgdYoaZbICBmfJ8jUVM/94nV6XBbfyWNrg7YyR2Pu0BdPg9y7jS0kLVBcp"
        "6gyl5R/c9IchWbJbdHuWoXmzT/9W4n1X59PxfCQEIa2CEjxb7mjLQbN5feNkXWG9KO9JFUzmHHL1dR0/aZygRntJSAvlSP9Qfq3A"
        "PCRYA/4RqbCPnhAXXriLrFcCgGbVKkWJ4QrMkml5MahTrIYCCrUDN5CpVc4WwHYj2UuTEOFDgT3I6/7/WCsF"
    ),
}

PAGE_VERSION = hashlib.sha1((PHONE_PAGE + LOOKS_CSS + LOOKS_JS).encode()).hexdigest()[:10]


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


# ----------------------------------------------------------- start at login

# At login, macOS opens Terminal on a small script that starts CouchPad. Going
# through Terminal means the Accessibility permission it already has still counts.
LOGIN_ITEM = os.path.expanduser("~/Library/LaunchAgents/com.couchpad.login.plist")
LOGIN_SCRIPT = os.path.expanduser("~/.couchpad/CouchPad.command")


def starts_at_login():
    return os.path.exists(LOGIN_ITEM)


def set_start_at_login(on, port):
    if not on:
        for path in (LOGIN_ITEM, LOGIN_SCRIPT):
            if os.path.exists(path):
                os.remove(path)
        return
    here = shlex.quote(os.path.realpath(__file__))
    python = shlex.quote(sys.executable)
    for path in (LOGIN_ITEM, LOGIN_SCRIPT):
        os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(LOGIN_SCRIPT, "w") as f:
        f.write("#!/bin/sh\n# Starts CouchPad when you log in. Turn it off in CouchPad's Options.\n"
                "python=%s\n[ -x \"$python\" ] || python=python3\n"
                "exec \"$python\" %s --no-browser --port %d \"$@\"\n" % (python, here, port))
    os.chmod(LOGIN_SCRIPT, 0o755)
    with open(LOGIN_ITEM, "wb") as f:
        plistlib.dump({"Label": "com.couchpad.login", "RunAtLoad": True,
                       "ProgramArguments": ["/usr/bin/open", "-g", "-j", "-a", "Terminal",
                                            LOGIN_SCRIPT]}, f)


class StayAwake:
    """Keeps the Mac from dozing off while a phone is connected, and for half
    an hour after, so the couch is still warm when you come back."""

    def __init__(self, active):
        self.active, self.proc = active, None

    def set(self, connected):
        self.stop()
        if self.active:
            how = ["-w", str(os.getpid())] if connected else ["-t", "1800"]
            try:
                self.proc = subprocess.Popen(["caffeinate", "-i"] + how)
            except OSError:
                pass

    def stop(self):
        if self.proc:
            self.proc.terminate()
            self.proc.wait()
            self.proc = None


def restart():
    args = [a for a in sys.argv[1:] if a not in ("--new-code", "--no-browser")]
    os.execv(sys.executable, [sys.executable, os.path.realpath(__file__)]
             + args + ["--no-browser"])


# ------------------------------------------------------------------- server

class Server:
    def __init__(self, control, code, link, port, source=UPDATE_URL, awake=False):
        self.source, self.updating = source, False
        self.awake = StayAwake(awake)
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
        elif path == "/looks.css":
            await self.reply(writer, "200 OK", "text/css; charset=utf-8", LOOKS_CSS, True)
        elif path == "/looks.js":
            await self.reply(writer, "200 OK", "text/javascript; charset=utf-8",
                             LOOKS_JS, True)
        elif path.startswith("/font/") and path[6:] in LOOK_FONTS:
            await self.reply(writer, "200 OK", "font/woff2",
                             base64.b64decode(LOOK_FONTS[path[6:]]), True)
        elif path == "/pair" and local:
            await self.reply(writer, "200 OK", "text/html; charset=utf-8",
                             PAIR_PAGE.replace("__QR__", qr_svg(self.fresh_link())))
        elif path == "/status" and local:
            await self.reply(writer, "200 OK", "application/json", json.dumps(
                {"connected": self.phones > 0, "trusted": self.control.dev.trusted()}))
        else:
            await self.reply(writer, "404 Not Found", "text/plain", "Not found")

    def fresh_link(self):
        """The link with the address the Mac has right now. At login, Wi-Fi may
        not have been up yet when CouchPad started."""
        self.link = "http://%s:%d/#%s" % (wifi_address(), self.port, self.code)
        return self.link

    @staticmethod
    async def reply(writer, status, kind, body, keep=False):
        data = body if isinstance(body, bytes) else body.encode()
        writer.write(("HTTP/1.1 %s\r\nContent-Type: %s\r\nContent-Length: %d\r\n"
                      "Cache-Control: %s\r\nX-Frame-Options: DENY\r\n"
                      "Referrer-Policy: no-referrer\r\nConnection: close\r\n\r\n"
                      % (status, kind, len(data), "max-age=604800" if keep else "no-store")
                      ).encode() + data)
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
                    "v": PAGE_VERSION, "login": starts_at_login()})
        self.phones += 1
        if self.phones == 1:
            self.awake.set(True)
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
                if isinstance(msg, dict) and msg.get("t") == "ping":
                    await tell({"t": "pong", "n": msg.get("n")})
                elif isinstance(msg, dict) and msg.get("t") == "update":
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
                            self.awake.stop()
                            restart()
                elif isinstance(msg, dict) and msg.get("t") == "login":
                    try:
                        set_start_at_login(bool(msg.get("on")), self.port)
                        on = starts_at_login()
                        text = ("CouchPad will start when you log in." if on
                                else "CouchPad won't start by itself.")
                        bad = False
                    except OSError:
                        on, bad = starts_at_login(), True
                        text = "The Mac wouldn't save that setting."
                    print(text, flush=True)
                    await tell({"t": "login", "on": on, "s": text, "bad": bad})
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
            if not self.phones:
                self.awake.set(False)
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


def hurry():
    """Ask macOS to treat this like an app you're using, not a background job,
    so it isn't slowed down or moved to the low-power cores."""
    try:
        call = ctypes.CDLL(None).pthread_set_qos_class_self_np
        call.restype, call.argtypes = ctypes.c_int, [ctypes.c_uint, ctypes.c_int]
        call(0x21, 0)  # user interactive
    except (AttributeError, OSError):
        pass


async def run(args):
    if args.dry_run:
        device = DryRun()
    elif sys.platform == "darwin":
        device = MacInput()
        hurry()
    else:
        sys.exit("CouchPad controls a Mac. Use --dry-run to try it elsewhere.")

    link = "http://%s:%d/#%s" % (wifi_address(), args.port, pairing_code(args.new_code))
    server = Server(Controller(device), link.split("#")[1], link, args.port,
                    args.source, sys.platform == "darwin" and not args.dry_run)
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
