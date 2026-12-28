# CouchPad

Use your phone as a keyboard and trackpad for your Mac. One Python file, nothing to install on the phone.

## Install and start

Paste this into Terminal on the Mac:

```
curl -fsSL https://raw.githubusercontent.com/robertsdkyle/couchpad/main/couchpad.py -o ~/couchpad.py && python3 ~/couchpad.py
```

Allow Terminal under System Settings > Privacy & Security > Accessibility, then scan the QR code with a phone on the same Wi-Fi.

After that, start it with `python3 ~/couchpad.py`. Or, on the phone, turn on Options > Start at login and it opens by itself.

## Looks

On the phone, tap Options, then Change look. There are 18: Neon sign, Cockpit, Arcade, Synthwave drive, Old TV, Mission control, Mars rover, Amazon rainforest, Hawaii, UFO, Cat belly, Dragon's lair, Neon pinball, Black hole, The actual couch, Deep sea, Northern lights and Classic. They react to swipes, clicks, scrolling and typing.

## Update

On the phone, tap Options, then Update CouchPad.

## Safety

Use it on your home Wi-Fi only. The connection isn't encrypted, and anyone with the link can control the Mac. `python3 ~/couchpad.py --new-code` cuts off old links.
