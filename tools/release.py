#!/usr/bin/env python3
"""Set the version for a new release.

    python tools/release.py 2.2.0 "- What's new" "- Another change"

Then commit and push to main. Every copy of Clipper offers the update once
version.json on main has a higher number than its own.
"""
import json
import os
import re
import sys

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
app, meta = os.path.join(root, "clipper.pyw"), os.path.join(root, "version.json")


def key(v):
    if not re.fullmatch(r"\d+\.\d+\.\d+", v):
        sys.exit("The version must look like 2.2.0")
    return tuple(map(int, v.split(".")))


if len(sys.argv) < 3:
    sys.exit(__doc__)
version, notes = sys.argv[1], "\n".join(sys.argv[2:])
with open(meta, encoding="utf-8") as f:
    info = json.load(f)
if key(version) <= key(info["version"]):
    sys.exit(f"{version} is not higher than the current {info['version']}")
with open(app, encoding="utf-8") as f:
    code, n = re.subn(r'^APP_VERSION = "[^"]*"', f'APP_VERSION = "{version}"', f.read(), flags=re.M)
if n != 1:
    sys.exit("Couldn't find APP_VERSION in clipper.pyw")
compile(code, app, "exec")
with open(app, "w", encoding="utf-8", newline="\n") as f:
    f.write(code)
info.update(version=version, notes=notes)
with open(meta, "w", encoding="utf-8", newline="\n") as f:
    json.dump(info, f, indent=1, ensure_ascii=False)
    f.write("\n")
print(f"Ready: {version}. Now commit and push to main.")
