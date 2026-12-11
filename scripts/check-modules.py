#!/usr/bin/env python3
"""Check that `agda/Everything.agda` imports every library module on disk.

A module that exists but is not imported by `Everything.agda` is never type
checked by `scripts/check.sh`, so it can rot silently.  This script compares
the module names found on disk with the `open import` lines of the build
entry point and fails on any difference.

Modules under `agda/Sigma/Tests/` are deliberately outside the library build
(they are checked separately, see `scripts/check.sh`), so they are excluded.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AGDA = os.path.join(ROOT, "agda")
EVERYTHING = os.path.join(AGDA, "Everything.agda")

MODULE_RE = re.compile(r"^module\s+([A-Za-z0-9_.]+)\s+where\s*$", re.M)
IMPORT_RE = re.compile(r"^\s*open import\s+([A-Za-z0-9_.]+)", re.M)


def modules_on_disk():
    found = {}
    for base, _dirs, files in os.walk(AGDA):
        for name in files:
            if not name.endswith(".agda"):
                continue
            path = os.path.join(base, name)
            rel = os.path.relpath(path, AGDA).replace(os.sep, "/")
            if rel.startswith("Sigma/Tests/") or rel == "Everything.agda":
                continue
            with open(path, encoding="utf-8") as handle:
                text = handle.read()
            match = MODULE_RE.search(text)
            if match:
                found[match.group(1)] = rel
    return found


def imported():
    with open(EVERYTHING, encoding="utf-8") as handle:
        return set(IMPORT_RE.findall(handle.read()))


def main():
    disk = modules_on_disk()
    used = imported()
    missing = sorted(set(disk) - used)
    unknown = sorted(used - set(disk))

    if missing:
        print("Modules on disk but NOT imported by Everything.agda:")
        for name in missing:
            print("  %-45s %s" % (name, disk[name]))
    if unknown:
        print("Imports in Everything.agda with no module on disk:")
        for name in unknown:
            print("  " + name)

    if missing or unknown:
        print("\nFAILED: the build entry point is out of sync (%d module(s) on disk, %d imported)."
              % (len(disk), len(used & set(disk))))
        return 1

    print("Everything.agda imports all %d library modules." % len(disk))
    return 0


if __name__ == "__main__":
    sys.exit(main())
