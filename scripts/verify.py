#!/usr/bin/env python3
"""Verification entry point shared by CI and local development."""
import argparse
import subprocess
import sys
from girtools import boundaries, build, focused, policy, project, replay, fixtures, vendor


def static():
    vendor.main()
    deps, _ = boundaries.validate()
    print(f"Validated dependency boundaries for {len(deps)} modules")
    for name in ("test_project.py", "test_replay.py", "test_focused_targets.py"):
        subprocess.run([sys.executable, str(project.ROOT / "scripts" / name)], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("static", "scope", "targets", "mathlib-roots",
                        "dependency-cache", "fixtures", "replay", "offline"))
    args, rest = parser.parse_known_args()
    sys.argv[1:] = rest
    commands = {"scope": policy.main, "targets": focused.main,
                "mathlib-roots": project.main, "dependency-cache": build.check,
                "fixtures": fixtures.main, "replay": replay.main}
    if args.command == "static":
        if rest:
            parser.error("static accepts no arguments")
        static()
    elif args.command == "offline":
        subprocess.run([sys.executable, str(project.ROOT / "scripts/offline_milestone.py"), *rest],
                       check=True)
    else:
        commands[args.command]()


if __name__ == "__main__":
    main()
