#!/usr/bin/env python3
"""Read-only proof inspection; never promotes verification evidence."""
import argparse
import json
import subprocess
from pathlib import Path
from girtools import boundaries, evidence, project, replay


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("progress", "modules", "dependencies",
                        "closure", "acceptance-closure", "timings"))
    parser.add_argument("args", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.command == "progress":
        return evidence.main(args.args)
    if args.command == "timings":
        if len(args.args) != 1:
            parser.error("timings requires a Lake build log")
        print(json.dumps(replay.build_timings(Path(args.args[0])), indent=2, sort_keys=True))
    elif args.command == "modules":
        p = project.Project()
        print(json.dumps({name: {"path": mod.path.relative_to(p.root).as_posix(),
                                 "owner": mod.owner, "imports": mod.imports,
                                 "options": mod.options}
                          for name, mod in sorted(p.modules.items())}, indent=2))
    elif args.command == "dependencies":
        p = project.Project()
        boundaries.validate(p)
        print(json.dumps(p.graph(), indent=2, sort_keys=True))
    else:
        script = "DeclarationClosure.lean" if args.command == "closure" else "AcceptanceVendorClosure.lean"
        subprocess.run(["lake", "env", "lean", str(project.ROOT / "scripts" / script)],
                       cwd=project.ROOT, check=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
