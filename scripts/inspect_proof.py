#!/usr/bin/env python3
"""Read-only proof inspection; never promotes verification evidence."""
import argparse
import json
from pathlib import Path
from girtools import acceptance, boundaries, evidence, project, replay, inspection, complexity, witness_migration


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("progress", "modules", "dependencies",
                        "closure", "acceptance-closure", "acceptance-summary", "timings", "axioms", "statements", "complexity", "witnesses", "migrate-witnesses"))
    parser.add_argument("args", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.command == "migrate-witnesses":
        return witness_migration.main(args.args)
    if args.command == "witnesses":
        if len(args.args) not in (3, 4):
            parser.error("witnesses requires NAMESPACE OFFSET COUNT [HEARTBEATS]")
        try:
            offset, count = map(int, args.args[1:3])
            heartbeats = int(args.args[3]) if len(args.args) == 4 else None
            inspection.witness_inventory(args.args[0], offset, count, heartbeats)
        except ValueError as exc:
            parser.error(str(exc))
        return 0
    if args.command == "complexity":
        return complexity.main(args.args)
    if args.command == "progress":
        return evidence.main(args.args)
    if args.command == "acceptance-summary":
        acceptance.main(args.args)
        return 0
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
        p = project.Project()
        if args.command == "closure":
            inspection.run("closure", ["GIR"], p.owned("GIR"), inspection.CLOSURE_ROOTS)
        elif args.command == "acceptance-closure":
            print(inspection.acceptance_inventory(p), end="")
        elif args.command == "axioms":
            inspection.run("axioms", args.args or ["GIR"], p.modules)
        elif args.command == "statements":
            inspection.statement_inventory(p)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
