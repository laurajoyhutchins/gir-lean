#!/usr/bin/env python3
"""Verify a configured Lean package using the shared replay engine."""
import argparse
from pathlib import Path
from .generic_adapter import GenericAdapter
from .replay import main as verify

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("mode", choices=("incremental", "full", "watch", "status", "explain", "consolidation", "demand"))
    args, rest = parser.parse_known_args()
    if args.mode in {"consolidation", "demand"}:
        import json
        from .input_manifest import InputManifest
        from .inspection import discover
        from .descent import add_arguments, check_arguments, attach_report
        options = argparse.ArgumentParser(prog=f"lean-verify {args.mode}")
        options.add_argument("--out", type=Path)
        if args.mode == "consolidation":
            options.add_argument("--propose", action="store_true")
            add_arguments(options)
        else:
            options.add_argument("--module", action="append", default=[], help="Restrict report targets; retain full dependency scope")
        parsed = options.parse_args(rest)
        if args.mode == "consolidation":
            check_arguments(options, parsed)
        root = args.root.resolve()
        manifest = InputManifest.capture(root)
        adapter = GenericAdapter(root)
        project = adapter.project(manifest)
        report = discover(root, project.qualification_modules(), mode=args.mode,
                          propose=getattr(parsed, "propose", False),
                          targets=getattr(parsed, "module", ()))
        if args.mode == "consolidation":
            attach_report(root, project, report, parsed, manifest, evidence_from=adapter.cache)
        else:
            manifest.validate_current()
        output = json.dumps(report, indent=2) + "\n"
        if parsed.out:
            parsed.out.write_text(output, encoding="utf-8")
        else:
            print(output, end="")
        return
    if args.mode in {"watch", "status", "explain"}:
        from .live import main as live
        raise SystemExit(live(args.mode, rest, root=args.root))
    verify(fresh=args.mode == "full", standalone=args.mode == "full",
         adapter=GenericAdapter(args.root), argv=rest)
