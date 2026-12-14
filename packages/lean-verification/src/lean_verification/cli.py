#!/usr/bin/env python3
"""Verify a configured Lean package using the shared replay engine."""
import argparse
from pathlib import Path
from .generic_adapter import GenericAdapter
from .replay import main as verify

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("mode", choices=("incremental", "full", "watch", "status", "explain", "consolidation"))
    args, rest = parser.parse_known_args()
    if args.mode == "consolidation":
        import json
        from .input_manifest import InputManifest
        from .inspection import discover
        options = argparse.ArgumentParser(prog="lean-verify consolidation")
        options.add_argument("--out", type=Path)
        options.add_argument("--propose", action="store_true")
        options.add_argument("--preview-exact", type=int, metavar="LIMIT",
                             help="Preview and locally compile up to LIMIT checked exact aliases")
        parsed = options.parse_args(rest)
        if parsed.preview_exact is not None and (not parsed.propose or parsed.preview_exact <= 0):
            options.error("--preview-exact requires --propose and a positive limit")
        root = args.root.resolve()
        manifest = InputManifest.capture(root)
        project = GenericAdapter(root).project(manifest)
        report = discover(root, project.qualification_modules(), propose=parsed.propose)
        if parsed.preview_exact is not None:
            from .descent import previews
            report["sourceDescent"] = previews(root, project, report, parsed.preview_exact)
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
