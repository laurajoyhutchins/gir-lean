#!/usr/bin/env python3
"""Verify a configured Lean package using the shared replay engine."""
import argparse
from pathlib import Path
from .generic_adapter import GenericAdapter
from .replay import main as verify

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("mode", choices=("incremental", "full", "watch", "status", "explain", "consolidation", "catalog"))
    args, rest = parser.parse_known_args()
    if args.mode == "catalog":
        from .input_manifest import InputManifest
        from .inspection import collect
        from .declaration_store import ingest
        options = argparse.ArgumentParser(prog="lean-verify catalog")
        options.add_argument("--out", type=Path, required=True)
        parsed = options.parse_args(rest)
        root = args.root.resolve()
        out = parsed.out.resolve()
        if out.is_relative_to(root) and not out.is_relative_to(root / ".lake"):
            options.error("Place the advisory database outside the project or under .lake")
        manifest = InputManifest.capture(root)
        modules = GenericAdapter(root).project(manifest).qualification_modules()
        rows = collect(root, modules, "catalog", identities=True)
        manifest.validate_current()
        out.parent.mkdir(parents=True, exist_ok=True)
        print(ingest(out, modules, rows, source_key=manifest.source_key, tool_key=manifest.tool_key))
        return
    if args.mode == "consolidation":
        import json
        from .input_manifest import InputManifest
        from .inspection import discover
        options = argparse.ArgumentParser(prog="lean-verify consolidation")
        options.add_argument("--out", type=Path)
        options.add_argument("--propose", action="store_true")
        parsed = options.parse_args(rest)
        root = args.root.resolve()
        manifest = InputManifest.capture(root)
        project = GenericAdapter(root).project(manifest)
        report = discover(root, project.qualification_modules(), propose=parsed.propose)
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
