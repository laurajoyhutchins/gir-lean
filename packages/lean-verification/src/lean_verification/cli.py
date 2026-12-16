#!/usr/bin/env python3
"""Verify a configured Lean package using the shared replay engine."""
import argparse
from pathlib import Path
from .generic_adapter import GenericAdapter
from .replay import main as verify

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("mode", choices=("incremental", "full", "watch", "status", "explain", "consolidation", "catalog", "self-scan", "demand-descent"))
    args, rest = parser.parse_known_args()
    if args.mode == "demand-descent":
        from .demand_descent import run_cli
        return run_cli(args.root, rest, adapter=GenericAdapter(args.root))
    if args.mode == "self-scan":
        import json
        from .inspection import self_scan
        options = argparse.ArgumentParser(prog="lean-verify self-scan")
        options.add_argument("--out", type=Path)
        parsed = options.parse_args(rest)
        output = json.dumps(self_scan(args.root), indent=2) + "\n"
        if parsed.out:
            parsed.out.write_text(output, encoding="utf-8")
        else:
            print(output, end="")
        return
    if args.mode == "catalog":
        from .input_manifest import InputManifest
        from .inspection import collect
        from .declaration_store import ingest, catalog_destination
        options = argparse.ArgumentParser(prog="lean-verify catalog")
        options.add_argument("--out", type=Path, required=True)
        report = options.add_mutually_exclusive_group()
        report.add_argument("--profile", metavar="SNAPSHOT")
        report.add_argument("--identities", metavar="SNAPSHOT")
        report.add_argument("--compare", nargs=2, metavar=("OLD", "NEW"))
        parsed = options.parse_args(rest)
        root = args.root.resolve()
        out = parsed.out.resolve()
        if parsed.profile is not None or parsed.compare is not None or parsed.identities is not None:
            import json
            import sqlite3
            from contextlib import closing
            from .catalog_analysis import profile, compare, dependency_identities
            with closing(sqlite3.connect(out.as_uri() + "?mode=ro", uri=True)) as db:
                db.execute("BEGIN")
                if db.execute("PRAGMA user_version").fetchone()[0] not in {2, 3, 4}:
                    raise ValueError("Catalog reports require expression observations; ingest a new observation first")
                if parsed.identities is not None:
                    result = dependency_identities(db, parsed.identities)
                elif parsed.profile is not None:
                    result = profile(db, parsed.profile)
                else:
                    result = compare(db, *parsed.compare)
                print(json.dumps(result, indent=2))
            return
        out = catalog_destination(root, out)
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
        from .descent import add_arguments, check_arguments, attach_report
        options = argparse.ArgumentParser(prog="lean-verify consolidation")
        options.add_argument("--out", type=Path)
        options.add_argument("--propose", action="store_true")
        options.add_argument("--catalog", type=Path)
        options.add_argument("--snapshot")
        add_arguments(options)
        parsed = options.parse_args(rest)
        check_arguments(options, parsed)
        if (parsed.catalog is None) != (parsed.snapshot is None):
            options.error("--catalog and --snapshot must be supplied together")
        root = args.root.resolve()
        manifest = InputManifest.capture(root)
        adapter = GenericAdapter(root)
        project = adapter.project(manifest)
        modules = project.qualification_modules()
        selection = None
        if parsed.catalog is not None:
            import sqlite3
            from contextlib import closing
            from .catalog_analysis import indexed_selection
            with closing(sqlite3.connect(parsed.catalog.resolve().as_uri() + "?mode=ro", uri=True)) as db:
                db.execute("BEGIN")
                if db.execute("PRAGMA user_version").fetchone()[0] not in {2, 3, 4}:
                    raise ValueError("Indexed discovery requires expression observations; refresh the catalog")
                selection = indexed_selection(db, parsed.snapshot, modules,
                                              source_key=manifest.source_key, tool_key=manifest.tool_key)
        report = discover(root, modules, propose=parsed.propose, selection=selection)
        attach_report(root, project, report, parsed, manifest, evidence_from=adapter.cache)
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
