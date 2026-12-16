#!/usr/bin/env python3
"""Verification entry point shared by CI and local development."""
import argparse
import subprocess
import tempfile
from pathlib import Path
import sys
from girtools import acceptance, boundaries, build, focused, policy, project, replay, fixtures, vendor, inspection, preflight
from lean_verification import axioms


def static():
    preflight.validate_sources(project.Project())
    for name in preflight.STATIC_TESTS:
        preflight.run_test(project.ROOT, name)


def inspector_tests():
    for name in preflight.INSPECTOR_TESTS:
        preflight.run_test(project.ROOT, name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("static", "scope", "targets", "mathlib-roots",
                        "dependency-cache", "fixtures", "replay", "offline",
                        "build", "focused", "incremental", "full", "axioms", "inspector-test", "vendor", "boundaries", "reports", "consolidation", "demand-descent", "watch", "status", "explain", "workspace"))
    args, rest = parser.parse_known_args()
    sys.argv[1:] = rest
    commands = {"scope": policy.main, "targets": focused.main,
                "mathlib-roots": project.main, "dependency-cache": build.check,
                "fixtures": fixtures.main,
                "axioms": axioms.main, "vendor": vendor.main,
                "boundaries": boundaries.main,
                "inspector-test": inspector_tests}
    if args.command in {"watch", "status", "explain"}:
        from girtools import live
        raise SystemExit(live.main(args.command, rest))
    if args.command == "static":
        if rest:
            parser.error("static accepts no arguments")
        static()
    elif args.command == "workspace":
        if rest:
            parser.error("workspace accepts no arguments")
        from girtools.gir_adapter import GIRAdapter
        from girtools.input_manifest import InputManifest
        adapter = GIRAdapter()
        resolved = adapter.project(InputManifest.capture(project.ROOT))
        print(f"Resolved {len(resolved.modules)} Lake modules; targets: "
              + ", ".join(adapter.targets()))
    elif args.command == "demand-descent":
        from lean_verification.demand_descent import run_cli
        from girtools.gir_adapter import GIRAdapter
        run_cli(project.ROOT, rest, adapter=GIRAdapter(), gir=True)
    elif args.command == "consolidation":
        import json
        from lean_verification.inspection import discover
        from lean_verification.descent import add_arguments, check_arguments, attach_report
        from girtools.gir_adapter import GIRAdapter
        from girtools.input_manifest import InputManifest
        options = argparse.ArgumentParser(prog="verify.py consolidation")
        options.add_argument("--out", type=Path)
        options.add_argument("--all-registered", action="store_true")
        options.add_argument("--propose", action="store_true")
        add_arguments(options)
        parsed = options.parse_args(rest)
        check_arguments(options, parsed)
        adapter = GIRAdapter()
        manifest = InputManifest.capture(project.ROOT)
        p = adapter.project(manifest)
        modules = p.qualification_modules()
        selected = [name for name, mod in modules.items()
                    if parsed.all_registered or mod.owner == "GIR"]
        report = discover(project.ROOT, selected, propose=parsed.propose)
        attach_report(project.ROOT, p, report, parsed, manifest, evidence_from=adapter.cache, gir=True)
        output = json.dumps({**inspection.revision_metadata(), **report}, indent=2) + "\n"
        if parsed.out:
            parsed.out.write_text(output, encoding="utf-8")
        else:
            print(output, end="")
    elif args.command == "reports":
        options = argparse.ArgumentParser(prog="verify.py reports")
        options.add_argument("--out", type=Path, required=True)
        options.add_argument("--already-built", action="store_true")
        parsed = options.parse_args(rest)
        output = parsed.out.resolve()
        output.mkdir(parents=True, exist_ok=True)
        p = project.Project()
        # Emit source candidates independently of expensive Lean inspection.
        acceptance.write_pruning_candidates(p, output)
        if not parsed.already_built:
            build.compile_targets(build.standalone_targets(), output / "report-build.log")
        import json
        metadata = inspection.revision_metadata()
        (output / "revision.json").write_text(json.dumps(metadata, indent=2) + "\n")
        # Write the cheaper report first so failed closure exports preserve useful diagnostics.
        header, rows = inspection.statement_inventory(p)
        with (output / "statement-inventory.jsonl").open("w", encoding="utf-8") as stream:
            for row in [header, *rows]:
                stream.write(json.dumps(row, ensure_ascii=False) + "\n")
        inventory = output / "acceptance-closure.tsv"
        inventory.write_text(inspection.acceptance_inventory(p), encoding="utf-8")
        catalog, roots, totals, nodes = acceptance.read_inventory(inventory)
        if len(catalog) < 1000:
            raise ValueError("Incomplete acceptance declaration catalog")
        acceptance.summarize(catalog, roots, totals, nodes, output)
        acceptance.write_pruning_candidates(p, output, catalog, nodes)
    elif args.command in {"incremental", "full", "replay"}:
        # Replay is the explicit fresh source-replay command; full adds
        # standalone package acceptance. All three use the same verifier.
        replay.main(fresh=args.command != "incremental",
                    standalone=args.command == "full")
    elif args.command in {"build", "focused"}:
        options = argparse.ArgumentParser(prog=f"verify.py {args.command}")
        options.add_argument("--log-dir", type=Path)
        if args.command == "focused":
            options.add_argument("--targets-file", type=Path, required=True)
        parsed = options.parse_args(rest)
        with tempfile.TemporaryDirectory(prefix="gir-verification-") as tmp:
            logs = (parsed.log_dir or Path(tmp)).resolve()
            if args.command == "focused":
                targets = parsed.targets_file.read_text().splitlines()
                build.focused_check(targets, logs)
            else:
                build.compile_targets(build.standalone_targets(), logs / "gir-build.log")
    elif args.command == "offline":
        subprocess.run([sys.executable, str(project.ROOT / "scripts/offline_milestone.py"), *rest],
                       check=True)
    else:
        commands[args.command]()


if __name__ == "__main__":
    main()
