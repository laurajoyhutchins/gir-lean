#!/usr/bin/env python3
"""Verification entry point shared by CI and local development."""
import argparse
import subprocess
import os
import tempfile
from pathlib import Path
import sys
from girtools import acceptance, axioms, boundaries, build, focused, policy, project, replay, fixtures, vendor, inspection


def static():
    vendor.main()
    deps, _ = boundaries.validate()
    print(f"Validated dependency boundaries for {len(deps)} modules")
    for name in ("test_config.py", "test_config_snapshot.py", "test_toolchain.py", "test_metadata.py", "test_resources.py", "test_telemetry.py", "test_telemetry_archive.py", "test_project.py", "test_replay.py", "test_focused_targets.py", "test_acceptance_closure.py", "test_lean_quality.py"):
        subprocess.run([sys.executable, str(project.ROOT / "scripts" / name)], check=True)


def inspector_tests():
    for name in ("test_declaration_closure.py", "test_statement_inventory.py", "test_complexity_profile.py"):
        subprocess.run([sys.executable, str(project.ROOT / "scripts" / name)], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("static", "scope", "targets", "mathlib-roots",
                        "dependency-cache", "fixtures", "replay", "offline",
                        "build", "focused", "incremental", "full", "axioms", "inspector-test", "vendor", "boundaries", "reports"))
    args, rest = parser.parse_known_args()
    sys.argv[1:] = rest
    commands = {"scope": policy.main, "targets": focused.main,
                "mathlib-roots": project.main, "dependency-cache": build.check,
                "fixtures": fixtures.main, "replay": replay.main,
                "axioms": axioms.main, "vendor": vendor.main,
                "boundaries": boundaries.main,
                "inspector-test": inspector_tests}
    if args.command == "static":
        if rest:
            parser.error("static accepts no arguments")
        static()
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
        from contextlib import redirect_stdout
        import json
        metadata = inspection.revision_metadata()
        (output / "revision.json").write_text(json.dumps(metadata, indent=2) + "\n")
        # Write the cheaper report first so failed closure exports preserve useful diagnostics.
        with (output / "statement-inventory.jsonl").open("w", encoding="utf-8") as stream:
            with redirect_stdout(stream):
                inspection.statement_inventory(p)
        inventory = output / "acceptance-closure.tsv"
        inventory.write_text(inspection.acceptance_inventory(p), encoding="utf-8")
        catalog, roots, totals, nodes = acceptance.read_inventory(inventory)
        if len(catalog) < 1000:
            raise ValueError("Incomplete acceptance declaration catalog")
        acceptance.summarize(catalog, roots, totals, nodes, output)
        acceptance.write_pruning_candidates(p, output, catalog, nodes)
    elif args.command == "incremental":
        static()
        inspector_tests()
        replay.main(default_cache=project.ROOT / ".lake/gir-replay-cache",
                    incremental=os.environ.get("GITHUB_ACTIONS") == "true")
    elif args.command in {"build", "focused", "full"}:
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
                if args.command == "full":
                    static()
                    inspector_tests()
                build.compile_targets(build.standalone_targets(), logs / "gir-build.log")
                if args.command == "full":
                    subprocess.run([sys.executable, "blueprint/checks/check_declarations.py"],
                                   cwd=project.ROOT, check=True)
                    os.environ["GIR_BUILD_LOG"] = str(logs / "gir-build.log")
                    build.run_logged([sys.executable, str(project.ROOT / "scripts/verify.py"), "replay"],
                                     logs / "gir-replay.log")
                    axioms.validate([logs / "gir-build.log", logs / "gir-replay.log"])
    elif args.command == "offline":
        subprocess.run([sys.executable, str(project.ROOT / "scripts/offline_milestone.py"), *rest],
                       check=True)
    else:
        commands[args.command]()


if __name__ == "__main__":
    main()
