#!/usr/bin/env python3
"""Advisory focused comparison of elaboration and compiled kernel checking."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from girtools.project import ROOT, Project
from girtools.input_manifest import InputManifest
from lean_verification.build import check, compile_targets
from lean_verification.compiled import checker_environment, run_checker
from lean_verification.replay import build_timings, inspect_lake_workspace
from lean_verification.replay_cache import artifact_files, file_hash
from lean_verification.resources import effective_cpu_capacity, lean_command


def timed(command, env=None):
    start = time.monotonic()
    result = subprocess.run(command, cwd=ROOT, env=env, check=True,
                            text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    return time.monotonic() - start, result.stdout


def observe_compiler(root, source, destination, compiler_args, baseline, env, *, lake_env=True):
    """Retain Lean's native diagnostics, not a substitute cost model.

    Structured trace export consumes the ordinary trace messages, so the
    profiler and final IR are collected in separate, serial compiler runs.
    Neither run modifies the source or the prepared import artifacts.
    """
    destination = Path(destination).resolve()
    destination.mkdir(parents=True, exist_ok=False)
    baseline_digest = file_hash(baseline)
    profile = destination / "profile.json"
    generated = destination / "module.c"
    if any(a.startswith(("-Dtrace.profiler", "-Dtrace.compiler.ir")) for a in compiler_args):
        raise ValueError("compiler observation requires uninstrumented baseline options")
    measurements = {}
    with tempfile.TemporaryDirectory(prefix="gir-native-observation-") as tmp:
        for mode, options in (
            ("profile", ["-Dtrace.profiler=true", "-Dtrace.profiler.useHeartbeats=false",
                         "-Dtrace.profiler.threshold=10", f"-Dtrace.profiler.output={profile}"]),
            ("ir", ["-Dtrace.compiler.ir.result=true"]),
        ):
            obj = Path(tmp) / mode / "module.olean"
            obj.parent.mkdir()
            log = destination / (mode + ".log")
            outputs = ["-o", str(obj)]
            if mode == "ir":
                outputs += ["-c", str(generated)]
            command = lean_command(*compiler_args, *options, *outputs, str(source),
                                   threads=1, lake_env=lake_env)
            start = time.monotonic()
            with log.open("x", encoding="utf-8") as stream:
                subprocess.run(command, cwd=root, env=env, check=True,
                               stdout=stream, stderr=subprocess.STDOUT)
            measurements[mode] = {
                "seconds": round(time.monotonic() - start, 6),
                "primary_bytes_match": file_hash(obj) == baseline_digest,
                "log": log.name, "log_sha256": file_hash(log),
            }
    native = json.loads(profile.read_text(encoding="utf-8"))
    if not isinstance(native.get("meta"), dict) or not isinstance(native.get("threads"), list):
        raise ValueError("invalid native profiler export")
    if file_hash(baseline) != baseline_digest:
        raise RuntimeError("baseline object changed during compiler observation")
    return {"acceptance_evidence": False, "profile": profile.name,
            "profile_sha256": file_hash(profile), "profile_clock": "elapsed-time",
            "profile_threshold_ms": 10, "generated_c": generated.name,
            "generated_c_sha256": file_hash(generated), "passes": measurements}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--observe-compiler", action="store_true",
                        help="retain native structured profiler data, final compiler IR and generated C")
    parser.add_argument("modules", nargs="+")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    manifest = InputManifest.capture(ROOT)
    project = Project(manifest=manifest)
    modules = project.qualification_modules()
    names = sorted(set(args.modules))
    if set(names) - modules.keys() or len(names) != len(args.modules):
        parser.error("select distinct registered local module names")
    check(ROOT)
    log = out / "focused-build.log"
    compile_targets(["+" + name + ":olean" for name in names], log, ROOT)
    manifest.validate_current()
    check(ROOT)
    timings = build_timings(log)
    workspace = out / "workspace.json"
    inspect_lake_workspace(ROOT, modules, workspace)
    configuration = json.loads(workspace.read_text())["modules"]
    local = ROOT / ".lake/build/lib/lean"
    sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    helper = Path(__file__).resolve().parents[1] / "packages/lean-verification/src/lean_verification/lean/CompiledCoverage.lean"
    env = dict(os.environ, LEAN_NUM_THREADS=str(effective_cpu_capacity()))
    checker_env = checker_environment(env)
    report = {"kind": "advisory-focused-compiled-benchmark",
              "checker_threads": int(checker_env["LEAN_NUM_THREADS"]),
              "acceptance_evidence": False, "source_key": manifest.source_key,
              "tool_key": manifest.tool_key, "build_log_sha256": file_hash(log),
              "modules": {}, "limitations": [
                  "Uses already prepared import artifacts, not independent source replay.",
                  "Kernel checking and source elaboration have different coverage.",
                  "Neither timings nor matching bytes establish qualification.",
              ]}
    destination = out / "focused-compiled-benchmark.json"
    for name in names:
        module = modules[name]
        stem = name.replace(".", "/")
        artifact = local / (stem + ".olean")
        setup = ROOT / ".lake/build/ir" / (stem + ".setup.json")
        candidates = configuration[name]["lake_candidates"]
        if len(candidates) != 1:
            raise ValueError("ambiguous or absent Lake module: " + name)
        cfg = candidates[0]
        before = {str(p): file_hash(p) for p in artifact_files(local, name)}
        if str(artifact) not in before or not setup.is_file():
            raise ValueError("missing compiled module or setup: " + name)
        setup_digest = file_hash(setup)
        compiler_args = [*cfg["weak_lean_args"], *cfg["lean_args"], "--setup", str(setup)]
        with tempfile.TemporaryDirectory(prefix="gir-compiled-benchmark-") as tmp:
            target = Path(tmp) / (stem + ".olean")
            target.parent.mkdir(parents=True)
            source_seconds, _ = timed(lean_command(
                *compiler_args, "-o", str(target), str(module.path),
                threads=1, lake_env=True), env)
            coverage = Path(tmp) / "coverage.json"
            coverage_seconds, _ = timed(lean_command(
                "--run", str(helper), str(coverage), str(artifact),
                threads=1, lake_env=True), env)
            row, = json.loads(coverage.read_text())
            kernel_seconds, stdout = run_checker(
                ["lake", "env", str(sysroot / "bin/leanchecker"), "--verbose", name],
                cwd=ROOT, env=checker_env)
            observed = [line.removeprefix("replaying ").strip()
                        for line in stdout.splitlines() if line.startswith("replaying ")]
            if observed != [name]:
                raise ValueError("unexpected native checker module inventory: " + repr(observed))
            result = {"lake_reported_build_seconds": timings.get(name),
                      "source_elaboration_seconds": round(source_seconds, 6),
                      "native_kernel_seconds": round(kernel_seconds, 6),
                      "coverage_inventory_seconds": round(coverage_seconds, 6),
                      "eligible_declarations": len(row["eligible"]),
                      "excluded_declarations": row["skipped"],
                      "primary_bytes_match": file_hash(target) == before[str(artifact)],
                      "setup_sha256": setup_digest, "artifact_sha256": before[str(artifact)]}
            if args.observe_compiler:
                diagnostic_dir = out / "compiler-observations" / stem
                result["compiler_observation"] = observe_compiler(
                    ROOT, module.path, diagnostic_dir, compiler_args, target, env)
                result["compiler_observation"]["directory"] = diagnostic_dir.relative_to(out).as_posix()
        if before != {str(p): file_hash(p) for p in artifact_files(local, name)} or file_hash(setup) != setup_digest:
            raise RuntimeError("build artifacts changed during benchmark: " + name)
        manifest.validate_current()
        report["modules"][name] = result
        destination.write_text(json.dumps(report, indent=2) + "\n")
        print(name + ": " + json.dumps(result, sort_keys=True), flush=True)
    check(ROOT)


if __name__ == "__main__":
    main()
