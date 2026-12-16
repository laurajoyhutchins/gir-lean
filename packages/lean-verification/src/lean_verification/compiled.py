"""Cold compilation provenance and independent diagnostic artifact rechecking."""
import json
import os
import signal
from pathlib import Path
import subprocess
import tempfile
import time

from .replay_cache import artifact_files, file_hash
from .resources import effective_cpu_capacity


def checker_environment(env=None):
    """Conservative native replay concurrency, independently of source replay."""
    env = dict(os.environ if env is None else env)
    # The pinned native checker schedules modules with IO.asTask. A serial
    # default isolates the intermittent multithreaded crash observed in CI.
    # Parallel experiments must opt in explicitly and respect the CPU budget.
    threads = int(env.get("LEAN_VERIFICATION_CHECKER_THREADS", "1"))
    if not 1 <= threads <= effective_cpu_capacity(environ=env):
        raise ValueError("native checker thread request exceeds effective CPU capacity")
    env["LEAN_NUM_THREADS"] = str(threads)
    return env


def run_checker(command, *, cwd, env):
    """Keep the failed native process's diagnostic, without retrying or accepting it."""
    env = checker_environment(env)
    started = time.monotonic()
    result = subprocess.run(command, cwd=cwd, env=env, check=False, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            errors="replace")
    elapsed = time.monotonic() - started
    if result.returncode:
        if result.returncode < 0:
            reason = signal.Signals(-result.returncode).name
        else:
            reason = f"exit {result.returncode}"
        raise RuntimeError(
            f"native checker failed ({reason}, threads={env['LEAN_NUM_THREADS']}, "
            f"command={command!r}):\n{result.stdout[-16000:]}"
        )
    return elapsed, result.stdout



def inventory(root, modules):
    root = Path(root).resolve()
    expected = {name.replace(".", "/") + ".olean" for name in modules}
    observed = {p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
    if observed != expected:
        raise ValueError(f"compiled module inventory mismatch: missing={sorted(expected - observed)}, "
                         f"extra={sorted(observed - expected)}")
    files = {}
    for name in sorted(modules):
        for path in artifact_files(root, name):
            if path.is_symlink() or path.resolve() != path:
                raise ValueError("redirected compiled artifact: " + str(path))
            files[path.relative_to(root).as_posix()] = file_hash(path)
    if not expected <= files.keys():
        raise ValueError("missing primary compiled artifact")
    return files


def capture_build(root, modules, manifest, log, built):
    """Capture the output of an observed cold, cache-disabled Lake invocation.

    This is transaction evidence, not a portable proof or a trust assertion
    about Lake itself. The caller must establish the cold precondition.
    """
    manifest.validate_current()
    missing = sorted(set(modules) - set(built))
    if missing:
        raise ValueError("cold Lake build did not report compiling: " + ", ".join(missing))
    return {"source_key": manifest.source_key, "tool_key": manifest.tool_key,
            "build_log_sha256": file_hash(log),
            "artifacts": inventory(root, modules)}


def capture_compilation(root, modules, manifest, log, built):
    """Observed compilation evidence under the pinned Lake/Lean trust model.

    Cold local outputs, no remote local-object cache, and a trusted workspace
    are preconditions enforced by the caller. The actual generated setup
    files must match the resolved module names and options.
    """
    root = Path(root)
    if root.resolve() != root or not root.is_dir():
        raise ValueError("redirected local compilation directory")
    objects = root / "lib/lean"
    if objects.resolve() != objects:
        raise ValueError("redirected local compilation objects")
    observed = {}
    for path in root.rglob("*.setup.json"):
        if path.is_symlink() or path.resolve() != path:
            raise ValueError("redirected Lake module setup")
        data = json.loads(path.read_text())
        name = data.get("name")
        if name not in modules or name in observed:
            raise ValueError("unexpected or duplicate Lake module setup: " + str(name))
        options = sorted("-D" + key + "=" + json.dumps(value, ensure_ascii=False)
                         for key, value in data["options"].items())
        if options != sorted(modules[name].options):
            raise ValueError("actual Lake setup options differ: " + name)
        observed[name] = {"path": path.relative_to(root).as_posix(), "sha256": file_hash(path)}
    if observed.keys() != modules.keys():
        raise ValueError("incomplete Lake module setup coverage")
    evidence = capture_build(objects, modules, manifest, log, built)
    evidence["setups"] = observed
    return evidence


def recheck(root, local_objects, modules, checked_paths, sysroot, *, validate_inputs,
            build_provenance=None, manifest=None):
    """Check an exact local inventory with the pinned native kernel checker.

    The caller must already have validated external artifacts and search order.
    This diagnostic cannot establish source-to-artifact correspondence and
    does not produce an acceptance receipt, even when every check succeeds.
    """
    started = time.monotonic()
    root, local_objects, sysroot = map(lambda p: Path(p).resolve(),
                                       (root, local_objects, sysroot))
    names = sorted(set(modules))
    if not names or len(names) != len(modules):
        raise ValueError("empty or duplicate compiled module selection")
    validate_inputs()
    before = inventory(local_objects, names)
    if build_provenance is not None:
        if manifest is None or (manifest.source_key, manifest.tool_key) != (
                build_provenance["source_key"], build_provenance["tool_key"]):
            raise RuntimeError("verification inputs differ from cold build transaction")
        manifest.validate_current()
        if before != build_provenance["artifacts"]:
            raise RuntimeError("compiled artifacts differ from cold build transaction")
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(local_objects), *map(str, checked_paths)])
    env.pop("LEAN_SRC_PATH", None)
    # Native checker uses the runtime task manager, rather than lean -j.
    env["LEAN_NUM_THREADS"] = str(effective_cpu_capacity())
    helper = Path(__file__).resolve().parent / "lean/CompiledCoverage.lean"
    lean = str(sysroot / "bin/lean")
    checker = str(sysroot / "bin/leanchecker")
    artifacts = [str(local_objects / (name.replace(".", "/") + ".olean")) for name in names]
    with tempfile.TemporaryDirectory(prefix="lean-compiled-check-") as tmp:
        coverage_file = Path(tmp) / "coverage.json"
        subprocess.run([lean, "--run", str(helper), str(coverage_file), *artifacts],
                       cwd=root, env=env, check=True)
        coverage = json.loads(coverage_file.read_text())
    if [row["file"] for row in coverage] != artifacts:
        raise ValueError("compiled declaration coverage inventory mismatch")
    skipped = [item["name"] for row in coverage for item in row["skipped"]]
    if skipped:
        raise ValueError("native kernel replay excludes declarations: " + ", ".join(skipped))
    # A top-level prefix reduces the native checker's repeated path scans.
    # Its observed module set must still be exactly the requested inventory.
    prefixes = sorted({name.split(".")[0] for name in names})
    checker_env = checker_environment(env)
    check_seconds, stdout = run_checker([checker, "--verbose", *prefixes],
                                        cwd=root, env=checker_env)
    checked = [line.removeprefix("replaying ").strip()
               for line in stdout.splitlines() if line.startswith("replaying ")]
    if sorted(checked) != names:
        raise ValueError("native kernel checker reported a different module inventory")
    if inventory(local_objects, names) != before:
        raise RuntimeError("compiled artifacts changed during kernel recheck")
    validate_inputs()
    return {
        "kind": "advisory-compiled-kernel-recheck",
        "modules": names,
        "artifacts": before,
        "declaration_coverage": coverage,
        "eligible_declarations": sum(len(row["eligible"]) for row in coverage),
        "kernel_check_wall_seconds": round(check_seconds, 6),
        "checker_threads": int(checker_env["LEAN_NUM_THREADS"]),
        "total_wall_seconds": round(time.monotonic() - started, 6),
        "acceptance_evidence": False,
        "cold_build_transaction": build_provenance,
        "limitations": [
            "Does not independently establish source-to-artifact correspondence.",
            "Does not replace axiom policy or executable semantic checks.",
            "Kernel replay may omit duplicate theorems under its own replay rules.",
        ],
    }
