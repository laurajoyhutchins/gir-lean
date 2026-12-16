"""Local, workload-specific runtime observations for checked source rewrites.

These are empirical measurements of the pinned Lean --run process (including
startup), not a certified algorithmic time bound or native AOT benchmark.
"""
import hashlib
import os
from pathlib import Path, PurePosixPath
import re
import statistics
import subprocess
import tempfile
import time

from .inspection import NAME
from .resources import lean_command

METRIC = "lean-run-wall-ns"
PAIRS = 5
MIN_PAIR_GAIN_PERCENT = 5
MIN_MEDIAN_GAIN_PERCENT = 10
MIN_MEDIAN_GAIN_NS = 50_000_000


def validate_spec(spec):
    if (not isinstance(spec, dict) or set(spec) != {"path", "sha256", "module"}
            or not all(isinstance(v, str) for v in spec.values())
            or not NAME.fullmatch(spec["module"])
            or not re.fullmatch(r"[0-9a-f]{64}", spec["sha256"])):
        raise ValueError("invalid benchmark identity")
    path = PurePosixPath(spec["path"])
    if (path.is_absolute() or path.as_posix() != spec["path"]
            or ".." in path.parts or path.suffix != ".lean"):
        raise ValueError("benchmark must be a tracked relative Lean source")
    return spec


def _source(root, manifest, spec):
    validate_spec(spec)
    path = root / spec["path"]
    if (path.resolve() != path or not path.is_file()
            or spec["path"] not in manifest.tracked
            or manifest.files.get(spec["path"]) != spec["sha256"]):
        raise ValueError("benchmark not bound to captured tracked inputs")
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != spec["sha256"]:
        raise ValueError("benchmark source changed")
    return data


def make_spec(root, manifest, path):
    from .project import parse_headers
    path = (root / path).absolute()
    if not path.is_relative_to(root) or path.resolve() != path:
        raise ValueError("benchmark outside checkout or redirected")
    name = path.relative_to(root).as_posix()
    if name not in manifest.tracked or name not in manifest.files:
        raise ValueError("benchmark must be a captured tracked Lean source")
    spec = {"path": name, "sha256": manifest.files[name], "module": "Placeholder"}
    data = _source(root, manifest, spec)
    imports = parse_headers({name: data.decode("utf-8")}, root=root)[name]
    if len(imports) != 1:
        raise ValueError("benchmark must import exactly the rewritten module")
    spec["module"] = imports[0]
    return validate_spec(spec)


def _run(root, env, source):
    start = time.perf_counter_ns()
    result = subprocess.run(lean_command("--root=" + str(source.parent),
                                         "-DwarningAsError=true", "--run", str(source), threads=1),
                            cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=120, check=True)
    elapsed = time.perf_counter_ns() - start
    if result.stderr or not result.stdout or len(result.stdout) > 1024 * 1024:
        raise ValueError("benchmark must emit a bounded, nonempty deterministic result on stdout only")
    return elapsed, hashlib.sha256(result.stdout).hexdigest()


def compare(root, manifest, spec, env, before, after, baseline_key, candidate_key):
    """Use the retained original object and actual qualified candidate object.

    Both variants share the candidate's unchanged dependency search path.
    The harness imports only the target module, never downstream objects.
    """
    from .project import parse_headers
    if os.getenv("GITHUB_ACTIONS") == "true":
        raise ValueError("runtime descent is local-only")
    data = _source(root, manifest, spec)
    if parse_headers({spec["path"]: data.decode("utf-8")}, root=root)[spec["path"]] != (spec["module"],):
        raise ValueError("benchmark import scope changed")
    environments = [dict(env, LEAN_PATH=os.pathsep.join([str(path), env.get("LEAN_PATH", "")]))
                    for path in (before, after)]
    times = [[], []]
    outputs = set()
    with tempfile.TemporaryDirectory(prefix="lean-runtime-benchmark-") as directory:
        source = Path(directory) / "Workload.lean"
        source.write_bytes(data)
        # One warmup per variant, then AB/BA pairs; compare all result digests.
        for index in range(-1, PAIRS):
            for variant in ((0, 1) if index % 2 == 0 else (1, 0)):
                elapsed, checksum = _run(root, environments[variant], source)
                outputs.add(checksum)
                if len(outputs) != 1:
                    raise ValueError("benchmark output differs between runs")
                if index >= 0:
                    times[variant].append(elapsed)
    if _source(root, manifest, spec) != data:
        raise ValueError("benchmark source changed during measurement")
    return {"metric": METRIC, "benchmark": spec, "baselineModuleKey": baseline_key,
            "candidateModuleKey": candidate_key, "beforeNs": times[0], "afterNs": times[1],
            "outputSha256": outputs.pop()}


def improves(report, spec, baseline_key, candidate_key):
    """Recompute the acceptance criterion from the paired raw samples."""
    if (not isinstance(report, dict) or set(report) != {"metric", "benchmark", "baselineModuleKey",
            "candidateModuleKey", "beforeNs", "afterNs", "outputSha256"}
            or report["metric"] != METRIC or report["benchmark"] != validate_spec(spec)
            or report["baselineModuleKey"] != baseline_key or report["candidateModuleKey"] != candidate_key
            or not isinstance(report["outputSha256"], str)
            or not re.fullmatch(r"[0-9a-f]{64}", report["outputSha256"])):
        raise ValueError("missing or invalid qualified runtime comparison")
    old, new = report["beforeNs"], report["afterNs"]
    if any(not isinstance(xs, list) or len(xs) != PAIRS or
           any(type(n) is not int or n <= 0 for n in xs) for xs in (old, new)):
        raise ValueError("invalid paired runtime samples")
    a, b = statistics.median(old), statistics.median(new)
    return (all(y * 100 <= x * (100 - MIN_PAIR_GAIN_PERCENT) for x, y in zip(old, new))
            and b * 100 <= a * (100 - MIN_MEDIAN_GAIN_PERCENT)
            and a - b >= MIN_MEDIAN_GAIN_NS)
