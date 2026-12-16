"""Optional structural observations from the ordinary replay compiler.

No re-elaboration, alternate compiler, or inference of synchronous heartbeats.
Unmeasured cache hits stay unmeasured. Reports are not qualification evidence.
"""
import json
import os
from pathlib import Path
import subprocess
import sys

SOURCE = Path(__file__).resolve().parent / "lean/StructuralScore.lean"
METRIC = "selector-normalized-v2"
FIELDS = {"tokens", "parser_tokens", "projection_dots", "extra_path_units",
          "internal_nodes", "synthetic", "missing", "commands"}
ENV = "LEAN_VERIFICATION_STRUCTURAL_DIR"


def prepare(directory, sysroot, env):
    """Build the read-only module-linter plugin once using the pinned toolchain."""
    if not sys.platform.startswith("linux"):
        raise ValueError("structural compilation observation currently requires Linux")
    directory = Path(directory).resolve()
    directory.mkdir()
    source = directory / SOURCE.name
    source.write_bytes(SOURCE.read_bytes())
    binary = Path(sysroot) / "bin"
    build_env = dict(env)
    build_env.pop(ENV, None)
    subprocess.run([str(binary / "lean"), "-c", "StructuralScore.c", source.name],
                   cwd=directory, env=build_env, check=True)
    plugin = directory / "libStructuralScore.so"
    subprocess.run([str(binary / "leanc"), "-DLEAN_EXPORTING", "-shared", "-O2",
                    "-o", str(plugin), "StructuralScore.c"],
                   cwd=directory, env=build_env, check=True)
    reports = directory / "reports"
    reports.mkdir()
    return ("--plugin=" + str(plugin),), reports


def collect(reports, order, fresh, keys, graph, external_environment):
    """Require exactly one observation per fresh module, never count a hit as zero."""
    fresh = set(fresh)
    if not fresh <= set(order):
        raise ValueError("unknown measured module")
    rows = {}
    for name in order:
        if name not in fresh:
            rows[name] = {"status": "reused-unmeasured", "module_key": keys[name]}
            continue
        if not name or "/" in name or "\\" in name:
            raise ValueError("invalid module name")
        row = json.loads((reports / (name + ".json")).read_text(encoding="utf-8"))
        score = row["score"]
        if (set(row) != {"module", "normalization", "score", "imports", "isModule"}
                or row["module"] != name or row["normalization"] != METRIC
                or type(row["isModule"]) is not bool or not isinstance(row["imports"], list)
                or set(score) != FIELDS
                or any(type(n) is not int or n < 0 for n in score.values())
                or score["tokens"] != score["parser_tokens"] + score["extra_path_units"] - score["projection_dots"]):
            raise ValueError("invalid structural observation: " + name)
        rows[name] = {**row, "status": "measured", "module_key": keys[name],
                      "dependency_keys": {d: keys[d] for d in graph[name]}}
    if reports is not None and {p.name for p in reports.iterdir()} != {n + ".json" for n in fresh}:
        raise ValueError("unexpected structural measurement inventory")
    return {"kind": "advisory-compilation-structural-score", "acceptance_evidence": False,
            "normalization": METRIC, "vocabulary": "imported-constants-at-module-end",
            "external_environment": external_environment,
            "heartbeats": "unmeasured",
            "complete": fresh == set(order), "modules": rows,
            "measured_totals": {field: sum(row["score"][field] for row in rows.values()
                                          if row["status"] == "measured")
                                for field in sorted(FIELDS)}}
