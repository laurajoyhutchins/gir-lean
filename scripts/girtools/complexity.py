"""Read-only complexity inventory and lexicographic review policy.

A symbolic upper bound is not a measured runtime. Unknown higher priorities
block lower-priority improvements; this tool never certifies review evidence.
"""
import argparse
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AXES = (
    "algorithm_time", "algorithm_space", "proof_time",
    "proof_space", "written_representation",
)
BASELINE = "0014b7cc7fa2494a7797e7601d33abed5f15b0d6"
SOURCES = {
    "GIR/Contract/Specification.lean": "ecbfc15ad646e4674dab961ea7296e64fb9920d6",
    "GIR/Complexity/Composition/PolyTFinalTheorem.lean": "ddd3a9214c719b9618021febc95198d9c13b55f2",
    "GIR/Complexity/Composition/PolyTContractCounter.lean": "ccc7eaa080cec027056abc115c125f57ac9b78ba",
    "GIR/Complexity/Composition/Acceptance.lean": "93c74269c77c27fc7ef380f326eee3fc4c85e3a6",
    "GIR/Complexity/Composition/PolyTUniformHost.lean": "8e2e5e6968f459802aa92e0105e74e326c901473",
    "GIR/Complexity/Composition/PolyTDFSResources.lean": "dd9abaf99efd68428d98d0bf8e651d124672748d",
    "GIR/Complexity/Composition/PolyTConcreteLeafResources.lean": "2716c22f17a8ec99eb5f68cd42608e4f96834821",
}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True,
                                   stderr=subprocess.DEVNULL).strip()


def report(ref):
    revision = git("rev-parse", "--verify", ref + "^{commit}")
    blobs = {}
    for path, expected in SOURCES.items():
        try:
            actual = git("rev-parse", "--verify", revision + ":" + path)
        except subprocess.CalledProcessError:
            actual = None
        blobs[path] = {"expected": expected, "actual": actual}
    match = all(x["expected"] == x["actual"] for x in blobs.values())
    axes = {axis: {"measurement": None, "status": "unmeasured"} for axis in AXES}
    return {
        "schema": 1, "revision": revision, "priority": list(AXES),
        "domain": "width-at-most-three CNF",
        "source_snapshot": {"baseline": BASELINE, "anchors_match": match,
                            "anchors": blobs},
        "symbolic_bound": {
            "status": "source_snapshot_only" if match else "stale",
            "kernel_qualification": "not_checked_by_this_tool",
            "input": "n = declared variables; L = encoded word length; X = n+L+3",
            "typed_time": "K*X^d*2^(v(n)+h(n))",
            "typed_state_size": "K*X^d*2^h(n)",
            "compiled_time": "a*(K+1)^(c+1)*X^((d+1)*(c+1))*2^(v(n)+(c+1)*h(n))",
            "v": "sparseVisitExponent", "h": "leaf sublinear exponent",
            "constants": None, "compiled_space": None,
            "note": "All formulas describe the baseline source, not tight costs. "
                    "Matching selected anchors does not qualify transitive dependencies.",
        },
        "axes": axes,
    }


def compare(review):
    """Evaluate reviewed relations, not raw timing noise or unproved bounds."""
    if review.get("schema") != 1:
        raise ValueError("unsupported review schema")
    for key in ("base_revision", "candidate_revision", "comparison_scope"):
        if not isinstance(review.get(key), str) or not review[key].strip():
            raise ValueError("missing " + key)
    axes = review.get("axes", {})
    if not isinstance(axes, dict) or set(axes) - set(AXES):
        raise ValueError("invalid axes")
    for axis, item in axes.items():
        if not isinstance(item, dict):
            raise ValueError("invalid review for " + axis)
        relation = item.get("relation")
        if relation not in ("better", "equal", "worse", "unknown"):
            raise ValueError("invalid relation for " + axis)
        if relation != "unknown":
            if item.get("kind") not in ("certified", "measured", "reviewed"):
                raise ValueError("missing evidence kind for " + axis)
            if not isinstance(item.get("evidence"), str) or not item["evidence"].strip():
                raise ValueError("missing evidence for " + axis)
    for axis in AXES:
        item = axes.get(axis, {"relation": "unknown"})
        relation = item["relation"]
        if relation == "equal":
            continue
        return {"decision": {"better": "improvement", "worse": "regression",
                             "unknown": "unresolved"}[relation],
                "decisive_axis": axis, "basis": item,
                "evidence_verified": False}
    return {"decision": "equal", "decisive_axis": None, "evidence_verified": False}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="command", required=True)
    p = subs.add_parser("report")
    p.add_argument("--ref", default="HEAD")
    p = subs.add_parser("compare")
    p.add_argument("review", type=Path)
    args = parser.parse_args(argv)
    try:
        result = (report(args.ref) if args.command == "report" else
                  compare(json.loads(args.review.read_text(encoding="utf-8"))))
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))
    return 0
