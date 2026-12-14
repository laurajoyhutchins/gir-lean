"""Read-only complexity inventory and lexicographic review policy.

A symbolic upper bound is not a measured runtime. Unknown higher priorities
block lower-priority improvements; this tool never certifies review evidence.
"""
import argparse
import json
import subprocess
from lean_verification.resources import lean_command, lake_command
import re
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AXES = (
    "algorithm_time", "algorithm_space", "proof_time",
    "proof_space", "written_representation",
)
BASELINE = "16348c8ff15d814e56f3bfddd6f55828e8eb159a"
SOURCES = {
    "GIR/Contract/Specification.lean": "ecbfc15ad646e4674dab961ea7296e64fb9920d6",
    "GIR/Complexity/Composition/PolyTFinalTheorem.lean": "7b43a8278e887a760b5a3b53050472230067d857",
    "GIR/Complexity/Composition/PolyTContractCounter.lean": "ccc7eaa080cec027056abc115c125f57ac9b78ba",
    "GIR/Complexity/Composition/Acceptance.lean": "93c74269c77c27fc7ef380f326eee3fc4c85e3a6",
    "GIR/Complexity/Composition/PolyTUniformHost.lean": "8e2e5e6968f459802aa92e0105e74e326c901473",
    "GIR/Complexity/Composition/PolyTDFSResources.lean": "239982c6aee682f69d4382899278ba412923160b",
    "GIR/Complexity/Composition/PolyTConcreteLeafResources.lean": "2d812c83759488b11c01f311def3bd7c19b54cc6",
    "GIR/Complexity/Composition/ConstructiveHost.lean": "59784363f5ab5e8fe6cdf8d02b54bc557d9748f2",
    "GIR/Complexity/Composition/CompiledStackSpace.lean": "7639d25af47fff3825db1ab2d6fe38e3f933c5fe",
    "GIR/Complexity/Composition/PolyTWitness.lean": "17c6fd17f5d9e644e27b77157a6c5f5314d4f3ee"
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
            "typed_time": "K*X^d*2^H(n)" if match else None,
            "typed_state_size": "K*X^d*2^G(n)" if match else None,
            "compiled_time": "a*(K+1)^(c+1)*X^((d+1)*(c+1))*2^(H(n)+c*G(n))" if match else None,
            "compiled_space": "k*(L+P*T_compiled)" if match else None,
            "space_kind": "time_derived_stack_cells" if match else None,
            "independent_compiled_space": None,
            "constants": None,
            "witness_status": "concrete_GIR_witness_required",
            "phase_profile_declaration": "GIR.Complexity.ConstructiveHost.Witness.polynomialProfile" if match else None,
            "space_profile_declaration": "GIR.Complexity.CompiledStackSpace.profile" if match else None,
            "note": "All formulas describe the baseline source, not tight costs. "
                    "Matching selected anchors does not qualify transitive dependencies.",
        },
        "axes": axes,
    }


PREPARED_MODULE = "GIR.Complexity.Composition.PolyTPreparedDimensions"
PREPARED_PROBE = """import GIR.Complexity.Composition.PolyTPreparedDimensions
open GIR.Complexity.PolyTDenseTraversal
example (E : Nat) :
    preparedTimeBound E ≤ preparedTimeCoefficient*(E+1)^preparedTimeDegree :=
  preparedTimeBound_le E
#eval IO.println s!"GIR_PREPARED_RESOURCE {preparedTimeCoefficient} {preparedTimeDegree} {traversalLayers.length}"
"""


def parse_prepared_profile(output):
    rows = [line for line in output.splitlines()
            if line.startswith("GIR_PREPARED_RESOURCE ")]
    if len(rows) != 1:
        raise ValueError("expected exactly one Lean prepared resource record")
    match = re.fullmatch(r"GIR_PREPARED_RESOURCE ([0-9]+) ([0-9]+) ([0-9]+)", rows[0])
    if not match:
        raise ValueError("malformed Lean prepared resource record")
    coefficient, degree, layers = map(int, match.groups())
    return {"coefficient": coefficient, "degree": degree, "cursor_layers": layers}


def clean_revision():
    if git("status", "--porcelain", "--untracked-files=no"):
        raise ValueError("derive requires a clean tracked checkout")
    return git("rev-parse", "HEAD^{commit}")


def query_prepared(env=None):
    """Evaluate in the supplied replay environment, or the normal Lake environment."""
    with tempfile.TemporaryDirectory(prefix="gir-complexity-") as directory:
        path = Path(directory) / "Profile.lean"
        path.write_text(PREPARED_PROBE, encoding="utf-8")
        command = lean_command(str(path), lake_env=env is None)
        if env is not None:
            from lean_verification.replay_cache import run_command
            output = run_command(command, cwd=ROOT, env=env)
        else:
            output = subprocess.check_output(command, cwd=ROOT, text=True, env=env)
    return parse_prepared_profile(output)


def prepared_report(revision, values, qualification):
    return {"schema": 1, "revision": revision,
            "scope": "prepared counter; typed steps, not compiled steps",
            "source": PREPARED_MODULE,
            "certificate": "GIR.Complexity.PolyTDenseTraversal.preparedTimeBound_le",
            "qualification": qualification,
            "input": "E = physical dimension allowance",
            "form": "coefficient*(E+1)^degree", **values,
            "typed_space": {"status": "existential_witness_not_extracted"},
            "compiled_time": {"status": "not_derived_by_this_query"},
            "compiled_space": {"status": "not_derived_by_this_query"}}


def derive_prepared():
    """Standalone query for local use; CI should use the replay environment."""
    revision = clean_revision()
    subprocess.run(lake_command("build", "+" + PREPARED_MODULE + ":olean"),
                   cwd=ROOT, check=True, stdout=sys.stderr)
    values = query_prepared()
    if clean_revision() != revision:
        raise ValueError("checkout changed during resource derivation")
    return prepared_report(revision, values,
                           "built_and_typechecked_probe; not independent kernel replay")


def replay_prepared(env, revision, keys, fresh_count, reused_count, obligations=None):
    """Consume an already-checked replay environment without a second build."""
    if PREPARED_MODULE not in keys:
        raise ValueError("prepared module absent from verified replay catalog")
    if clean_revision() != revision:
        raise ValueError("checkout changed before resource derivation")
    if obligations is None:
        values = query_prepared(env)
        qualification = "receipt_backed_replay_and_typechecked_probe"
    else:
        # Cache only the probe output, not a report bearing an old revision.
        # The obligation identity binds the exact checked object closure and
        # its module keys (including driver and toolchain context).
        def probe():
            v = query_prepared(env)
            return f"GIR_PREPARED_RESOURCE {v['coefficient']} {v['degree']} {v['cursor_layers']}"
        output = obligations.run("prepared-complexity", [PREPARED_MODULE], probe)
        values = parse_prepared_profile(output)
        qualification = ("receipt_backed_replay_and_typechecked_probe"
                         if obligations.results["prepared-complexity"] == "fresh"
                         else "receipt_backed_replay_and_exact_probe_evidence")
    if clean_revision() != revision:
        raise ValueError("checkout changed during resource derivation")
    result = prepared_report(revision, values, qualification)
    result["verification"] = {"module_key": keys[PREPARED_MODULE],
                              "fresh_modules": fresh_count,
                              "reused_modules": reused_count}
    return result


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
    subs.add_parser("derive", help="Build and query current Lean resource data")
    p = subs.add_parser("compare")
    p.add_argument("review", type=Path)
    args = parser.parse_args(argv)
    try:
        if args.command == "derive":
            result = derive_prepared()
        elif args.command == "report":
            result = report(args.ref)
        else:
            result = compare(json.loads(args.review.read_text(encoding="utf-8")))
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))
    return 0
