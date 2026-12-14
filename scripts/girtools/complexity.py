"""Read-only complexity inventory and lexicographic review policy.

A symbolic upper bound is not a measured runtime. Unknown higher priorities
block lower-priority improvements; this tool never certifies review evidence.
"""
import argparse
import json
import subprocess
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
        "effective_rate": {
            "status": "source_snapshot_only" if match else "stale",
            "normalization": "base-2 exponent per declared variable, n > 0",
            "typed_time": "H(n)/n" if match else None,
            "typed_state_size": "G(n)/n" if match else None,
            "compiled_time": "(H(n)+c*G(n))/n" if match else None,
            "polynomial_input_factor": "excluded; depends separately on L",
            "numeric_compiled_rate": None,
            "reason": "complete exponent witnesses and compiler constants not extracted",
        },
        "axes": axes,
    }


PREPARED_MODULE = "GIR.Complexity.Composition.PolyTPreparedDimensions"
RATE_MODULES = (
    "GIR.Complexity.Composition.PolyTScheduledResource",
    "GIR.Complexity.Parameters.SparsificationSchedule",
    "GIR.Complexity.Composition.PolyTFinalTheorem",
)
RATE_SAMPLES = (1000, 1000000, 1000000000)
PREPARED_PROBE = """import GIR.Complexity.Composition.PolyTPreparedDimensions
import GIR.Complexity.Composition.PolyTScheduledResource
import GIR.Complexity.Parameters.SparsificationSchedule
import GIR.Complexity.Composition.PolyTFinalTheorem
open GIR.Contract.V1
open GIR.Complexity
open GIR.Complexity.PolyTDFS
open GIR.Complexity.PolyTFinalTheorem
open GIR.Complexity.PolyTDenseTraversal
example (E : Nat) :
    preparedTimeBound E ≤ preparedTimeCoefficient*(E+1)^preparedTimeDegree :=
  preparedTimeBound_le E
#eval IO.println s!"GIR_PREPARED_RESOURCE {preparedTimeCoefficient} {preparedTimeDegree} {traversalLayers.length}"
example : Monotone placementSlackExponent := placementSlackExponent_mono
example (L : Nat) :
    BudgetBracket placementSlackExponent L (budgetSearch placementSlackExponent L) ∧
      (budgetSearch placementSlackExponent L).2 = (budgetSearch placementSlackExponent L).1+1 :=
  budgetSearch_spec placementSlackExponent placementSlackExponent_mono L
example (S : Nat) : ∃ N : Nat, ∀ n ≥ N, S ≤ scheduleScale n :=
  scheduleScale_eventually_ge S
example (n : Nat) (h : 2*placementSlackExponent 3 ≤ (n+2).log2) :
    2*placementSlackExponent (scheduleScale n) ≤ (n+2).log2 :=
  scheduleScale_admissible n h
example (C m : Nat) : SublinearExponent (dimensionExponent C m) :=
  dimensionExponent_sublinear C m
example (C m n : Nat) : dimensionExponent C m n =
    m*PolyTHintKeys.keyExponent n + 4*structuralExponent C n := rfl
example (C n : Nat) : structuralExponent C n =
    principal C n + GIR.Geography.schemeSlack (scheduleRate n) (scheduleWidth n) +
      supportExponent C n := rfl
example (H G : Nat → Nat) (h : counterExponentShape H G) :
    ∃ p m b : Nat,
      H = (fun n => sparseVisitExponent n +
        max (PolyTHintKeys.keyExponent n)
          (preparedTimeDegree*dimensionExponent terminalDensityCoefficient m n)) ∧
      G = (fun n => max (p*PolyTHintKeys.keyExponent n)
        (b*dimensionExponent terminalDensityCoefficient m n)) := h
example :
    ∃ (K d a c : Nat) (H G : Nat → Nat),
      SublinearExponent H ∧ SublinearExponent G ∧ counterExponentShape H G ∧
      ∀ F : CNF, width3 F →
        HaltsWithin theMachine (encodeCNF F) (encodeAnswer (cnfCount F))
          (a*(K+1)^(c+1)*(F.n+(encodeCNF F).length+3)^((d+1)*(c+1))*
            2^(H F.n+c*G F.n)) :=
  theMachine_rate_envelope
#eval IO.println s!"GIR_RATE_DENSITY {terminalDensityCoefficient}"
example : SublinearExponent sparseVisitExponent := sparseVisitExponent_sublinear
#eval do
  for n in ([1000, 1000000, 1000000000] : List Nat) do
    IO.println s!"GIR_RATE_COMPONENT {n} {scheduleScale n} {sparseVisitExponent n} {PolyTHintKeys.keyExponent n} {supportWidth n} {principal terminalDensityCoefficient n} {supportExponent terminalDensityCoefficient n}"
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


def parse_rate_density(output):
    rows = [line for line in output.splitlines() if line.startswith("GIR_RATE_DENSITY ")]
    if len(rows) != 1:
        raise ValueError("expected exactly one Lean rate density record")
    match = re.fullmatch(r"GIR_RATE_DENSITY ([0-9]+)", rows[0])
    if not match or int(match[1]) == 0:
        raise ValueError("invalid Lean density coefficient")
    return int(match[1])


def parse_rate_components(output):
    """Exact Lean exponent samples; do not materialize exponential slack."""
    samples = {}
    for line in output.splitlines():
        if not line.startswith("GIR_RATE_COMPONENT "):
            continue
        match = re.fullmatch(
            r"GIR_RATE_COMPONENT ([0-9]+) ([0-9]+) ([0-9]+) ([0-9]+) ([0-9]+) ([0-9]+) ([0-9]+)", line)
        if not match:
            raise ValueError("malformed Lean rate component record")
        n, scale, sparse, keys, support_width, principal, support = map(int, match.groups())
        if n not in RATE_SAMPLES or n in samples or scale < 3:
            raise ValueError("invalid or duplicate Lean rate sample")
        samples[n] = {
            "variables": n, "schedule_scale": scale,
            "sparsification_visit_rate": {"numerator": sparse, "denominator": n},
            "retrieval_key_exponent_rate": {"numerator": keys, "denominator": n},
            "support_width": support_width,
            "principal_rate": {"numerator": principal, "denominator": n},
            "dense_support_rate": {"numerator": support, "denominator": n},
        }
    if set(samples) != set(RATE_SAMPLES):
        raise ValueError("missing Lean rate component samples")
    return [samples[n] for n in RATE_SAMPLES]


# These are reviewed asymptotic upper envelopes of the primitive allowances,
# normalized by n. Sum, max and multiplication by fixed coefficients preserve
# the slowest-decaying upper order. The ranking is not a tight runtime bound.
RATE_ORDERS = {
    "principal": (4, "O(log(s)/s)"),
    "sparsification": (3, "O(1/s)"),
    "placement_slack": (2, "O(n^(-1/2))"),
    "dense_support": (1, "n^(-1+o(1))"),
    "retrieval_keys": (1, "n^(-1+o(1))"),
}


def exponent_order(expr):
    """Propagate a reviewed primitive upper order through a resource expression."""
    if isinstance(expr, str):
        rank, order = RATE_ORDERS[expr]
        return rank, order, {expr}
    op, *children = expr
    if op not in ("sum", "max", "fixed_scale") or not children:
        raise ValueError("unsupported exponent expression")
    if op == "fixed_scale" and len(children) != 1:
        raise ValueError("fixed scaling must have one exponent argument")
    results = [exponent_order(child) for child in children]
    rank = max(item[0] for item in results)
    dominant = [item for item in results if item[0] == rank]
    return rank, dominant[0][1], set().union(*(item[2] for item in dominant))


def effective_rate_profile(samples, density, time_degree):
    dimensions = ("sum", ("fixed_scale", "retrieval_keys"),
                  ("fixed_scale", ("sum", "principal", "placement_slack", "dense_support")))
    prep_space = ("fixed_scale", "retrieval_keys")
    dense = ("fixed_scale", dimensions)
    time = ("sum", "sparsification", ("max", "retrieval_keys", dense))
    space = ("max", prep_space, dense)
    compiled = ("sum", time, ("fixed_scale", space))
    _, order, dominant = exponent_order(compiled)
    return {
        "status": "symbolic_machine_envelope",
        "certificate": "GIR.Complexity.PolyTFinalTheorem.theMachine_rate_envelope",
        "normalization": "base-2 exponent per declared variable, n > 0",
        "polynomial_input_factor": "excluded",
        "sparsification_visit_rate": "sparseVisitExponent(n)/n",
        "physical_dimension_rate": "(m*keyExponent(n)+4*structuralExponent(C,n))/n",
        "structural_rate": "(principal(C,n)+schemeSlack(scheduleRate(n),scheduleWidth(n))+supportExponent(C,n))/n",
        "density_constant": density,
        "prepared_time_degree": time_degree,
        "existential_fixed_coefficients": ["p", "m", "b", "c"],
        "typed_time_rate": "(sparseVisitExponent(n)+max(keyExponent(n),t*dimensionExponent(C,m,n)))/n",
        "typed_state_size_rate": "max(p*keyExponent(n),b*dimensionExponent(C,m,n))/n",
        "compiled_time_rate": "(H(n)+c*G(n))/n",
        "numeric_compiled_time_rate": None,
        "asymptotic_upper_rate": {
            "status": "derived_from_reviewed_primitive_orders",
            "scale": "s = largest admissible scale in [3,log2(n+2)], fallback 3",
            "logarithmic_budget": "2*placementSlackExponent(s) <= log2(n+2)",
            "budget_formula": "4+8*universalK(4*s^5)*(log2(s^5)+1)",
            "retrieval_width": "k=q*m; m=min positive m with (q*(q+1)*(2*k+1))^2*q^m<=4*(q+2)^m; q=4*s^5",
            "selector": "monotone binary search",
            "selector_rounds": "floor(log2(L))+1; L=floor(log2(n+2))",
            "input_size_order": "O((log log n)^(6/5) / (log n)^(1/10))",
            "order": order,
            "dominant_upper_envelope_components": sorted(dominant),
            "not_a_new_kernel_asymptotic_theorem": True,
        },
        "samples": samples,
        "note": "The Lean probe checks the symbolic envelope for the actual chosen machine. "
                "The asymptotic classification is a source-level upper-bound derivation. "
                "Samples are exact component allowances, not timings. "
                "Fixed existential coefficients and the enormous slack are not evaluated.",
    }


def clean_revision():
    if git("status", "--porcelain", "--untracked-files=no"):
        raise ValueError("derive requires a clean tracked checkout")
    return git("rev-parse", "HEAD^{commit}")


def query_prepared(env=None):
    """Evaluate in the supplied replay environment, or the normal Lake environment."""
    with tempfile.TemporaryDirectory(prefix="gir-complexity-") as directory:
        path = Path(directory) / "Profile.lean"
        path.write_text(PREPARED_PROBE, encoding="utf-8")
        command = ["lean", str(path)] if env is not None else ["lake", "env", "lean", str(path)]
        output = subprocess.check_output(command, cwd=ROOT, text=True, env=env)
    return {**parse_prepared_profile(output),
            "rate_samples": parse_rate_components(output),
            "rate_density": parse_rate_density(output)}


def prepared_report(revision, values, qualification):
    return {"schema": 1, "revision": revision,
            "scope": "prepared counter; typed steps, not compiled steps",
            "source": PREPARED_MODULE,
            "certificate": "GIR.Complexity.PolyTDenseTraversal.preparedTimeBound_le",
            "qualification": qualification,
            "input": "E = physical dimension allowance",
            "form": "coefficient*(E+1)^degree",
            **{k: v for k, v in values.items() if k not in ("rate_samples", "rate_density")},
            "effective_rate": effective_rate_profile(values["rate_samples"],
                                                      values["rate_density"], values["degree"]),
            "typed_space": {"status": "existential_witness_not_extracted"},
            "compiled_time": {"status": "not_derived_by_this_query"},
            "compiled_space": {"status": "not_derived_by_this_query"}}


def derive_prepared():
    """Standalone query for local use; CI should use the replay environment."""
    revision = clean_revision()
    subprocess.run(["lake", "build", "+" + PREPARED_MODULE + ":olean",
                    *("+" + module + ":olean" for module in RATE_MODULES)],
                   cwd=ROOT, check=True, stdout=sys.stderr)
    values = query_prepared()
    if clean_revision() != revision:
        raise ValueError("checkout changed during resource derivation")
    return prepared_report(revision, values,
                           "built_and_typechecked_probe; not independent kernel replay")


def replay_prepared(env, revision, keys, fresh_count, reused_count):
    """Consume an already-checked replay environment without a second build."""
    if any(module not in keys for module in (PREPARED_MODULE, *RATE_MODULES)):
        raise ValueError("resource module absent from verified replay catalog")
    if clean_revision() != revision:
        raise ValueError("checkout changed before resource derivation")
    values = query_prepared(env)
    if clean_revision() != revision:
        raise ValueError("checkout changed during resource derivation")
    result = prepared_report(revision, values, "receipt_backed_replay_and_typechecked_probe")
    result["verification"] = {"module_key": keys[PREPARED_MODULE],
                              "fresh_modules": fresh_count,
                              "reused_modules": reused_count}
    result["effective_rate"]["verification"] = {
        "module_keys": {module: keys[module] for module in RATE_MODULES}
    }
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
