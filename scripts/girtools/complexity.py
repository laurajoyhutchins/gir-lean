"""Read-only complexity inventory and lexicographic review policy.

A symbolic upper bound is not a measured runtime. Unknown higher priorities
block lower-priority improvements; this tool never certifies review evidence.
"""
import argparse
import subprocess
from lean_verification.resources import lean_command, lake_command
import re
import sys
import tempfile
from pathlib import Path
from lean_verification.certificates import certificate as envelope, valid_shape, decode_json, json_bytes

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
    return envelope("resource-inventory", {"revision": revision,
        "domain": "width-at-most-three CNF"}, {
        "priority": list(AXES),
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
    })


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
    return envelope("resource-profile", {
            "revision": revision,
            "scope": "prepared counter; typed steps, not compiled steps",
            "source": PREPARED_MODULE}, {
            "certificate": "GIR.Complexity.PolyTDenseTraversal.preparedTimeBound_le",
            "qualification": qualification,
            "input": "E = physical dimension allowance",
            "form": "coefficient*(E+1)^degree", **values,
            "typed_space": {"status": "existential_witness_not_extracted"},
            "compiled_time": {"status": "not_derived_by_this_query"},
            "compiled_space": {"status": "not_derived_by_this_query"}})


def replay_profile(record, revision):
    """Read a current replay profile, never a hosted qualification receipt."""
    if not valid_shape(record, "resource-profile",
                       {"revision", "scope", "source"},
                       {"certificate", "qualification", "input", "form",
                        "coefficient", "degree", "cursor_layers", "typed_space",
                        "compiled_time", "compiled_space", "machine", "verification"}):
        raise ValueError("invalid replay resource profile")
    if record["subject"]["revision"] != revision:
        raise ValueError("resource profile revision mismatch")
    evidence = record["evidence"]
    if (not isinstance(evidence["verification"], dict)
            or not all(type(evidence[k]) is int and evidence[k] >= 0
                       for k in ("coefficient", "degree", "cursor_layers"))):
        raise ValueError("invalid resource profile evidence")
    return evidence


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
    evidence = result["evidence"]
    evidence["verification"] = {"module_key": keys[PREPARED_MODULE],
                                "fresh_modules": fresh_count,
                                "reused_modules": reused_count}
    attach_machine_profile(evidence, env, keys, obligations)
    if evidence["machine"]["status"] == "symbolic_certificate_checked" and clean_revision() != revision:
        raise ValueError("checkout changed during symbolic resource derivation")
    return result


MACHINE_MODULE = "GIR.Complexity.Composition.NumberedMachine"
HOST = "GIR.Complexity.ConstructiveHost"
# Symbolic names are deliberate: forcing a pair-valued resource thunk can
# materialize its coefficient even when the caller only asks for its degree.
# The probe checks the exact inequalities and never evaluates these thunks.
MACHINE_PROBE = """import GIR.Complexity.Composition.NumberedMachine
open Groundwork GIR.Contract.V1 GIR.Complexity GIR.Complexity.ConstructiveHost
example (E : Nat) :
    concretePreparedStorageBound E ≤ concretePreparedStorageWitness.scale *
      (E+1)^concretePreparedStorageWitness.degree :=
  concretePreparedStorageWitness.le_separate E
example (n : Nat) :
    concreteHostWitness.resources.fixed n ≤ concreteHostWitness.fixedPolynomial.scale *
      (n+1)^concreteHostWitness.fixedPolynomial.degree :=
  concreteHostWitness.fixedPolynomial.le_separate n
example (n : Nat) :
    concreteHostWitness.resources.perStep n ≤ concreteHostWitness.perStepPolynomial.scale *
      (n+1)^concreteHostWitness.perStepPolynomial.degree :=
  concreteHostWitness.perStepPolynomial.le_separate n
example (n : Nat) :
    concreteHostWitness.resources.resultLength n ≤ concreteHostWitness.resultPolynomial.scale *
      (n+1)^concreteHostWitness.resultPolynomial.degree :=
  concreteHostWitness.resultPolynomial.le_separate n
example (T n : Nat) :
    concreteHostWitness.resources.programTime T n ≤ concreteHostWitness.overheadPolynomial.scale *
      (T+1)*(n+1)^concreteHostWitness.overheadPolynomial.degree :=
  programTime_polynomial_le concreteHostWitness T n
example : program concreteHostWitness = executableMachine := concreteHost_program_eq
example :
    ∃ (K d : Nat) (H G : Nat → Nat),
      SublinearExponent H ∧ SublinearExponent G ∧
      ∀ F : CNF, width3 F →
        HaltsWithin executableMachine (encodeCNF F) (encodeAnswer (cnfCount F))
          (concreteHostWitness.overheadPolynomial.scale *
            (K+1)^(concreteHostWitness.overheadPolynomial.degree+1) *
            (F.n+(encodeCNF F).length+3)^((d+1)*(concreteHostWitness.overheadPolynomial.degree+1)) *
            2^(H F.n+concreteHostWitness.overheadPolynomial.degree*G F.n)) :=
  executableMachine_uniform_time_envelope
example (F : CNF) (hw : width3 F) :
    HaltsWithin executableMachine (encodeCNF F) (encodeAnswer (cnfCount F))
      (concreteCompiledTimeBound F) :=
  executableMachine_concrete_time F hw
example : SublinearExponent concreteCompiledTimeExponent :=
  concreteCompiledTimeExponent_sublinear
#check concreteWordCounterWitness
#check concreteWordCounter_subexponential
#check concreteGeographicLeaf_subexponential
#check executableMachine_accepts
example : SublinearExponent concreteCompiledSpaceExponent :=
  concreteCompiledSpaceExponent_sublinear
#check executableMachine_concrete_resources
#check HostRoundSpace.program_prefix_space
#check HostRoundSpace.workspaceCells_uniform_le
#eval IO.println "GIR_MACHINE_SYMBOLIC"
"""


def query_machine_symbolic(env=None):
    with tempfile.TemporaryDirectory(prefix="gir-machine-profile-") as directory:
        path = Path(directory) / "Profile.lean"
        path.write_text(MACHINE_PROBE, encoding="utf-8")
        command = lean_command(str(path), lake_env=env is None)
        output = subprocess.check_output(command, cwd=ROOT, text=True, env=env)
    records = [line for line in output.splitlines()
               if line.startswith("GIR_MACHINE_SYMBOLIC")]
    if records != ["GIR_MACHINE_SYMBOLIC"]:
        raise ValueError("missing or ambiguous machine symbolic certificate")


def machine_symbolic_report():
    def polynomial(witness, variable, certificate):
        return {"form": f"C*({variable}+1)^d",
                "coefficient": {"lean_term": witness + ".scale", "value": None},
                "degree": {"lean_term": witness + ".degree", "value": None},
                "certificate": certificate}

    host = HOST + ".concreteHostWitness"
    phases = {}
    for phase, field in (("fixed", "fixedPolynomial"),
                         ("per_transition", "perStepPolynomial"),
                         ("output_length", "resultPolynomial"),
                         ("combined_overhead", "overheadPolynomial")):
        phases[phase] = polynomial(host + "." + field, "L+S",
                                   HOST + ".resources_poly" if phase != "combined_overhead"
                                   else HOST + ".programTime_polynomial_le")
    phases["combined_overhead"]["form"] = "C*(T+1)*(L+S+1)^d"
    return {
        "status": "symbolic_certificate_checked",
        "program": HOST + ".executableMachine",
        "domain": "width-at-most-three CNF for complexity; exact on all CNF",
        "prepared_storage": polynomial(HOST + ".concretePreparedStorageWitness", "E",
                                       HOST + ".concretePreparedCounter_runs"),
        "typed": {"parameters": {
                    symbol: {"lean_term": HOST + ".concreteWordCounterWitness." + field,
                             "value": None}
                    for symbol, field in (("K", "coefficient"), ("d", "degree"),
                                          ("H", "timeExponent"), ("G", "spaceExponent"))},
                  "parameter_status": "data_valued; not numerically evaluated",
                  "input": "X = n+L+3",
                  "time": "K*X^d*2^H(n)",
                  "state_size": "K*X^d*2^G(n)",
                  "certificate": HOST + ".concreteWordCounter_subexponential"},
        "host_phases": phases,
        "compiled_time": {
            "form": "a*(K+1)^(c+1)*X^((d+1)*(c+1))*2^(H(n)+c*G(n))",
            "a": phases["combined_overhead"]["coefficient"],
            "c": phases["combined_overhead"]["degree"],
            "certificate": HOST + ".executableMachine_concrete_time",
            "normalized_coefficient": {"lean_term": HOST + ".concreteCompiledTimeCoefficient", "value": None},
            "normalized_degree": {"lean_term": HOST + ".concreteCompiledTimeDegree", "value": None},
            "normalized_exponent": {"lean_term": HOST + ".concreteCompiledTimeExponent", "value": None}},
        "compiled_space": {
            "kind": "independent_workspace_stack_cells",
            "form": "a_s*(K+1)^(c_s+1)*X^((d+1)*(c_s+1))*2^(c_s*G(n))",
            "a_s": {"lean_term": "(GIR.Complexity.HostRoundSpace.workspaceCellsPolynomial " + host + ").scale", "value": None},
            "c_s": {"lean_term": "(GIR.Complexity.HostRoundSpace.workspaceCellsPolynomial " + host + ").degree", "value": None},
            "certificate": HOST + ".executableMachine_concrete_resources",
            "normalized_coefficient": {"lean_term": HOST + ".concreteCompiledSpaceCoefficient", "value": None},
            "normalized_degree": {"lean_term": HOST + ".concreteCompiledSpaceDegree", "value": None},
            "normalized_exponent": {"lean_term": HOST + ".concreteCompiledSpaceExponent", "value": None},
            "independent_workspace": True},
        "note": "Named polynomial projections are not evaluated. Bounds are upper envelopes, "
                "not tight costs; the typed and compiled envelope parameters are data-valued but unevaluated."
    }


def attach_machine_profile(result, env, keys, obligations=None):
    if MACHINE_MODULE not in keys:
        result["machine"] = {"status": "not_in_verified_catalog"}
        return
    # The numbered compiler may land before its resource-envelope proof.
    # Require the concrete producer declaration in the current clean source;
    # once present, a failing kernel probe is an error, never a cache miss.
    source = ROOT / (MACHINE_MODULE.replace(".", "/") + ".lean")
    if not source.is_file() or not re.search(
            r"(?m)^\s*(?:(?:private|noncomputable)\s+)*(?:def|theorem|abbrev)\s+"
            r"concreteCompiledTimeExponent_sublinear\b", source.read_text()):
        result["machine"] = {"status": "concrete_envelope_not_in_catalog"}
        return
    if obligations is None:
        query_machine_symbolic(env)
    else:
        def probe():
            query_machine_symbolic(env)
            return "GIR_MACHINE_SYMBOLIC"
        if obligations.run("machine-complexity", [MACHINE_MODULE], probe) != "GIR_MACHINE_SYMBOLIC":
            raise ValueError("invalid machine complexity probe evidence")
    result["machine"] = machine_symbolic_report()
    result["machine"]["module_key"] = keys[MACHINE_MODULE]
    result["typed_space"] = {"status": "symbolic_certificate_checked",
                             "profile_path": "machine.prepared_storage"}
    result["compiled_time"] = {"status": "symbolic_certificate_checked",
                               "profile_path": "machine.compiled_time"}
    result["compiled_space"] = {"status": "independent_workspace_symbolic_certificate",
                                "profile_path": "machine.compiled_space"}


def compare(review):
    """Evaluate reviewed relations, not raw timing noise or unproved bounds."""
    if not valid_shape(review, "resource-review",
                       {"base_revision", "candidate_revision", "comparison_scope"},
                       {"axes"}):
        raise ValueError("unsupported review certificate")
    subject = review["subject"]
    for key in ("base_revision", "candidate_revision", "comparison_scope"):
        if not isinstance(subject[key], str) or not subject[key].strip():
            raise ValueError("missing " + key)
    axes = review["evidence"]["axes"]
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
        return envelope("resource-comparison", subject,
                        {"decision": {"better": "improvement", "worse": "regression",
                                      "unknown": "unresolved"}[relation],
                         "decisive_axis": axis, "basis": item,
                         "evidence_verified": False})
    return envelope("resource-comparison", subject,
                    {"decision": "equal", "decisive_axis": None, "evidence_verified": False})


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
            result = compare(decode_json(args.review.read_bytes()))
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
    sys.stdout.write(json_bytes(result).decode())
    return 0
