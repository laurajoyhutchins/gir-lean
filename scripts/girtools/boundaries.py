"""Mathematical dependency policy; all existing gates remain mandatory."""
import json
import re
import sys
from .project import Project
from lean_verification.graph import closure as graph_closure, topological_order


def validate(project=None):
    project = project or Project()
    root = project.root
    modules = {name: mod.path for name, mod in project.owned("GIR", "GIRTests").items()}
    allowed = {
        "Foundations": {"Foundations"},
        "Algebra": {"Algebra", "Foundations"},
        "CNF": {"CNF", "Foundations"},
        "RobustRetrieval": {"RobustRetrieval", "Foundations", "Algebra"},
        "Scheme": {"Scheme", "Algebra", "CNF", "Foundations"},
        "Geography": {"Geography", "Scheme", "RobustRetrieval", "Algebra", "CNF", "Foundations"},
        "Counting": {"Counting", "Scheme", "Geography", "RobustRetrieval", "Algebra", "CNF", "Foundations"},
        "SAT": {"SAT", "CNF", "Foundations", "Algebra"},
        "Contract": {"Contract"},
        "Complexity": {"Contract", "Complexity", "SAT", "Counting", "Geography", "Scheme", "RobustRetrieval", "Algebra", "CNF", "Foundations", "Results"},
        "Results": {"Results", "Scheme", "SAT", "Counting", "Geography", "RobustRetrieval", "Algebra", "CNF", "Foundations"},
    }
    def group(m):
        parts = m.split(".")
        return parts[1] if parts[0] == "GIR" and len(parts) > 1 else None

    # Enforce the completed complexity module layout. Do not reintroduce flat
    # modules or old namespace shims to make legacy branches compile.
    complexity_owners = {"Asymptotics", "Composition", "Enumeration", "Geography", "Mathematical", "Parameters", "Polynomial", "Representation"}
    for module, path in modules.items():
        parts = module.split(".")
        if parts[:2] == ["GIR", "Complexity"] and (len(parts) < 4 or parts[2] not in complexity_owners):
            raise SystemExit(f"Noncanonical complexity module: {module}")
        if re.search(r"^\s*(?:namespace|open)\s+(?:GIR\.(?:Reduction|Sparsification|Embedding))(?:\b|\.)", path.read_text(), re.M):
            raise SystemExit(f"Retired GIR namespace in {module}")

    deps = {}
    for module, path in modules.items():
        imports = project.modules[module].imports
        legacy_contract = {"FrozenContract", "ContractInput", "FinalAcceptance", "RawCounter",
                           "ContractGIRBridge", "CounterTests", "OrientationFixtures", "ContractChecks"}
        if legacy_contract.intersection(imports):
            raise SystemExit(f"Legacy research contract import: {module}")
        if "Mathlib" in imports:
            raise SystemExit(f"Root Mathlib import: {module}")
        if "Mathlib.Tactic" in imports:
            raise SystemExit(f"Umbrella tactic import: {module}; import specific tactics instead")
        deps[module] = []
        for dep in imports:
            if dep.startswith("OAI.") and not (module.startswith("GIR.SAT.Sparsification") or module.startswith("GIR.Complexity.")):
                raise SystemExit(f"Unapproved vendored dependency: {module} -> {dep}")
        for dep in imports:
            if dep.startswith(("GIR.", "GIRTests.")) or dep in {"GIR", "GIRTests"}:
                if dep not in modules:
                    raise SystemExit(f"Missing local import: {module} -> {dep}")
                deps[module].append(dep)

    # The public facade is theorem-first; supplemental proofs belong in the
    # maintained verification root or their actual semantic consumers.
    public_imports = list(project.modules["GIR"].imports)
    if public_imports != ["GIR.Complexity.Composition.PolyTFinalTheorem"]:
        raise SystemExit("Public GIR root must import only the canonical acceptance theorem")

    order = topological_order(deps)
    def closure(m):
        return graph_closure(deps, m)

    for m in modules:
        g = group(m)
        if g is not None:
            if g not in allowed:
                raise SystemExit(f"Unclassified module: {m}")
            for d in closure(m):
                # Terminal admission uses only the shared executable numerical scale.
                if m == "GIR.SAT.Sparsification.TerminalAdmission" and d == "GIR.Complexity.Parameters.Scale":
                    continue
                if group(d) not in allowed[g]:
                    raise SystemExit(f"Forbidden dependency: {m} -> {d}")
    for m in ("GIR.Counting.SchemeCounter", "GIR.Counting.GenericExpansion", "GIR.Counting.GenericLocality", "GIR.Counting.AdviceEnumeration", "GIRTests.AbstractScheme"):
        for d in closure(m):
            if group(d) not in {"Counting", "Scheme", "Algebra", "CNF", "Foundations"}:
                raise SystemExit(f"Construction-dependent generic engine: {m} -> {d}")

    # The public mathematical/typed proof may use the generic vendored compiler,
    # but must not depend on the retired hand-written GIR machine implementations.
    # Retired manual machine implementations must not be reintroduced into the repository.
    legacy_machine_dependencies = sorted(d for d in closure("GIR")
                                         if d.startswith("GIR.Complexity.Machine."))
    if legacy_machine_dependencies:
        raise SystemExit("Manual machine refinement in public proof closure: "
                         + ", ".join(legacy_machine_dependencies))

    # All maintained test modules must be registered, directly or transitively,
    # in the active test root. Historical unregistered fixtures belong in Git history.
    unregistered_tests = sorted(m for m in modules
                                if m.startswith("GIRTests.") and m not in closure("GIRTests"))
    if unregistered_tests:
        raise SystemExit("Unregistered test modules: " + ", ".join(unregistered_tests))

    # The canonical repository contains the proof closure and explicitly
    # maintained public/verification roots, not disconnected research leftovers.
    # The archived manifest is a historical source inventory, not a hash
    # certificate for current HEAD. Preserve its local GIR modules as roots
    # too because some compiler imports cross Lake source-root boundaries.
    manifest = json.loads((root / "docs/verification/frozen-acceptance-source-manifest.json").read_text())
    acceptance_modules = {
        item["path"].removesuffix(".lean").replace("/", ".")
        for item in manifest["sources"] if item["path"].startswith("GIR/")
    }
    # Qualified source inventory remains immutable. Current module consolidation
    # explicitly maps each retired source to its declaration-preserving successor.
    acceptance_replacements = {
        "GIR.Complexity.Composition.PolyTFrozenLowering": "GIR.Complexity.Composition.NumberedMachine",
        "GIR.Algebra.CoefficientScatter": "GIR.Algebra.ListCoefficients",
        "GIR.Counting.DenseContract": "GIR.Complexity.Polynomial.PolyTContractionTable",
        "GIR.Complexity.Composition.PolyTDFSVisitBound": "GIR.Complexity.Composition.PolyTDFSDerivation",
        "GIR.Complexity.Composition.PolyTDFSOrbit": "GIR.Complexity.Composition.PolyTDFS",
        "GIR.Complexity.Composition.PolyTDFSLeafAdmission": "GIR.Complexity.Composition.PolyTDFSResources",
        "GIR.Complexity.Composition.PolyTDFSStateBounds": "GIR.Complexity.Composition.PolyTDFSResources",
        "GIR.Complexity.Composition.PolyTDFSArtifact": "GIR.Complexity.Composition.PolyTDFSResources",
        "GIR.Complexity.Composition.PolyTPreparedCounterBound": "GIR.Complexity.Composition.PolyTPreparedDimensions",
        "GIR.Complexity.Composition.PolyTAssignmentFactors": "GIR.Complexity.Composition.PolyTAssignmentCompiler",
        "GIR.Complexity.Composition.PolyTAssignmentClauses": "GIR.Complexity.Composition.PolyTAssignmentCompiler",
        "GIR.Complexity.Composition.PolyTAssignmentChecks": "GIR.Complexity.Composition.PolyTAssignmentCompiler",
    }
    for retired, successor in acceptance_replacements.items():
        if retired in modules or successor not in closure("GIR"):
            raise SystemExit(f"Invalid acceptance module replacement: {retired} -> {successor}")
    acceptance_modules = {acceptance_replacements.get(m, m) for m in acceptance_modules}
    missing_acceptance = acceptance_modules - modules.keys()
    if missing_acceptance:
        raise SystemExit("Missing frozen acceptance modules: " + ", ".join(sorted(missing_acceptance)))
    retained = {"GIR", "GIRTests"} | acceptance_modules
    for m in tuple(retained):
        retained.update(closure(m))
    orphans = sorted(set(modules) - retained)
    if orphans:
        raise SystemExit("Disconnected source modules: " + ", ".join(orphans))

    return deps, order


def main():
    deps, order = validate()
    if "--graph" in sys.argv:
        print(json.dumps(deps, sort_keys=True))
    elif "--order" in sys.argv:
        print("\n".join(m.replace(".", "/") for m in order))
    else:
        print(f"Validated dependency boundaries for {len(deps)} modules")
