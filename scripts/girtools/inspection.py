"""Render and run the shared Lean inspector with explicit module ownership."""
from pathlib import Path
import re
import subprocess
import tempfile
from .project import ROOT

TEMPLATE = ROOT / "scripts/girtools/lean/Inspect.lean"
CLOSURE_ROOTS = [
    "GIR.Complexity.PolyTPreparationRun.runs",
    "GIR.Complexity.PolyTContractionRun.runs_exact",
    "GIR.Complexity.PolyTLeafRun.runs_exact",
    "GIR.Complexity.PolyTUniformHost.uniform_host_result",
    "GIR.Complexity.PolyTAssignmentFactors.assignmentStep_poly",
    "GIR.Complexity.PolyTAssignmentFactors.preparedCounterCompiler",
    "GIR.Complexity.PolyTDenseTraversal.body_runs_exact",
    "GIR.Complexity.PolyTLeafRun.runs_uniform",
    "GIR.Complexity.PolyTContractionRun.machine_runs_dimension_bound",
    "GIR.Complexity.PolyTDenseTraversal.preparedCounter_runs_dimension_bound",
    "GIR.Complexity.PolyTDenseTraversal.preparedCounter_runs_physical_bound",
    "GIR.Complexity.PolyTLeafRun.concreteLeafCompiler",
    "GIR.Complexity.PolyTLeafRun.reduced_validGraph",
    "GIR.Complexity.PolyTDenseTraversal.structuralExponent_sublinear",
    "GIR.Complexity.PolyTDenseTraversal.scheduled_radices_prod",
    "GIR.Complexity.PolyTDenseTraversal.scheduled_physical_dimensions",
    "GIR.Complexity.PolyTDenseTraversal.uniform_physical_dimensions"
]
ACCEPTANCE_ROOTS = [
    "GIR.Complexity.PolyTFinalTheorem.theMachine",
    "GIR.Complexity.PolyTFinalTheorem.theMachine_accepts",
    "GIR.Complexity.PolyTFinalTheorem.exists_subexponential_countSAT"
]
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")


def names(values):
    values = list(dict.fromkeys(values))
    if any(not NAME.fullmatch(n) for n in values):
        raise ValueError("Invalid inspection module or declaration name")
    return "#[" + ", ".join("`" + n for n in values) + "]"


def render(mode, imports, modules, roots=(), template=TEMPLATE):
    imports = list(dict.fromkeys(imports))
    names(imports)
    selected = names(sorted(modules))
    if not modules:
        raise ValueError("Empty inspection scope")
    if mode == "axioms":
        call = f"GIRInspect.auditAxioms {selected}"
    elif mode == "statements":
        call = f"GIRInspect.auditStatements {selected}"
    elif mode == "closure":
        if not roots:
            raise ValueError("Empty declaration roots")
        call = f"GIRInspect.auditClosure {names(roots)} {selected}"
    else:
        raise ValueError(f"Unknown inspection mode: {mode}")
    return ("".join(f"import {m}\n" for m in imports) +
            template.read_text() +
            "\nset_option maxHeartbeats 0 in\n" +
            "set_option pp.fullNames true in\n" +
            f"run_cmd {call}\n")


def run(mode, imports, modules, roots=(), *, env=None):
    with tempfile.TemporaryDirectory(prefix="gir-inspection-") as tmp:
        entry = Path(tmp) / "Inspect.lean"
        entry.write_text(render(mode, imports, modules, roots))
        command = ["lake", "env", "lean"] if env is None else ["lean"]
        subprocess.run([*command, str(entry)], cwd=ROOT, env=env, check=True)
