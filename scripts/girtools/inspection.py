"""Render and run the shared Lean inspector with explicit module ownership."""
from pathlib import Path
import re
import json
import os
import subprocess
from lean_verification.resources import lean_command
import sys
import tempfile
import time
from .project import ROOT, Project
from lean_verification.graph import topological_order
from lean_verification.inspection import TEMPLATE, NAME, names, render
from .config import get

CLOSURE_ROOTS = [
    "GIR.Complexity.PolyTPreparationRun.preparation_runs",
    "GIR.Complexity.PolyTContractionRun.contraction_returns_owned_sum",
    "GIR.Complexity.PolyTLeafRun.leaf_returns_modelCount",
    "GIR.Complexity.PolyTUniformHost.exists_tm_outputsInTime_uniform",
    "GIR.Complexity.PolyTAssignmentFactors.assignmentStep_poly",
    "GIR.Complexity.PolyTAssignmentFactors.preparedCounterCompiler",
    "GIR.Complexity.PolyTDenseTraversal.body_runs_exact",
    "GIR.Complexity.PolyTLeafRun.leaf_exact_subexponential_of_dense_bound",
    "GIR.Complexity.PolyTContractionRun.contraction_polynomial_in_dimensions",
    "GIR.Complexity.PolyTDenseTraversal.preparedCounter_polynomial_in_traversalDimensions",
    "GIR.Complexity.PolyTDenseTraversal.preparedCounter_polynomial_in_dimensions",
    "GIR.Complexity.PolyTLeafRun.geographicLeafCompiler",
    "GIR.Complexity.PolyTLeafRun.reduced_validGraph",
    "GIR.Complexity.PolyTDenseTraversal.structuralExponent_sublinear",
    "GIR.Complexity.PolyTDenseTraversal.scheduled_radices_prod",
    "GIR.Complexity.PolyTDenseTraversal.scheduled_physical_dimensions",
    "GIR.Complexity.PolyTDenseTraversal.scheduled_dimensions_subexponential",
]
ACCEPTANCE_ROOTS = {
    "machine": "GIR.Complexity.PolyTFinalTheorem.theMachine",
    "acceptance": "GIR.Complexity.PolyTFinalTheorem.theMachine_accepts",
    "existence": "GIR.Complexity.PolyTFinalTheorem.exists_subexponential_countSAT",
    "typed": "GIR.Complexity.PolyTContractCounter.wordCounter",
    "typed_uniform": "GIR.Complexity.PolyTDFS.sparsifiedCounter_exact_subexponential_on_rawCNF"
}
REQUIRED_ACCEPTANCE = {
    ACCEPTANCE_ROOTS["machine"],
    ACCEPTANCE_ROOTS["acceptance"],
    ACCEPTANCE_ROOTS["typed"],
    ACCEPTANCE_ROOTS["typed_uniform"],
    "GIR.Complexity.PolyTFinalTheorem.wordCounter_compiles_with_polynomial_overhead",
    "GIR.Complexity.PolyTContractCounter.wordCounter_exact_subexponential_on_width3",
    "GIR.Complexity.PolyTContractCounter.wordCounter_exact_above_width3",
}


def run(mode, imports, modules, roots=(), *, env=None, capture=False, source=None):
    with tempfile.TemporaryDirectory(prefix="gir-inspection-") as tmp:
        entry = Path(tmp) / "Inspect.lean"
        entry.write_text(render(mode, imports, modules, roots) if source is None else source)
        command = lean_command(lake_env=env is None)
        started = time.monotonic()
        if capture:
            print(f"Starting {mode} inspector with {len(imports)} imports", file=sys.stderr, flush=True)
        if mode == "acceptance" and capture:
            report = Path(tmp) / "acceptance.tsv"
            progress = Path(tmp) / "progress.log"
            diagnostics = Path(tmp) / "lean.log"
            child_env = dict(os.environ if env is None else env,
                             GIR_INSPECT_REPORT=str(report),
                             GIR_INSPECT_PROGRESS=str(progress))
            offset = 0
            def relay():
                nonlocal offset
                if progress.exists():
                    with progress.open(encoding="utf-8") as stream:
                        stream.seek(offset)
                        sys.stderr.write(stream.read())
                        sys.stderr.flush()
                        offset = stream.tell()
            with diagnostics.open("w", encoding="utf-8") as log:
                proc = subprocess.Popen([*command, str(entry)], cwd=ROOT,
                                        env=child_env, text=True, stdout=log)
                try:
                    while proc.poll() is None:
                        relay()
                        try:
                            proc.wait(timeout=get('inspection', 'poll_seconds'))
                        except subprocess.TimeoutExpired:
                            pass
                    relay()
                finally:
                    if proc.poll() is None:
                        proc.kill()
                        proc.wait()
            if proc.returncode:
                sys.stderr.write(diagnostics.read_text(encoding="utf-8")[-24000:])
                raise subprocess.CalledProcessError(proc.returncode, proc.args)
            if not report.is_file():
                raise ValueError("Acceptance inspector produced no report")
            print(f"Finished {mode} inspector in {time.monotonic() - started:.1f}s",
                  file=sys.stderr, flush=True)
            return report.read_text(encoding="utf-8")
        result = subprocess.run([*command, str(entry)], cwd=ROOT, env=env,
                                text=True, stdout=subprocess.PIPE if capture else None)
        if capture:
            print(f"Finished {mode} inspector in {time.monotonic() - started:.1f}s",
                  file=sys.stderr, flush=True)
        if result.returncode:
            if capture:
                # Lean emits diagnostics on stdout; never discard them.
                sys.stderr.write(result.stdout[-24000:])
            result.check_returncode()
        return result.stdout


def revision_metadata():
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain"],
                                        cwd=ROOT, text=True).strip())
    return {"revision": revision, "dirty": dirty}


def statement_inventory(project=None):
    project = project or Project()
    modules = {name: mod for name, mod in project.qualification_modules().items()
               if mod.owner == "GIR"}
    imports = sorted(modules)
    output = run("statements", imports, modules, capture=True)
    rows = [json.loads(line) for line in output.splitlines() if line.strip()]
    required = {"module", "name", "kind", "privateName", "type"}
    if not rows or any(not required <= row.keys() or row["module"] not in modules for row in rows):
        raise ValueError("Missing or malformed statement inventory")
    if len({row["name"] for row in rows}) != len(rows):
        raise ValueError("Duplicate elaborated declaration names")
    print(json.dumps({"inventory": "first-party elaborated statements",
                      **revision_metadata(), "modules_requested": imports,
                      "declaration_count": len(rows)}))
    for row in rows:
        print(json.dumps(row, ensure_ascii=False))


def acceptance_inventory(project=None):
    project = project or Project()
    # Import every registered module. Unregistered research is reported
    # separately as source-only, never represented as unreachable kernel code.
    modules = project.qualification_modules()
    order = topological_order(project.graph(modules))
    return run("acceptance", order, modules, ACCEPTANCE_ROOTS, capture=True)


def witness_inventory(namespace, offset, count, heartbeats=None, project=None):
    """Read-only, paginated synthesis audit over the compiled GIR environment."""
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*", namespace):
        raise ValueError("Invalid Lean namespace")
    if offset < 0 or count <= 0 or (heartbeats is not None and heartbeats <= 0):
        raise ValueError("Expected nonnegative offset and positive count/heartbeat budget")
    project = project or Project()
    modules = {name: mod for name, mod in project.qualification_modules().items()
               if mod.owner == "GIR"}
    imports = sorted(modules)
    source = "".join(f"import {name}\n" for name in imports)
    source += "set_option warningAsError true\n"
    if heartbeats is not None:
        source += f"set_option maxHeartbeats {heartbeats}\n"
    source += f"#audit_witnesses {namespace} {offset} {count}\n"
    output = run("witnesses", imports, modules, capture=True, source=source)
    rows = [json.loads(line) for line in output.splitlines() if line.strip()]
    if not rows:
        raise ValueError("Missing witness audit summary")
    summary = rows.pop()
    if (summary.get("offset") != offset or summary.get("count") != count or
            not isinstance(summary.get("total"), int) or
            len(rows) != max(0, min(count, summary["total"] - offset))):
        raise ValueError("Incomplete witness audit page")
    if any(not {"name", "module", "status", "detail"} <= row.keys() or
           row["status"] not in {"equivalent", "different", "failed"} for row in rows):
        raise ValueError("Malformed witness audit row")
    if len({row["name"] for row in rows}) != len(rows):
        raise ValueError("Duplicate witness audit names")
    print(json.dumps({"inventory": "witness synthesis candidates",
                      "namespace": namespace, **revision_metadata(),
                      "modules_requested": imports, **summary}))
    for row in rows:
        print(json.dumps(row, ensure_ascii=False))
