"""Project-independent rendering of Lean environment inspectors."""
from pathlib import Path
import re

TEMPLATE = Path(__file__).resolve().parent / "lean/Inspect.lean"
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
    elif mode == "acceptance":
        if not roots:
            raise ValueError("Empty acceptance roots")
        names(roots.values())
        if any(not re.fullmatch(r"[a-z_]+", tag) for tag in roots):
            raise ValueError("Invalid acceptance tag")
        tagged = "#[" + ", ".join(f'("{tag}", `{root})' for tag, root in roots.items()) + "]"
        call = f"GIRInspect.auditAcceptance {tagged} {selected}"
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
