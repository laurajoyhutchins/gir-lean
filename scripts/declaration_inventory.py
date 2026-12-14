#!/usr/bin/env python3
"""Classify elaborated GIR declarations using the canonical Lean inspector.

Editorial roles are not kernel declaration kinds. The blueprint remains
manuscript metadata, not a source of kernel dependencies.
"""
import argparse
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
REVIEWED = {
    "GIR/Complexity/Composition/PolyTFinalTheorem.lean": {
        "exists_subexponential_countSAT": "main theorem",
        "theMachine_accepts": "theorem",
        "wordCounter_compiles_with_polynomial_overhead": "proposition",
        "theMachine": "executable construction",
    },
    "GIR/Counting/ModelCountEquality.lean": {
        "countWithScheme_eq_modelCount": "theorem",
        "markedReference_atOne_eq_satisfactionIndicator": "lemma",
        "countWithScheme_nonnegative": "corollary",
        "countWithScheme_toNat_eq_modelCount": "corollary",
    },
    "GIR/RobustRetrieval/Linear.lean": {
        "recover_linear": "theorem",
        "recover_distance": "corollary",
        "fold_mul": "lemma",
        "weightedSum_linear": "lemma",
        "decode_linear": "lemma",
        "hint_split": "lemma",
    },
    "GIR/Geography/Certification.lean": {
        "scheduledPrepared_schemeValid": "theorem",
    },
    "GIR/SAT/OccurrenceMultiplicity.lean": {
        "models_length_eq_unusedFactor_mul_reducedLength": "theorem",
        "reduce_unused_exact": "proposition",
    },
    "GIR/Complexity/Composition/PolyTUniformHost.lean": {
        "host_cost_le": "lemma",
        "exists_tm_outputsInTime_uniform": "proposition",
    },
    "GIR/Complexity/Composition/PolyTContractCounter.lean": {
        "wordCounter": "executable construction",
        "wordCounter_exact_above_width3": "proposition",
        "wordCounter_exact_subexponential_on_width3": "proposition",
    },
    "GIR/Complexity/Composition/Acceptance.lean": {
        "accepts_of_runs": "proposition",
    },
    "GIR/Contract/Specification.lean": {
        "ExactOn": "specification",
        "UniformOn": "specification",
        "Accepts": "specification",
        "HaltsWithin": "specification",
        "cnfCount": "reference definition",
    },
}
PROOF_ROLES = {"main theorem", "theorem", "proposition", "lemma", "corollary"}
BLUEPRINT = re.compile(
    r"\\begin\{(theorem|lemma|proposition|corollary|definition)\}"
    r"(.*?)\\end\{\1\}", re.DOTALL,
)


def collect():
    """Use the same exporter as qualification reports; never scan Lean syntax."""
    from girtools.inspection import statement_inventory

    output = StringIO()
    with redirect_stdout(output):
        statement_inventory()
    header, *rows = map(json.loads, output.getvalue().splitlines())
    if header["declaration_count"] != len(rows):
        raise ValueError("Incomplete elaborated declaration inventory")
    return header, rows


def classify(rows, reviewed=REVIEWED):
    """Resolve editorial names within their owning module, failing on ambiguity."""
    result = [dict(row, path=row["module"].replace(".", "/") + ".lean",
                   visibility="private" if row["privateName"] else "not private",
                   role=("auxiliary candidate" if row["privateName"] else
                         "unclassified proof") if row["kind"] == "theorem"
                        else row["kind"],
                   reviewed=False) for row in rows]
    errors = []
    for path, entries in reviewed.items():
        for name, role in entries.items():
            matches = [d for d in result
                       if d["path"] == path and
                       (d["name"] == name or d["name"].endswith("." + name))
                       and not d["privateName"]]
            if len(matches) != 1:
                errors.append(f"{path}: {name}: expected one public declaration, found {len(matches)}")
                continue
            d = matches[0]
            expected = "theorem" if role in PROOF_ROLES else "definition"
            if d["kind"] != expected:
                errors.append(f"{path}: {name}: incompatible kernel kind for {role}")
                continue
            d.update(role=role, reviewed=True)
    return result, errors


def blueprint(root):
    for path in sorted((root / "blueprint/src/chapters").glob("*.tex")):
        for match in BLUEPRINT.finditer(path.read_text(encoding="utf-8")):
            kind, body = match.groups()
            label = re.search(r"\\label\{([^}]+)\}", body)
            yield {
                "path": path.relative_to(root).as_posix(),
                "kind": kind,
                "label": label.group(1) if label else None,
                "lean": [n.strip() for s in re.findall(r"\\lean\{([^}]+)\}", body)
                         for n in s.split(",") if n.strip()],
                "uses": [n.strip() for s in re.findall(r"\\uses\{([^}]+)\}", body)
                         for n in s.split(",") if n.strip()],
            }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="validate reviewed roles")
    parser.add_argument("--json", action="store_true", help="emit declarations and blueprint links")
    args = parser.parse_args()
    header, raw = collect()
    rows, errors = classify(raw)
    if errors:
        print("\n".join(errors), file=sys.stderr)
    if args.check and errors:
        return 1
    if args.json:
        print(json.dumps({"inventory": header, "declarations": rows,
                          "blueprint": list(blueprint(ROOT)), "errors": errors},
                         ensure_ascii=False, indent=2))
    else:
        print(f"{len(rows)} elaborated declarations; {sum(d['reviewed'] for d in rows)} reviewed roles")
        for role, count in sorted(Counter(d["role"] for d in rows).items()):
            print(f"{count:6}  {role}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
