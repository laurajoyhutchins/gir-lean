#!/usr/bin/env python3
"""Source-level declaration inventory; not a Lean parser or kernel audit."""
import argparse
from collections import Counter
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
DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*"
    r"(?P<modifiers>(?:(?:private|protected|noncomputable|unsafe|partial|"
    r"local|scoped|nonrec|public)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|opaque|structure|class|inductive|"
    r"instance|axiom|example)\b(?:[ \t]+(?P<name>«[^»\n]+»|[\w\u0080-\uffff.'!?₀-₉]+))?",
    re.MULTILINE,
)
BLUEPRINT = re.compile(
    r"\\begin\{(theorem|lemma|proposition|corollary|definition)\}"
    r"(.*?)\\end\{\1\}", re.DOTALL,
)


def mask(source):
    """Blank nested block comments, line comments and ordinary strings.

    Keep offsets/newlines. This deliberately does not model arbitrary Lean
    syntax extensions, quotation, generated commands or elaborated names.
    """
    out = list(source)
    i = 0
    depth = 0
    quoted = False
    def blank(j):
        if out[j] != "\n":
            out[j] = " "
    while i < len(source):
        pair = source[i:i + 2]
        if depth:
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                blank(i)
                blank(i + 1)
                i += 2
            else:
                blank(i)
                i += 1
        elif quoted:
            if source[i] == "\\" and i + 1 < len(source):
                blank(i)
                blank(i + 1)
                i += 2
            else:
                quoted = source[i] != '"'
                blank(i)
                i += 1
        elif pair == "/-":
            depth = 1
            blank(i)
            blank(i + 1)
            i += 2
        elif pair == "--":
            while i < len(source) and source[i] != "\n":
                blank(i)
                i += 1
        elif source[i] == '"':
            quoted = True
            blank(i)
            i += 1
        else:
            i += 1
    return "".join(out)


def declarations(path, source):
    for m in DECL.finditer(mask(source)):
        kind = m["kind"]
        mods = m["modifiers"].split()
        name = m["name"]
        # Anonymous examples and instances are not named declarations.
        if kind == "example" or (kind == "instance" and name in {"where", None}):
            name = None
        role = REVIEWED.get(path, {}).get(name)
        if role is None and kind in {"theorem", "lemma"}:
            if "private" in mods:
                role = "auxiliary candidate"
            elif kind == "lemma":
                role = "lemma (syntax)"
            else:
                role = "unclassified proof"
        yield {
            "path": path,
            "line": source.count("\n", 0, m.start("kind")) + 1,
            "name": name,
            "kind": kind,
            "modifiers": mods,
            "visibility": "private" if "private" in mods else "not private",
            "role": role or kind,
            "reviewed": name in REVIEWED.get(path, {}),
        }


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


def collect(root):
    paths = [p for directory in ("GIR",)
             for p in (root / directory).rglob("*.lean")]
    if (root / "GIR.lean").is_file():
        paths.append(root / "GIR.lean")
    return [d for p in sorted(paths)
            for d in declarations(p.relative_to(root).as_posix(),
                                  p.read_text(encoding="utf-8"))]


def validate(rows):
    errors = []
    for path, entries in REVIEWED.items():
        for name, role in entries.items():
            matches = [d for d in rows if d["path"] == path and d["name"] == name]
            if len(matches) != 1:
                errors.append(f"{path}: {name}: expected one declaration, found {len(matches)}")
                continue
            d = matches[0]
            expected = {"theorem", "lemma"} if role in PROOF_ROLES else {"def", "abbrev"}
            if d["kind"] not in expected or d["visibility"] == "private":
                errors.append(f"{path}: {name}: incompatible kind or visibility for {role}")
            if role == "noncomputable witness" and "noncomputable" not in d["modifiers"]:
                errors.append(f"{path}: {name}: expected noncomputable witness; review changed role")
            if role == "executable construction" and "noncomputable" in d["modifiers"]:
                errors.append(f"{path}: {name}: construction explicitly noncomputable")
    return errors


def self_test():
    text = (
        "/- theorem bogus : True := trivial\n"
        "   /- lemma nested : True := trivial -/ -/\n"
        "def s := \"-- theorem bogus\"\n"
        "-- theorem ignored : True := trivial\n"
        "@[simp] private lemma helper : True := trivial\n"
        "noncomputable def witness : Nat := 1\n"
        "theorem result : True := trivial\n"
        "example : True := trivial\n"
    )
    rows = list(declarations("test.lean", text))
    assert [(d["name"], d["kind"], d["line"]) for d in rows] == [
        ("s", "def", 3), ("helper", "lemma", 5), ("witness", "def", 6),
        ("result", "theorem", 7), (None, "example", 8),
    ]
    assert rows[1]["visibility"] == "private"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="validate reviewed roles")
    parser.add_argument("--json", action="store_true", help="emit declarations and blueprint links")
    args = parser.parse_args()
    self_test()
    rows = collect(ROOT)
    errors = validate(rows)
    if args.check and errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps({"declarations": rows, "blueprint": list(blueprint(ROOT))},
                         ensure_ascii=False, indent=2))
    else:
        print(f"{len(rows)} source declarations; {sum(d['reviewed'] for d in rows)} reviewed roles")
        for role, count in sorted(Counter(d["role"] for d in rows).items()):
            print(f"{count:6}  {role}")
        if errors:
            print("\n".join(errors), file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
