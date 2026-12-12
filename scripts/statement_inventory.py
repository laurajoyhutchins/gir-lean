"""Export the elaborated first-party statement inventory as JSON Lines.

Run after building the exact source revision (see docs/statement-naming.md).
No replay, dependency audit, or changes to proof code are performed.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CONTRACT = ("FrozenContract", "ContractInput", "FinalAcceptance",
            "RawCounter", "ContractGIRBridge")


def modules(root=ROOT):
    return sorted({"GIR", *(".".join(p.relative_to(root).with_suffix("").parts)
                            for p in (root / "GIR").rglob("*.lean")),
                   *CONTRACT})


def main():
    imports = modules()
    revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(
        ["git", "status", "--porcelain"], cwd=ROOT, text=True).strip())
    with tempfile.TemporaryDirectory(prefix="gir-statements-") as tmp:
        entry = Path(tmp) / "StatementInventory.lean"
        entry.write_text("".join(f"import {m}\n" for m in imports) +
                         (ROOT / "scripts/StatementInventory.lean").read_text())
        result = subprocess.run(
            ["lake", "env", "lean", str(entry)], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if result.returncode:
            sys.stderr.write(result.stdout + result.stderr)
            raise SystemExit(result.returncode)
    rows = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    if not rows or any(not {"module", "name", "kind", "privateName", "type"} <= r.keys()
                       for r in rows):
        raise SystemExit("Missing or malformed statement inventory")
    if len({r["name"] for r in rows}) != len(rows):
        raise SystemExit("Duplicate elaborated declaration names")
    print(json.dumps({"inventory": "first-party elaborated statements",
                      "revision": revision, "dirty": dirty,
                      "modules_requested": imports, "declaration_count": len(rows)}))
    for row in rows:
        print(json.dumps(row, ensure_ascii=False))


if __name__ == "__main__":
    main()
