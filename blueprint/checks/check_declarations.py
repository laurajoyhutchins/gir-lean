"""Resolve linked declaration names against the public theorem and explicit mathematical proof sources."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
pattern = re.compile(r"\\lean\{([^}]+)\}")
ALLOWED_AXIOMS = frozenset({'propext', 'Classical.choice', 'Quot.sound'})
names = sorted({name.strip() for path in (ROOT / "blueprint/src/chapters").glob("*.tex")
                for match in pattern.findall(path.read_text())
                for name in match.split(",")})
if not names or any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", n) for n in names):
    raise SystemExit("Missing or malformed declaration links")
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "BlueprintLinks.lean"
    # The manuscript also links supplemental exactness results, which are\n    # deliberately not dependencies of the public acceptance facade.\n    path.write_text("import GIR\nimport GIR.Results.ExactSparsification\n" + "\n".join(
        f"#check {name}\n#print axioms {name}" for name in names) + "\n")
    result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                            text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(result.stdout)
    if result.returncode or "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
        raise SystemExit("Declaration resolution or axiom check failed")
    for name in names:
        escaped = re.escape(name)
        report = re.search(r"^'" + escaped + r"' depends on axioms: \[([^\]]*)\]\s*$",
                           result.stdout, re.MULTILINE)
        if report:
            axioms = {a.strip() for a in report.group(1).split(",") if a.strip()}
        elif re.search(r"^'" + escaped + r"' does not depend on any axioms\s*$",
                       result.stdout, re.MULTILINE):
            axioms = set()
        else:
            raise SystemExit(f"Missing axiom report: {name}")
        unexpected = axioms - ALLOWED_AXIOMS
        if unexpected:
            raise SystemExit(f"Unexpected axioms in {name}: {sorted(unexpected)}")
print(f"Checked {len(names)} declaration links and their axiom allowlist (not statement equivalence).")
