"""Resolve linked declaration names against the built public Lean library."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
pattern = re.compile(r"\\lean\{([^}]+)\}")
names = sorted({name.strip() for path in (ROOT / "blueprint/src/chapters").glob("*.tex")
                for match in pattern.findall(path.read_text())
                for name in match.split(",")})
if not names or any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", n) for n in names):
    raise SystemExit("Missing or malformed declaration links")
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "BlueprintLinks.lean"
    path.write_text("import GIR\n" + "\n".join(
        f"#check {name}\n#print axioms {name}" for name in names) + "\n")
    result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                            text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(result.stdout)
    if result.returncode or "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
        raise SystemExit("Declaration resolution or axiom check failed")
print(f"Checked {len(names)} declaration links (not statement equivalence).")
