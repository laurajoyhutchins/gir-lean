"""List the direct Mathlib roots of GIR, its tests, and its vendored sources."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)")
def imports(source):
    # Lean block comments nest. Strip comments before parsing the module header.
    depth = 0
    clean = []
    i = 0
    while i < len(source):
        token = source[i:i+2]
        if token == "/-":
            depth += 1
            i += 2
        elif token == "-/" and depth:
            depth -= 1
            i += 2
        elif depth:
            if source[i] == "\n":
                clean.append("\n")
            i += 1
        elif token == "--":
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        else:
            clean.append(source[i])
            i += 1
    for line in "".join(clean).splitlines():
        line = line.strip()
        if not line or line in {"module", "prelude"}:
            continue
        match = IMPORT.fullmatch(line)
        if not match:
            break
        yield match.group(1)

def mathlib_roots():
    files = [ROOT / "GIR.lean", ROOT / "GIRTests.lean", ROOT / "vendor" / "OAI.lean"]
    for directory in ("GIR", "GIRTests", "vendor/OAI", "vendor/anthropic", "research/contract"):
        files.extend((ROOT / directory).rglob("*.lean"))
    roots = set()
    for path in files:
        if not path.is_file():
            continue
        for module in imports(path.read_text()):
            if module == "Mathlib":
                raise SystemExit(f"Forbidden root Mathlib import: {path}")
            if module.startswith("Mathlib."):
                roots.add(module)
    if not roots:
        raise SystemExit("No Mathlib imports found; refusing an unscoped cache request")
    return sorted(roots)

if __name__ == "__main__":
    print("\n".join(mathlib_roots()))
