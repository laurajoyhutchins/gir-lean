"""Materialize the minimal pinned upstream import closure in an isolated Lake project.

No dependency on the historical ETH repository is required at replay time.
Use --upstream to reuse a local git checkout of openai/math.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
GIR = HERE.parents[1]
SPEC = json.loads((HERE / "sources.json").read_text())
PIN = SPEC["upstream"]["commit"]
MATHLIB = SPEC["upstream"]["mathlib"]


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def write(out, path, data):
    dst = out / path
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(data)


def materialize(upstream, out):
    if git(upstream, "rev-parse", PIN + "^{commit}").decode().strip() != PIN:
        raise SystemExit("wrong source revision")
    upstream_manifest = json.loads(git(upstream, "show", PIN + ":lean/lake-manifest.json"))
    mathlib = next(p for p in upstream_manifest["packages"] if p["name"] == "mathlib")
    if mathlib["rev"] != MATHLIB:
        raise SystemExit("Mathlib pin differs from upstream manifest")
    if git(upstream, "show", PIN + ":lean/lean-toolchain") != (GIR / "lean-toolchain").read_bytes():
        raise SystemExit("Lean toolchain differs from upstream pin")
    seen = {}
    active = set()
    roots = SPEC["upstream"]["roots"]
    order = []

    def visit(module):
        if module in active:
            raise SystemExit("cyclic upstream import: " + module)
        if module in seen:
            return
        if not re.fullmatch(r"OAI(?:\.[A-Za-z0-9_]+)+", module):
            raise SystemExit("unrecognized upstream module: " + module)
        active.add(module)
        path = "lean/" + module.replace(".", "/") + ".lean"
        data = git(upstream, "show", PIN + ":" + path)
        sha = git(upstream, "rev-parse", PIN + ":" + path).decode().strip()
        if blob(data) != sha:
            raise SystemExit("blob mismatch: " + path)
        if path in roots:
            if sha != roots[path] or data != (HERE / "upstream" / path).read_bytes():
                raise SystemExit("checked-in root differs from pin: " + path)
        # Lean import declarations in the recovered sources use one module per line.
        # Reject unknown external module names rather than pulling arbitrary packages.
        for line in data.decode("utf-8").splitlines():
            match = re.match(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)\s*(?:--.*)?$", line)
            if match:
                dep = match.group(1)
                if dep.startswith("OAI."):
                    visit(dep)
                elif dep.split(".")[0] not in {"Mathlib", "Lean", "Std", "Init", "Batteries", "Aesop", "Qq"}:
                    raise SystemExit("unexpected direct dependency: " + module + " -> " + dep)
            elif re.match(r"^\s*(?:public\s+)?import\s+", line):
                raise SystemExit("unhandled import syntax: " + line)
        write(out, path.removeprefix("lean/"), data)
        seen[module] = sha
        active.remove(module)
        order.append(module)

    for path in roots:
        visit(path.removeprefix("lean/").removesuffix(".lean").replace("/", "."))
    license_data = git(upstream, "show", PIN + ":LICENSE")
    if license_data != (HERE / "upstream/LICENSE").read_bytes():
        raise SystemExit("upstream license differs from pin")
    write(out, "LICENSE.openai-math", license_data)
    old = HERE / "Recovery/ConstructiveDFS.lean"
    if blob(old.read_bytes()) != SPEC["historical"]["blob"]:
        raise SystemExit("historical callback blob mismatch")
    shutil.copytree(HERE / "Recovery", out / "Recovery")
    shutil.copy2(HERE / "Recovery.lean", out / "Recovery.lean")
    shutil.copy2(GIR / "LICENSE", out / "LICENSE")
    write(out, "GIR/CSP/Instance.lean", (GIR / "GIR/CSP/Instance.lean").read_bytes())
    write(out, "GIR/SAT/Reduction.lean", (GIR / "GIR/SAT/Reduction.lean").read_bytes())
    write(out, "lean-toolchain", (GIR / "lean-toolchain").read_bytes())
    lakefile = (
        'import Lake\nopen Lake DSL\npackage recovery\n'
        'require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "' + MATHLIB + '"\n'
        'lean_lib OAI where\n  leanOptions := #[⟨' + chr(96) + 'autoImplicit, false⟩]\n'
        'lean_lib GIR\n@[default_target]\nlean_lib Recovery\n'
    )
    write(out, "OAI.lean", ("\n".join("import " + m for m in order) + "\n").encode())
    write(out, "GIR.lean", b"import GIR.CSP.Instance\n")
    write(out, "lakefile.lean", lakefile.encode())
    write(out, "source-closure.json", (json.dumps({"commit": PIN, "mathlib": MATHLIB, "modules": seen, "order": order}, indent=2) + "\n").encode())
    print("Materialized", len(seen), "upstream modules. Kernel verification has not run.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--upstream", type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    if out.exists():
        raise SystemExit("output must not exist")
    out.mkdir(parents=True)
    if args.upstream:
        materialize(args.upstream.resolve(), out)
    else:
        with tempfile.TemporaryDirectory(prefix="gir-upstream-") as tmp:
            repo = Path(tmp)
            subprocess.run(["git", "init", "-q", str(repo)], check=True)
            git(repo, "remote", "add", "origin", SPEC["upstream"]["repo"])
            git(repo, "config", "remote.origin.promisor", "true")
            git(repo, "config", "remote.origin.partialclonefilter", "blob:none")
            git(repo, "fetch", "--depth=1", "--filter=blob:none", "origin", PIN)
            materialize(repo, out)


if __name__ == "__main__":
    main()
