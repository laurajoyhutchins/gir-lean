"""Check cached dependency worktrees against the committed Lake lockfile."""
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()


def check():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages = ROOT / manifest["packagesDir"]
    if packages != ROOT / ".lake/packages":
        raise SystemExit("Unexpected Lake package directory")
    for pkg in manifest["packages"]:
        name, rev = pkg["name"], pkg["rev"]
        if pkg["type"] != "git" or not re.fullmatch(r"[A-Za-z0-9_-]+", name):
            raise SystemExit(f"Unsupported cached package: {name}")
        if not re.fullmatch(r"[0-9a-f]{40}", rev):
            raise SystemExit(f"Unpinned dependency: {name}")
        path = packages / name
        if not path.is_dir() or path.is_symlink():
            raise SystemExit(f"Missing dependency checkout: {name}")
        if git(path, "rev-parse", "--show-toplevel") != str(path.resolve()):
            raise SystemExit(f"Unexpected dependency worktree: {name}")
        if git(path, "rev-parse", "HEAD") != rev:
            raise SystemExit(f"Dependency revision mismatch: {name}")
        if git(path, "status", "--porcelain", "--untracked-files=no"):
            raise SystemExit(f"Modified tracked dependency sources: {name}")
    print(f"Validated {len(manifest['packages'])} pinned dependency worktrees")


if __name__ == "__main__":
    check()
