"""GIR source-coverage and acceptance policy over the native Lake workspace."""
from pathlib import Path
from lean_verification.project import imports, module_name
from lean_verification.workspace import ResolvedWorkspace, load_workspace

ROOT = Path(__file__).resolve().parents[2]


def qualification_sources(paths):
    """Independent source-coverage policy, not a compilation inventory."""
    if any(p.startswith("research/contract/") and p.endswith(".lean") for p in paths):
        raise ValueError("retired research contract source")
    return {p for p in paths if p.endswith(".lean") and (
        p in {"GIR.lean", "GIRTests.lean", "vendor/OAI.lean"}
        or p.startswith(("GIR/", "GIRTests/", "vendor/OAI/", "vendor/anthropic/")))}


def source_paths(root):
    # Scan only maintained source directories; dependency and build trees are
    # not part of the root package. Lake supplies all module names and options.
    paths = {p.relative_to(root).as_posix()
             for directory in ("GIR", "GIRTests", "vendor", "research/contract")
             for p in (root / directory).rglob("*.lean")}
    paths.update(p.name for p in root.glob("*.lean"))
    return qualification_sources(paths)


def check_options(name, owner, options):
    # These are fixed acceptance requirements, not build configuration.
    required = {
        "GIR": {"-DwarningAsError=true"},
        "GIRTests": {"-DwarningAsError=true"},
        "OAI": {"-DautoImplicit=false"},
        "AnthropicProbe": {"-DautoImplicit=false", "-DrelaxedAutoImplicit=false"},
    }
    if owner not in required or not required[owner] <= set(options):
        raise ValueError("Lake qualification option policy: " + name)


class Project(ResolvedWorkspace):
    def __init__(self, root=ROOT, manifest=None):
        root = Path(root).resolve()
        sources = source_paths(root) if manifest is None else qualification_sources(manifest.source)
        super().__init__(root, manifest, load_workspace(root), sources,
                         check_options=check_options)
        if manifest is not None:
            manifest.validate_current()

    def mathlib_roots(self):
        roots = set()
        for mod in self.modules.values():
            if "Mathlib" in mod.imports:
                raise SystemExit(f"Forbidden root Mathlib import: {mod.path}")
            roots.update(dep for dep in mod.imports if dep.startswith("Mathlib."))
        if not roots:
            raise SystemExit("No Mathlib imports found; refusing an unscoped cache request")
        return sorted(roots)


def mathlib_roots():
    return Project().mathlib_roots()


def main():
    print("\n".join(mathlib_roots()))
