"""Dependency-free source scan for bootstrap and static policy only."""
from pathlib import Path
from lean_verification.project import Module, ModuleCatalog, imports, module_name

ROOT = Path(__file__).resolve().parents[2]


def qualification_sources(manifest):
    """Independent source-coverage policy, not a compilation inventory."""
    paths = manifest.source
    if any(p.startswith("research/contract/") and p.endswith(".lean") for p in paths):
        raise ValueError("retired research contract source")
    return {p for p in paths if p.endswith(".lean") and (
        p in {"GIR.lean", "GIRTests.lean", "vendor/OAI.lean"}
        or p.startswith(("GIR/", "GIRTests/", "vendor/OAI/", "vendor/anthropic/")))}


class Project(ModuleCatalog):
    def __init__(self, root=ROOT, manifest=None):
        self.root = Path(root).resolve()
        self.manifest = manifest
        self.modules = {}
        root = self.root

        def register(path, source_root, owner):
            name = module_name(path, source_root)
            if name in self.modules:
                raise ValueError(f"Duplicate local module: {name}")
            if not path.is_file():
                raise ValueError(f"Missing local module: {path}")
            self.modules[name] = Module(name, path, source_root, (), owner,
                                        ())

        for name in ("GIR", "GIRTests"):
            register(root / (name + ".lean"), root, name)
            for path in sorted((root / name).rglob("*.lean")):
                register(path, root, name)
        vendor = root / "vendor"
        register(vendor / "OAI.lean", vendor, "OAI")
        for path in sorted((vendor / "OAI").rglob("*.lean")):
            register(path, vendor, "OAI")
        directory = vendor / "anthropic"
        for path in sorted(directory.rglob("*.lean")):
            register(path, directory, "Anthropic")
        if any((root / "research/contract").rglob("*.lean")):
            raise ValueError("retired research contract source")
        self.load_imports()

    def qualification_modules(self):
        """Conservative bootstrap coverage; Lake resolves replay inputs."""
        self.graph()
        return dict(sorted(self.modules.items()))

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
