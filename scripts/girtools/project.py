"""GIR module inventory and package-specific scope."""
from pathlib import Path
from lean_verification.project import Module, ModuleCatalog, imports, module_name

ROOT = Path(__file__).resolve().parents[2]


class Project(ModuleCatalog):
    def __init__(self, root=ROOT, manifest=None):
        self.root = Path(root).resolve()
        self.manifest = manifest
        self.modules = {}
        root = self.root

        def register(path, source_root, options, owner):
            name = module_name(path, source_root)
            if name in self.modules:
                raise ValueError(f"Duplicate local module: {name}")
            if not path.is_file():
                raise ValueError(f"Missing local module: {path}")
            self.modules[name] = Module(name, path, source_root, options, owner,
                                        ())

        for name in ("GIR", "GIRTests"):
            register(root / (name + ".lean"), root, ("-DwarningAsError=true",), name)
            for path in sorted((root / name).rglob("*.lean")):
                register(path, root, ("-DwarningAsError=true",), name)
        vendor = root / "vendor"
        oai_options = ("-DautoImplicit=false",)
        register(vendor / "OAI.lean", vendor, oai_options, "OAI")
        for path in sorted((vendor / "OAI").rglob("*.lean")):
            register(path, vendor, oai_options, "OAI")
        directory = vendor / "anthropic"
        for path in sorted(directory.rglob("*.lean")):
            register(path, directory, ("-DautoImplicit=false", "-DrelaxedAutoImplicit=false"),
                     "Anthropic")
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
