"""GIR module inventory and package-specific scope."""
from pathlib import Path
import re
from lean_verification.project import Module, ModuleCatalog, imports, module_name
from lean_verification.graph import reachable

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
                                        tuple(imports(self.read_source(path))))

        for name in ("GIR", "GIRTests"):
            register(root / (name + ".lean"), root, ("-DwarningAsError=true",), name)
            for path in sorted((root / name).rglob("*.lean")):
                register(path, root, ("-DwarningAsError=true",), name)
        vendor = root / "vendor"
        oai_options = ("-DautoImplicit=false",)
        register(vendor / "OAI.lean", vendor, oai_options, "OAI")
        for path in sorted((vendor / "OAI").rglob("*.lean")):
            register(path, vendor, oai_options, "OAI")
        for directory, options, owner in (
            (vendor / "anthropic", ("-DautoImplicit=false", "-DrelaxedAutoImplicit=false"), "Anthropic"),
            (root / "research/contract", (), "contract"),
        ):
            for path in sorted(directory.rglob("*.lean")):
                register(path, directory, options, owner)

    def qualification_modules(self):
        """Source modules registered in the package, plus their local prerequisites.

        Contract research files may exist outside the active Lake library.
        Read its explicit roots rather than assuming every .lean file is built.
        """
        lake = self.read_source(self.root / "lakefile.lean")
        contract = re.search(r"(?ms)^lean_lib GIRAcceptanceProbe where\s*\n(.*?)(?=^\S|\Z)", lake)
        if self.owned("contract") and not contract:
            raise ValueError("Missing registered contract library")
        roots = set(self.owned("GIR", "GIRTests", "OAI", "Anthropic"))
        if contract:
            declaration = re.search(r"roots\s*:=\s*#\[(.*?)\]", contract[1], re.S)
            if not declaration:
                raise ValueError("Missing explicit contract roots")
            entries = re.findall(r"`([A-Za-z_][A-Za-z0-9_.]*)", declaration[1])
            if not entries or any(name not in self.owned("contract") for name in entries):
                raise ValueError("Invalid registered contract root")
            roots.update(entries)
        selected = reachable(self.graph(), roots)
        return {name: self.modules[name] for name in sorted(selected)}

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
