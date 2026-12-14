"""Resolve the Lake workspace once; project replay inputs from its configuration.

The previous source catalog is a migration coverage guard, not a second
authority for replay commands. Reject every unsupported configuration rather
than silently approximating Lake's invocation.
"""
import json
from pathlib import Path
import subprocess
import tempfile

from .project import Module, ModuleCatalog


def load_workspace(root):
    helper = Path(__file__).resolve().parent / "lean/LakeWorkspace.lean"
    # Lean 4.36's interpreter cannot reach Lake's private native loader
    # initializers for a Lean DSL configuration without the pinned dynlib.
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"],
                                         cwd=root, text=True).strip()).resolve()
    libraries = [prefix / "lib/lean" / name
                 for name in ("libLake_shared.so", "libLake_shared.dylib", "Lake_shared.dll")]
    available = [path for path in libraries if path.is_file()]
    if len(available) != 1:
        raise RuntimeError("expected one pinned Lake shared library")
    with tempfile.TemporaryDirectory(prefix="lean-lake-workspace-") as tmp:
        output = Path(tmp) / "workspace.json"
        result = subprocess.run(["lake", "env", "lean", "--load-dynlib=" + str(available[0]),
                                 "--run", str(helper), str(output)], cwd=root,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            raise RuntimeError("Lake workspace inspection failed:\n" + result.stdout)
        return json.loads(output.read_text())


class ResolvedWorkspace(ModuleCatalog):
    """Lake-derived replay catalog, guarded by the previously qualified scope."""

    def __init__(self, previous, workspace):
        self.root, self.manifest = previous.root, previous.manifest
        expected = previous.qualification_modules()
        self.modules = {}
        libraries = [row["name"] for row in workspace["libraries"]]
        if not libraries or len(libraries) != len(set(libraries)):
            raise ValueError("empty or ambiguous Lake library inventory")
        self.targets = tuple(sorted(libraries))

        def local_path(value):
            path = self.root / value
            if path.resolve() != path or not path.is_relative_to(self.root):
                raise ValueError("unsupported Lake workspace path: " + str(path))
            return path

        for row in workspace["modules"]:
            name = row["name"]
            if name in self.modules or name not in expected:
                raise ValueError("unexpected or ambiguous Lake module: " + name)
            old = expected[name]
            if row["library"] not in libraries:
                raise ValueError("unknown Lake library: " + row["library"])
            source, source_root = local_path(row["source"]), local_path(row["source_root"])
            if (source, source_root) != (old.path, old.source_root):
                raise ValueError("Lake source identity mismatch: " + name)
            self.read_source(source)
            for field in ("lean_args", "weak_lean_args", "plugins", "dynlibs",
                          "precompile_imports", "requires_module_system",
                          "allow_non_modules", "allow_import_all"):
                if row[field]:
                    raise ValueError("unsupported Lake configuration: " + name + ": " + field)
            options = tuple(sorted("-D" + key + "=" + json.dumps(value, ensure_ascii=False)
                                   for key, value in row["options"].items()))
            if options != tuple(sorted(old.options)):
                raise ValueError("Lake replay option mismatch: " + name)
            # Lean's header parser may add an implicit Init import. It is
            # already supplied by Lean and is not a source-level dependency.
            imports = tuple(dep for dep in row["imports"]
                            if dep != "Init" or dep in old.imports)
            if set(imports) != set(old.imports):
                raise ValueError("Lake import coverage mismatch: " + name)
            self.modules[name] = Module(name, source, source_root, options, old.owner, imports)
        if self.modules.keys() != expected.keys():
            missing = expected.keys() - self.modules.keys()
            raise ValueError("missing Lake qualification modules: " + ", ".join(sorted(missing)))
        self.graph()

    def qualification_modules(self):
        return dict(sorted(self.modules.items()))


def resolve_workspace(previous):
    resolved = ResolvedWorkspace(previous, load_workspace(previous.root))
    if previous.manifest is not None:
        previous.manifest.validate_current()
    return resolved
