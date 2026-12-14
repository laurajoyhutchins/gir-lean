"""Consume the native Lake workspace inventory, without reconstructing it."""
import json
from pathlib import Path
import subprocess
import tempfile

from .project import Module, ModuleCatalog, module_name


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
    """Native module catalog; captured source paths enforce coverage independently."""

    def __init__(self, root, manifest, workspace, sources, *, check_options=None):
        self.root, self.manifest = Path(root).resolve(), manifest
        expected = set(sources)
        if not expected:
            raise ValueError("empty qualification source scope")
        self.modules = {}
        seen_sources = set()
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
            name, owner = row["name"], row["library"]
            if name in self.modules:
                raise ValueError("ambiguous Lake module: " + name)
            if owner not in libraries:
                raise ValueError("unknown Lake library: " + owner)
            source, source_root = local_path(row["source"]), local_path(row["source_root"])
            relative = source.relative_to(self.root).as_posix()
            if (relative not in expected or relative in seen_sources
                    or not source.is_relative_to(source_root)
                    or module_name(source, source_root) != name):
                raise ValueError("Lake source identity mismatch: " + name)
            if manifest is not None and relative not in manifest.tracked:
                raise ValueError("untracked Lake module: " + relative)
            self.read_source(source)
            for field in ("lean_args", "weak_lean_args", "plugins", "dynlibs",
                          "precompile_imports", "requires_module_system",
                          "allow_non_modules", "allow_import_all"):
                if row[field]:
                    raise ValueError("unsupported Lake configuration: " + name + ": " + field)
            options = tuple(sorted("-D" + key + "=" + json.dumps(value, ensure_ascii=False)
                                   for key, value in row["options"].items()))
            if check_options is not None:
                check_options(name, owner, options)
            seen_sources.add(relative)
            self.modules[name] = Module(name, source, source_root, options, owner,
                                        tuple(row["imports"]))
        if seen_sources != expected:
            raise ValueError("missing Lake qualification sources: " +
                             ", ".join(sorted(expected - seen_sources)))
        self.graph()

    def qualification_modules(self):
        return dict(sorted(self.modules.items()))


def resolve_workspace(root, manifest, sources, *, check_options=None):
    resolved = ResolvedWorkspace(root, manifest, load_workspace(root), sources,
                                 check_options=check_options)
    if manifest is not None:
        manifest.validate_current()
    return resolved
