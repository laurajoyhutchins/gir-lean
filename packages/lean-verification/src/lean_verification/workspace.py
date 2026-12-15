"""Consume the native Lake workspace inventory, without reconstructing it."""
import json
import re
from pathlib import Path
import subprocess
import tempfile

from .project import Module, ModuleCatalog, module_name


def load_workspace(root, *, generic=False):
    from .lean_helper import helper_command
    helper = Path(__file__).resolve().parent / "lean/WorkspaceExport.lean"
    with tempfile.TemporaryDirectory(prefix="lean-lake-workspace-") as tmp:
        output = Path(tmp) / "workspace.json"
        args = [str(output), *(["generic"] if generic else [])]
        with helper_command(helper, *args, root=root) as (command, env):
            result = subprocess.run(command, cwd=root, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            raise RuntimeError("Lake workspace inspection failed:\n" + result.stdout)
        return json.loads(output.read_text())


class ResolvedWorkspace(ModuleCatalog):
    """Native module catalog; captured source paths enforce coverage independently."""

    def __init__(self, root, manifest, workspace, sources, *, check_options=None, generic=False):
        self.root, self.manifest = Path(root).resolve(), manifest
        expected = set(sources)
        if not expected:
            raise ValueError("empty qualification source scope")
        self.modules = {}
        self.header_details = {}
        self.actual_options = {}
        seen_sources = set()
        libraries = [row["name"] for row in workspace["libraries"]]
        valid_name = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*").fullmatch
        if (not libraries or len(libraries) != len(set(libraries))
                or not all(valid_name(name) for name in libraries)):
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
            if not valid_name(name) or name.split('.')[0] in {'Init', 'Lean', 'Std', 'Lake'}:
                raise ValueError("unsupported local module name: " + name)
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
            self.actual_options[name] = options
            if generic:
                options = tuple(row["verification_options"])
            if check_options is not None:
                check_options(name, owner, options)
            # Older synthetic inventory fixtures need not classify import-only roots.
            umbrella = row.get("umbrella", False)
            if type(umbrella) is not bool:
                raise ValueError("invalid Lake header classification: " + name)
            self.header_details[name] = {"imports": row["imports"], "umbrella": umbrella}
            seen_sources.add(relative)
            self.modules[name] = Module(name, source, source_root, options, owner,
                                        tuple(row["imports"]))
        if seen_sources != expected:
            raise ValueError("missing Lake qualification sources: " +
                             ", ".join(sorted(expected - seen_sources)))
        self.graph()

    def qualification_modules(self):
        return dict(sorted(self.modules.items()))


def resolve_workspace(root, manifest, sources, *, check_options=None, generic=False):
    resolved = ResolvedWorkspace(root, manifest, load_workspace(root, generic=generic), sources,
                                 check_options=check_options, generic=generic)
    if manifest is not None:
        manifest.validate_current()
    return resolved
