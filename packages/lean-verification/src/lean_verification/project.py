"""Canonical logical module inventory and Lean import-header parsing."""
from dataclasses import dataclass, replace
from pathlib import Path
import json
import subprocess


def inspect_headers(sources, *, root=None):
    """Batch the pinned Lean grammar; there is no Python import parser."""
    from .replay_cache import native_executable, native_call
    if not sources:
        return {}
    native = native_executable()
    if native is None:
        from .lean_helper import helper_command
        helper = Path(__file__).resolve().parent / "lean/WorkspaceExport.lean"
        with helper_command(helper, "header-details", root=root) as (command, env):
            result = subprocess.run(command, cwd=root, env=env,
                                    input=json.dumps(sources) + "\n", text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if result.returncode:
            raise ValueError("invalid Lean import header: " + result.stderr + result.stdout)
        headers = json.loads(result.stdout)
    else:
        try:
            headers = native_call(native, dict(operation="header-details",
                sources=[dict(name=name, source=source) for name, source in sources.items()]))
        except subprocess.CalledProcessError as exc:
            raise ValueError("invalid Lean import header") from exc
    if set(headers) != set(sources):
        raise RuntimeError("native import header coverage mismatch")
    if any(not isinstance(row, dict) or set(row) != {"imports", "umbrella"}
           or type(row["umbrella"]) is not bool or not isinstance(row["imports"], list)
           or any(not isinstance(n, str) or not n for n in row["imports"])
           for row in headers.values()):
        raise ValueError("invalid Lean header inventory")
    return headers


def parse_headers(sources, *, root=None):
    return {name: tuple(row["imports"]) for name, row in inspect_headers(sources, root=root).items()}


def imports(source):
    return iter(parse_headers({"source": source})["source"])


def module_name(path, source_root=None):
    path = Path(path)
    if source_root is not None:
        path = path.relative_to(source_root)
    return ".".join(path.with_suffix("").parts)


@dataclass(frozen=True)
class Module:
    name: str
    path: Path
    source_root: Path
    options: tuple
    owner: str
    imports: tuple


class ModuleCatalog:
    def read_source(self, path):
        if self.manifest is None:
            return path.read_text()
        import hashlib
        data = path.read_bytes()
        relative = path.relative_to(self.root).as_posix()
        if hashlib.sha256(data).hexdigest() != self.manifest.files.get(relative):
            raise RuntimeError("source changed after input capture: " + relative)
        return data.decode("utf-8")

    def load_imports(self):
        """Read captured bytes once and parse all headers in a single native call."""
        sources = {name: self.read_source(module.path) for name, module in self.modules.items()}
        self.header_details = inspect_headers(sources, root=self.root)
        self.modules = {name: replace(module, imports=tuple(self.header_details[name]["imports"]))
                        for name, module in self.modules.items()}

    def owned(self, *owners):
        return {name: module for name, module in self.modules.items() if module.owner in owners}

    def graph(self, modules=None):
        if modules is None:
            modules = self.modules
            local_families = {name.split(".")[0] for name in modules}
            for name, mod in modules.items():
                for dep in mod.imports:
                    if dep.split(".")[0] in local_families and dep not in modules:
                        raise ValueError(f"Missing local dependency: {name} -> {dep}")
        return {name: sorted({dep for dep in mod.imports if dep in modules})
                for name, mod in modules.items()}
