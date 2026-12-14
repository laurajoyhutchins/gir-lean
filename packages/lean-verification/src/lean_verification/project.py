"""Canonical logical module inventory and Lean import-header parsing."""
from dataclasses import dataclass, replace
from pathlib import Path
import re
from .graph import reachable

IMPORT = re.compile(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)")
def imports(source):
    # Lean block comments nest. Strip comments before parsing the module header.
    depth = 0
    clean = []
    i = 0
    while i < len(source):
        token = source[i:i+2]
        if token == "/-":
            if depth == 0:
                clean.append(" ")
            depth += 1
            i += 2
        elif token == "-/" and depth:
            depth -= 1
            i += 2
        elif depth:
            if source[i] == "\n":
                clean.append("\n")
            i += 1
        elif token == "--":
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        else:
            clean.append(source[i])
            i += 1
    for line in "".join(clean).splitlines():
        line = line.strip()
        if not line or line in {"module", "prelude"}:
            continue
        match = IMPORT.fullmatch(line)
        if not match:
            if re.match(r"(?:(?:public|private|meta)\s+)*import\b", line):
                raise ValueError(f"Unsupported Lean import header: {line}")
            break
        yield match.group(1)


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
        from .replay_cache import native_executable, native_call
        native = native_executable()
        sources = {name: self.read_source(module.path) for name, module in self.modules.items()}
        if native is None:
            headers = {name: tuple(imports(source)) for name, source in sources.items()}
        else:
            headers = native_call(native, dict(operation="headers",
                sources=[dict(name=name, source=source) for name, source in sources.items()]))
            if set(headers) != set(self.modules):
                raise RuntimeError("native import header coverage mismatch")
        self.modules = {name: replace(module, imports=tuple(headers[name]))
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
