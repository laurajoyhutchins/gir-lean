"""Explicit configuration for a Lean package.

No project name or theorem is inferred. The default policy qualifies every
selected module and audits all of its visible declarations against the
standard foundational axiom allowlist.
"""
import json
from pathlib import Path
import re
import subprocess

from .project import ModuleCatalog, Module, imports, module_name
from .replay_cache import digest
from .certificates import certificate

NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
OPTION = re.compile(r"-D(?:autoImplicit|relaxedAutoImplicit)=(?:true|false)|-D(?:maxHeartbeats|maxRecDepth)=[0-9]+")


class ConfiguredProject(ModuleCatalog):
    def __init__(self, root, manifest):
        self.root, self.manifest, self.modules = root, manifest, {}
        self.config = json.loads(self.read_source(root / "lean-verification.json"))
        if not isinstance(self.config, dict) or set(self.config) != {"libraries", "targets"}:
            raise ValueError("configuration requires libraries and targets")
        libraries = self.config["libraries"]
        if not isinstance(libraries, list) or not libraries:
            raise ValueError("empty qualification libraries")
        for library in libraries:
            if not isinstance(library, dict) or set(library) - {"source_dir", "globs", "options"}:
                raise ValueError("invalid library configuration")
            source = root / library.get("source_dir", ".")
            source = source.resolve()
            if not source.is_relative_to(root) or not source.is_dir():
                raise ValueError("invalid source directory")
            options = library.get("options", [])
            if not isinstance(options, list) or any(not isinstance(o, str) or not OPTION.fullmatch(o) for o in options):
                raise ValueError("unsupported Lean option (only elaboration limits and implicit options)")
            globs = library.get("globs")
            if not isinstance(globs, list) or not globs:
                raise ValueError("missing module globs")
            paths = set()
            for pattern in globs:
                if (not isinstance(pattern, str) or Path(pattern).is_absolute()
                        or ".." in Path(pattern).parts):
                    raise ValueError("invalid module glob")
                matched = set(source.glob(pattern))
                if not matched:
                    raise ValueError("module glob matched nothing: " + pattern)
                paths.update(matched)
            for path in sorted(paths):
                if not path.is_file() or path.suffix != ".lean" or path.resolve() != path:
                    raise ValueError("unsupported module path: " + str(path))
                name = module_name(path, source)
                if (not NAME.fullmatch(name) or name in self.modules
                        or name.split(".")[0] in {"Init", "Lean", "Std", "Lake"}):
                    raise ValueError("invalid or duplicate module: " + name)
                self.modules[name] = Module(name, path, source, ("-DwarningAsError=true", *options),
                                            str(source.relative_to(root)),
                                            tuple(imports(self.read_source(path))))
        if not self.modules:
            raise ValueError("empty qualification scope")
        # Reject a tracked project Lean file not selected by the configured
        # libraries, except Lake's configuration. Narrower scope must not
        # silently appear as complete package qualification.
        selected = {m.path.relative_to(root).as_posix() for m in self.modules.values()}
        missing = set(manifest.source) - selected - {"lakefile.lean"}
        if missing:
            raise ValueError("unregistered Lean sources: " + ", ".join(sorted(missing)))
        self.graph()

    def qualification_modules(self):
        return dict(sorted(self.modules.items()))


class GenericAdapter:
    def __init__(self, root):
        self.root = Path(root).resolve()
        self.cache = self.root / ".lake/lean-verification/evidence"
        self.config = None

    def project(self, manifest):
        project = ConfiguredProject(self.root, manifest)
        self.config = project.config
        return project

    def targets(self):
        targets = self.config["targets"]
        if not isinstance(targets, list) or not targets or any(
                not isinstance(t, str) or not NAME.fullmatch(t) for t in targets):
            raise ValueError("configure standalone Lake targets")
        return targets

    def preflight(self, project, obligations, manifest):
        self.targets()
        # Source discovery and graph validation were performed on captured
        # bytes by ConfiguredProject, including completeness of the inventory.
        obligations.run_input("source-policy", [manifest.tool_key, manifest.source_key],
                              lambda: "Validated configured Lean source inventory")

    def validate_package(self, log):
        from .replay import BAD
        if BAD.search(log.read_text()):
            raise ValueError("unqualified standalone build output")

    def before_audit(self, obligations, env):
        return ""

    def after_audit(self, obligations, env):
        pass

    def revision(self):
        def git(*args):
            return subprocess.check_output(["git", "-C", str(self.root), *args], text=True).strip()
        if git("status", "--porcelain", "--untracked-files=no"):
            raise ValueError("report requires a clean tracked checkout")
        return git("rev-parse", "HEAD^{commit}")

    def report(self, env, revision, cache, obligations):
        if self.revision() != revision:
            raise ValueError("checkout changed before report")
        return certificate("verification-report",
                           {"revision": revision, "scope": "configured Lean project"},
                           {"verification": {"fresh_modules": len(cache.missing),
                                             "reused_modules": len(cache.valid),
                                             "module_identity": digest(cache.keys)}})
