"""Generic verification policy over the elaborated root Lake package."""
from pathlib import Path
import subprocess

from .workspace import resolve_workspace
from .replay_cache import digest
from .certificates import certificate


class GenericAdapter:
    def __init__(self, root):
        self.root = Path(root).resolve()
        self.cache = self.root / ".lake/lean-verification/evidence"
        self.workspace = None

    def project(self, manifest):
        self.workspace = resolve_workspace(
            self.root, manifest, manifest.source - {"lakefile.lean"}, generic=True)
        return self.workspace

    def targets(self):
        return list(self.workspace.targets)

    def preflight(self, project, obligations, manifest):
        self.targets()
        # Native discovery and captured source coverage precede qualification.
        obligations.run_input("source-policy", [manifest.tool_key, manifest.source_key],
                              lambda: "Validated Lake source inventory")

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
