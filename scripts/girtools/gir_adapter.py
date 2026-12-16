"""GIR's acceptance policy, outside the generic replay engine."""
import subprocess
import sys

from .project import ROOT, Project
from .preflight import Preflight
from .input_manifest import gir_policy
from lean_verification.axioms import validate
from lean_verification.replay_cache import run_command
from .fixtures import run_fixtures, select_fixtures
from . import complexity
from .config import get, replay_jobs
import os


class GIRAdapter:
    root = ROOT
    cache = ROOT / ".lake/gir-replay-cache"
    manifest_policy = staticmethod(gir_policy)
    build_log_name = "gir-build.log"

    def replay_jobs(self):
        return replay_jobs()

    telemetry_seed = ROOT / "scripts/telemetry/history.json"

    def memory_reserve_mib(self):
        return get("replay", "memory_reserve_mib")

    def history_limit(self, fresh, standalone):
        return get("replay", "incremental_history_limit"
                   if not fresh and os.environ.get("GITHUB_ACTIONS") == "true"
                   else "history_limit")

    def project(self, manifest):
        self.workspace = Project(self.root, manifest)
        return self.workspace

    def preflight(self, project, obligations, manifest):
        Preflight(project, obligations, manifest).run()

    def targets(self):
        return list(self.workspace.targets)

    def validate_package(self, log):
        validate([log])

    def before_audit(self, obligations, env):
        output = obligations.run("executable-fixtures", [m for m, _ in select_fixtures()],
                                 lambda: run_fixtures(env=env, capture=True) or "")
        return output

    def after_audit(self, obligations, env):
        def blueprint():
            output = run_command([sys.executable, str(ROOT / "blueprint/checks/check_declarations.py"),
                                  "--replay"], cwd=ROOT, env=env)
            from declaration_inventory import check_reviewed
            output += check_reviewed(self.workspace, env=env)
            print(output, end="", flush=True)
            return output
        obligations.run("blueprint-links", ["GIR"], blueprint)

    def revision(self):
        return complexity.clean_revision()

    def report(self, env, revision, cache, obligations):
        return complexity.replay_prepared(env, revision, cache.keys, len(cache.missing),
                                          len(cache.valid), obligations=obligations)
