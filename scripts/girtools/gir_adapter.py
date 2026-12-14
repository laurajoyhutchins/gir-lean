"""GIR's acceptance policy, outside the generic replay engine."""
import subprocess
import sys

from .project import ROOT, Project
from .preflight import Preflight
from .input_manifest import gir_policy
from .build import standalone_targets
from lean_verification.axioms import validate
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
        return Project(manifest=manifest)

    def preflight(self, project, obligations, manifest):
        Preflight(project, obligations, manifest).run()

    def targets(self):
        return standalone_targets()

    def validate_package(self, log):
        validate([log])

    def before_audit(self, obligations, env):
        output = obligations.run("executable-fixtures", [m for m, _ in select_fixtures()],
                                 lambda: run_fixtures(env=env, capture=True) or "")
        return output

    def after_audit(self, obligations, env):
        def blueprint():
            result = subprocess.run([sys.executable, str(ROOT / "blueprint/checks/check_declarations.py"),
                                     "--replay"], env=env, check=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(result.stdout, end="", flush=True)
            return result.stdout
        obligations.run("blueprint-links", ["GIR"], blueprint)

    def revision(self):
        return complexity.clean_revision()

    def report(self, env, revision, cache, obligations):
        return complexity.replay_prepared(env, revision, cache.keys, len(cache.missing),
                                          len(cache.valid), obligations=obligations)
