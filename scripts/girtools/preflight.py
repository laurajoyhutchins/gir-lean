"""Input-keyed static verification, sharing the ordinary obligation bank.

Synthetic tooling tests use a smaller input domain than the mathematical
source validators. Unknown tests must be classified explicitly before caching.
"""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import os
import subprocess
import sys

from . import _ENGINE, boundaries, vendor
from lean_verification.replay_cache import digest
from .input_manifest import InputManifest, source_paths, hashes

STATIC_TESTS = ("test_certificates.py", "test_config.py", "test_config_snapshot.py", "test_toolchain.py", "test_metadata.py", "test_resources.py", "test_telemetry.py", "test_telemetry_archive.py", "test_project.py", "test_replay.py", "test_focused_targets.py",
                "test_acceptance_closure.py", "test_lean_quality.py",
                "test_live_verification.py", "test_obligations.py",
                "test_preflight.py", "test_external_preparation.py", "test_external_graph.py",
                "test_descent_transaction.py", "test_descent_loop.py", "test_grouped_preview.py", "test_ranked_descent.py",
                "test_declaration_store.py", "test_catalog_analysis.py",
                "test_dependency_identity.py", "test_catalog_binding.py", "test_lowered_ir.py")
INSPECTOR_TESTS = ("test_compiler_observation.py", "test_structural_score.py", "test_source_plans.py", "test_native_ranked_descent.py", "test_native_grouping.py", "test_baseline_pool.py", "test_helper_descent.py", "test_replacement_descent.py", "test_helper_placement.py", "test_bundle_descent.py", "test_declaration_closure.py", "test_statement_inventory.py",
                   "test_complexity_profile.py")


def capture(check):
    output = StringIO()
    with redirect_stdout(output):
        check()
    result = output.getvalue()
    print(result, end="", flush=True)
    return result


def run_test(root, name):
    env = os.environ.copy()
    inherited = env.get("PYTHONPATH")
    env["PYTHONPATH"] = str(_ENGINE) + (os.pathsep + inherited if inherited else "")
    result = subprocess.run([sys.executable, str(root / "scripts" / name)],
                            cwd=root, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def source_inputs(root):
    root = Path(root).resolve()
    return digest(hashes(root, source_paths(root)))


def validate_sources(project):
    vendor.main(project.root)
    deps, _ = boundaries.validate(project)
    print(f"Validated dependency boundaries for {len(deps)} modules")


class Preflight:
    def __init__(self, project, receipts, manifest=None):
        self.project, self.receipts = project, receipts
        self.root = project.root
        self.manifest = manifest if manifest is not None else InputManifest.capture(self.root)
        self.tools, self.sources = self.manifest.tool_key, self.manifest.source_key

    def run(self):
        self.receipts.run_input("source-policy", [self.tools, self.sources],
                                lambda: capture(lambda: validate_sources(self.project)))
        for name in (*STATIC_TESTS, *INSPECTOR_TESTS):
            self.receipts.run_input("static:" + name, self.tools,
                                    lambda name=name: run_test(self.root, name))

