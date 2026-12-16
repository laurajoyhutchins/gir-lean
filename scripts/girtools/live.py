"""GIR policy for the shared local verification service."""
import sys
from .project import ROOT
from lean_verification.live import (LiveVerifier as EngineLiveVerifier, Snapshot,
    capture, stable_capture, read_state, exclusive, git, text_git, toolchain)


class LiveVerifier(EngineLiveVerifier):
    def __init__(self, root=ROOT, environment=None, runner=None, evidence_from=()):
        super().__init__(root, environment, runner, evidence_from,
                         directory=".lake/gir-live", source_bank=".lake/gir-replay-cache",
                         profile_name="complexity.json", profile_kind="resource-profile",
                         command=[sys.executable, "scripts/verify.py", "incremental"])


def main(command, argv):
    from lean_verification.live import main as run
    return run(command, argv, root=ROOT, service_factory=LiveVerifier)
