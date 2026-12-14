"""GIR entry point to the shared replay engine."""
from lean_verification.replay import (
    BAD, build_timings, replay_graph, expand_local_graph, pinned_search_path,
    isolated_env, critical_path_weights,
)
from lean_verification.replay import main as verify


def main(*, fresh=False, standalone=False, argv=None):
    from .gir_adapter import GIRAdapter
    return verify(fresh=fresh, standalone=standalone, adapter=GIRAdapter(), argv=argv)
