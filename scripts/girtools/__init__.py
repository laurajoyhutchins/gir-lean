"""GIR's project-specific integration of the in-repository verifier."""
from pathlib import Path
import sys

# Use the engine belonging to this checkout, not a stale installed release.
_ENGINE = Path(__file__).resolve().parents[2] / "packages/lean-verification/src"
sys.path.insert(0, str(_ENGINE))
