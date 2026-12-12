"""Compatibility entry point for the centralized qualification policy."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from girtools.policy import *

if __name__ == "__main__":
    main()
