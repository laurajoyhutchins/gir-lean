#!/usr/bin/env python3
"""Run the in-repository generic verification package without installation."""
import girtools  # selects the engine belonging to this checkout
from lean_verification.cli import main

if __name__ == "__main__":
    main()
