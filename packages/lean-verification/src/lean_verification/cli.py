#!/usr/bin/env python3
"""Verify a configured Lean package using the shared replay engine."""
import argparse
from pathlib import Path
from .generic_adapter import GenericAdapter
from .replay import main as verify

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("mode", choices=("incremental", "full"))
    args, rest = parser.parse_known_args()
    verify(fresh=args.mode == "full", standalone=args.mode == "full",
         adapter=GenericAdapter(args.root), argv=rest)
