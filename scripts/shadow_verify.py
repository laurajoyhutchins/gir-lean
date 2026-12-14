#!/usr/bin/env python3
"""Opt-in bridge to an externally installed, trusted GIR shadow verifier."""
import argparse
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--state", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--toolchain-id", required=True)
    parser.add_argument("--plan-only", action="store_true")
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[1]
    bundle = args.bundle.resolve()
    if bundle.is_relative_to(repo):
        parser.error("install the trusted verifier outside the GIR checkout")
    command = [sys.executable, str(bundle / "gir_shadow.py"),
               "--repo", str(repo), "--state", str(args.state.resolve()),
               "--lean", str(args.lean.resolve()), "--toolchain-id", args.toolchain_id]
    if args.plan_only:
        command.append("--plan-only")
    subprocess.run(command, cwd=repo, check=True)


if __name__ == "__main__":
    main()
