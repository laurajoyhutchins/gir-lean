#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
python3 scripts/verify.py static
exec python3 scripts/verify.py replay
