#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
python3 scripts/check_vendor.py
python3 scripts/replay.py
