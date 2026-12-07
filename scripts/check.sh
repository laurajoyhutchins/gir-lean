#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
order=$(python3 scripts/check_dependencies.py --order)
for m in $order; do
  echo "Checking $m"
  mkdir -p "$(dirname "$out/$m.olean")"
  lean -o "$out/$m.olean" "$m.lean" > "$out/log" 2>&1 || { cat "$out/log"; exit 1; }
  cat "$out/log"
  python3 scripts/check_axioms.py "$out/log"
  if grep -E 'sorryAx|declaration uses .sorry.|PANIC|invalid index' "$out/log"; then exit 1; fi
done
