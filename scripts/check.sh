#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
python3 scripts/check_vendor.py
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
external_path="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$out:$external_path"
order=$(python3 scripts/check_dependencies.py --order)
for m in $order; do
  echo "Checking $m"
  mkdir -p "$(dirname "$out/$m.olean")"
  lean -o "$out/$m.olean" "$m.lean" > "$out/log" 2>&1 || { cat "$out/log"; exit 1; }
  cat "$out/log"
  if grep -E 'sorryAx|declaration uses .sorry.|PANIC|invalid index' "$out/log"; then exit 1; fi
done

# Inspect the transitive axioms of all declarations exported by the replayed
# repository modules (including private and generated declarations), regardless
# of whether a file contains an explicit #print axioms command.
audit="$out/AuditAxioms.lean"
for m in $order; do
  printf 'import %s\n' "${m//\//.}" >> "$audit"
done
cat scripts/CheckAxioms.lean >> "$audit"
lean "$audit"
