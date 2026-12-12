#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
dest="${1:-$root/.lake/cslib-interop}"
mkdir -p "$dest"
# Copy tracked sources, not old .olean files. The frozen root never changes.
for p in GIR GIR.lean vendor research GIRTests GIRTests.lean; do
  rm -rf "$dest/$p"
  cp -a "$root/$p" "$dest/$p"
done
cp -a "$root/interop/cslib/GIRCSLib" "$dest/"
cp "$root/interop/cslib/lakefile.lean" "$root/interop/cslib/lake-manifest.json" "$root/interop/cslib/lean-toolchain" "$dest/"
printf '%s\n' "$dest"
