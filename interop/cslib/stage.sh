#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
dest="${1:-$root/.lake/cslib-interop}"
dest="$(realpath -m "$dest")"
if [[ "$dest" == "$root" || "$root" == "$dest/"* ]]; then
  echo "Refusing to stage over the source tree" >&2
  exit 1
fi
mkdir -p "$dest"
if [[ ! -f "$dest/.gir-cslib-stage" && -n "$(find "$dest" -mindepth 1 -maxdepth 1 -print -quit)" ]]; then
  echo "Refusing to overwrite a nonempty unmarked workspace" >&2
  exit 1
fi
touch "$dest/.gir-cslib-stage"
# Copy tracked sources, not old .olean files. The frozen root never changes.
for p in GIR GIR.lean vendor research GIRTests GIRTests.lean; do
  rm -rf "$dest/$p"
  cp -a "$root/$p" "$dest/$p"
done
python3 "$root/interop/cslib/compat.py" "$dest"
rm -rf "$dest/GIRCSLib"
cp -a "$root/interop/cslib/GIRCSLib" "$dest/"
cp "$root/interop/cslib/lakefile.lean" "$root/interop/cslib/lake-manifest.json" "$root/interop/cslib/lean-toolchain" "$dest/"
printf '%s\n' "$dest"
