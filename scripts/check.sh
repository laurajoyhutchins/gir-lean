#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
cd GIR
for m in QueryStreamFixedBlocks GirRobustRetrieval GirRobustRetrievalTable GirRobustRetrievalPacket GirBinomial GirAdviceBound GirEmbedding GirLinear GirGeographicCount GirContraction GirPlacementBalance GirIncidenceBalance GirPlacementAdmission GirPreparedSupport GirOccupiedLookup GirIndexedBlocks GirPreparedRetrieval GirSmallInstance GirAdviceContract GirOccupiedCodec GirUnifiedScheme GirSchemeCorrespondence GirCoefficientAlgebra GirClusterExpansion GirLocalAssignments GirConcreteLocality GirReduction GirGeographicTests GIR; do
  echo "Checking $m"
  lean -o "$out/$m.olean" "$m.lean" > "$out/log" 2>&1 || { cat "$out/log"; exit 1; }
  cat "$out/log"
  if grep -E 'sorryAx|declaration uses .sorry.|PANIC|invalid index' "$out/log"; then exit 1; fi
done
