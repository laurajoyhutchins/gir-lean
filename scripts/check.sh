#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
for m in GIR/Foundations/QueryStreamFixedBlocks GIR/RobustRetrieval/RobustRetrieval GIR/RobustRetrieval/RobustRetrievalTable GIR/RobustRetrieval/RobustRetrievalPacket GIR/RobustRetrieval/Binomial GIR/RobustRetrieval/AdviceBound GIR/Geography/Embedding GIR/Counting/Linear GIR/Counting/GeographicCount GIR/Counting/Contraction GIR/Geography/PlacementBalance GIR/Geography/IncidenceBalance GIR/Geography/PlacementAdmission GIR/Geography/PreparedSupport GIR/Foundations/OccupiedLookup GIR/Foundations/IndexedBlocks GIR/Geography/PreparedRetrieval GIR/Geography/SmallInstance GIR/Geography/AdviceContract GIR/Geography/OccupiedCodec GIR/Geography/UnifiedScheme GIR/Geography/SchemeCorrespondence GIR/Counting/CoefficientAlgebra GIR/Counting/ClusterExpansion GIR/Counting/LocalAssignments GIR/Counting/ConcreteLocality GIR/SAT/Reduction GIRTests/Geographic GIR; do
  echo "Checking $m"
  mkdir -p "$(dirname "$out/$m.olean")"
  lean -o "$out/$m.olean" "$m.lean" > "$out/log" 2>&1 || { cat "$out/log"; exit 1; }
  cat "$out/log"
  if grep -E 'sorryAx|declaration uses .sorry.|PANIC|invalid index' "$out/log"; then exit 1; fi
done
