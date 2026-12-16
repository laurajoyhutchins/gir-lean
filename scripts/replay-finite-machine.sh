#!/usr/bin/env bash
# Run after canonical incremental preparation. No second qualification/cache path.
set -euo pipefail
lake --rehash build GIR.Complexity.Composition.NumberedMachine GIR.Complexity.Composition.FiniteReplay
replay() {
  timeout --kill-after=5s 120s lake env lean -DwarningAsError=true --run GIRMachineReplay.lean "$@"
}
replay info
replay empty 1000000
replay narrow 1000000
replay wide 1000000
