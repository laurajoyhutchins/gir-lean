import GIRTests.PackedBlocks

open GIR.Algebra.PackedInteger
open GIRTests.PackedBlocks

def time (f : Unit → List Int) : IO (Nat × List Int) := do
  let t ← IO.monoNanosNow
  let out := f ()
  let n := out.length
  let elapsed ← IO.monoNanosNow
  if n = 0 then throw (IO.userError "empty benchmark")
  return (elapsed-t,out)

def main : IO Unit := do
  IO.println "cap,axis,cells,trial,indexed_ns,blocks_ns"
  for a in [2,3,4,5] do
    let c := 1
    let n := guardCells c a
    let axes := List.replicate a false
    let zeros := List.replicate n (0 : Int)
    for t in List.range 3 do
      let ds := signedDigits n t
      let (old,ref) ← time fun _ => routeScatter c axes ds zeros
      let (new,got) ← time fun _ => blockReduce c axes ds
      if ref != got then throw (IO.userError "benchmark discrepancy")
      IO.println s!"{c},{a},{n},{t},{old},{new}"
