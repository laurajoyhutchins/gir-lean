import GIR.Algebra.PackedSequentialChunks

open GIR.Algebra.PackedInteger
namespace GIRTests.PackedSequentialChunks

def run : IO Unit := do
  let mut casesChecked := 0
  let mut cellsChecked := 0
  for width in List.range 12 do
    for fuel in List.range 18 do
      for n in List.range 37 do
        let ds : List Int := (List.range n).map (fun i => Int.ofNat ((i*17+n)%31)-15)
        let got := sequentialChunks width (List.replicate fuel false) ds
        if got != chunks width fuel ds then
          throw (IO.userError s!"chunk mismatch: {width}, {fuel}, {n}")
        casesChecked := casesChecked+1
        cellsChecked := cellsChecked+got.flatten.length
  IO.println s!"PASS: {casesChecked} sequential chunk cases, {cellsChecked} coefficient cells"

end GIRTests.PackedSequentialChunks
