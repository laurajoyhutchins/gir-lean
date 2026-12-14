import GIR.Algebra.PackedProductCompiler

open GIR.Algebra.PackedInteger
namespace GIRTests.PackedBlocks

-- Type-level regression: the executable packed row operations retain the
-- same numbered resource witnesses as the ordinary signed row compiler.
#check mergeRows_numbered
#check mergeTail_numbered
#check collapseAllocated_numbered
#check blockPassAllocated_numbered
#check blockPassAllocated_eq
#check indexedChunks_eq
#check indexedChunks_numbered
#check boundedBlockPass_numbered
#check reduceAllocated_eq
#check reduceAllocated_numbered
#check compiledPackedProduct_numbered
#check compiledPackedProduct_scatter
#check compiledPackedProduct_length
#check compiledPackedProduct_timePolynomial
#check compiledPackedProduct_outputPolynomial

def signedDigits (n seed : Nat) : List Int :=
  (List.range n).map fun i => Int.ofNat (((i*7919+seed*104729)%65537)%41)-20

/-- Dense signed inputs exercise all destinations, including saturated tails
and zero/cancelling contributions. Full products exercise the actual codec. -/
def run : IO Unit := do
  let mut reductions := 0
  let mut products := 0
  let mut digits := 0
  for c in List.range 4 do
    for a in List.range 5 do
      let axes := List.replicate a false
      let n := guardCells c a
      for t in List.range 8 do
        let ds := signedDigits n t
        let got := blockReduce c axes ds
        if got != (guardFold c a ds).toList then
          throw (IO.userError s!"block reduction mismatch {c}, {a}, {t}")
        -- One allocated pass must agree with the original chunked pass.
        let stride := 1
        let catalog := (chunks (guardRadix c*stride) ds.length ds).map
          (fun block => chunks stride (guardRadix c) block)
        if a > 0 && blockPassAllocated c (List.replicate stride 0) catalog != blockPass c stride ds then
          throw (IO.userError s!"allocated pass mismatch {c}, {a}, {t}")
        if a > 0 && boundedBlockPass c stride ds != blockPass c stride ds then
          throw (IO.userError s!"indexed pass mismatch {c}, {a}, {t}")
        if reduceAllocated c axes ds != got then
          throw (IO.userError s!"multi-axis allocated reduction mismatch {c}, {a}, {t}")
        reductions := reductions+1
        digits := digits+n
      if a < 4 then
        let slots := List.replicate n false
        let zeros := List.replicate n (0 : Int)
        for t in List.range 8 do
          let xs := signedDigits (min n (t+1)) t
          let ys := signedDigits (min n (t+2)) (t+101)
          let got := blockGuardProduct c 65535 axes slots xs ys
          if got != allocatedGuardProduct c 65535 axes slots xs ys zeros then
            throw (IO.userError s!"block product mismatch {c}, {a}, {t}")
          if compiledPackedProduct (c,65535,axes,slots,xs,ys) != got then
            throw (IO.userError s!"compiled packed product mismatch {c}, {a}, {t}")
          products := products+1
          digits := digits+n
  IO.println s!"PASS: {reductions} sequential reductions, {products} allocated products, {digits} signed output digits"

end GIRTests.PackedBlocks
