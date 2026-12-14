import GIR.Complexity.Polynomial.PackedCodecCompiler
import GIRTests.PackedContraction
import GIRTests.PackedScatter
import GIRTests.PackedBlocks
import GIRTests.PackedSequentialChunks

open GIR.Algebra GIR.Algebra.PackedInteger

namespace GIRTests.PackedInteger

#check foldPack_numbered
#check positiveDivMod_numbered
#check decodeStep_numbered
#check foldUnpack_numbered
#check foldPackedProduct_numbered

/-- Independent dense readout of the original quotient product keys. -/
def reference (c a : Nat) (p q : Poly) : List Int :=
  let ts := quotientProductTerms c a p q
  (List.range (guardCells c a)).map fun k =>
    (ts.map fun (i,v) => if i=k then v else 0).sum

/-- The original quotient projection precedes packing. -/
def check (c a : Nat) (p q : Poly) : Bool × Nat × Nat :=
  let p := projectKeys c a p
  let q := projectKeys c a q
  let xs := rankKeys c a p
  let ys := rankKeys c a q
  let H : Int := Int.ofNat (max 1 (mass xs) * max 1 (mass ys) + 1)
  let got := unpack H (guardCells c a)
    (guardedMul H c a (encodeTerms (2*H) xs) (encodeTerms (2*H) ys))
  let b := massBits (mass xs * mass ys)
  let B : Int := 2^(b+1)
  let gotBinary := binaryUnpack b (guardCells c a)
    (guardedBinaryMul b c a (encodeTerms B xs) (encodeTerms B ys))
  let want := reference c a p q
  let owned := (got.zipIdx.filter fun (_,i) =>
    ((unrank (guardRadix c) a i).take a).all (· > c)).map Prod.fst |>.sum
  (got == want && gotBinary == want, got.length, if a > 0 && owned != 0 then 1 else 0)

-- Negative digits, duplicate/cancelling terms, active cutoff and saturation.
example : (check 1 1 [([2,0],3),([2,0],-1),([0,1],-4)]
    [([2,1],-5),([0,0],2)]).1 = true := by
  simp only [check, binaryUnpack_eq, guardedBinaryMul_eq]
  decide
example : (check 0 1 [([1,0],-3)] [([1,0],4)]).1 = true := by
  simp only [check, binaryUnpack_eq, guardedBinaryMul_eq]
  decide
example : (check 1 1 [([1,1],-3)] [([1,1],4)]).1 = true := by
  simp only [check, binaryUnpack_eq, guardedBinaryMul_eq]
  decide

/-- Deterministic random workload: exercise multiple retained axes and
signed inputs. This is a differential test, not an asymptotic benchmark. -/
def next (s : Nat) : Nat := (1664525*s+1013904223) % 4294967296

def samples (seed n bound : Nat) : List Nat :=
  (List.range n).foldl (fun (s,xs) _ =>
    let t := next s
    (t, ((t/256)%bound)::xs)) (seed, ([] : List Nat)) |>.2

def randomPoly (seed w n : Nat) : Poly :=
  (List.range n).map fun i =>
    let s := next (seed+7919*i)
    (samples s w 4, Int.ofNat ((next s/256)%15)-7)

/-- Check the new codec independently of polynomial arithmetic, including
arbitrary high digits, negative integers, and odd split lengths. -/
def checkCodec : IO Unit := do
  for b in List.range 12 do
    for n in List.range 25 do
      for z in [-1000000000001, -12345, -1, 0, 1, 12345, 1000000000001] do
        let d := binaryUnpack b n z
        if d != unpack (2^b) n z || binaryPack (b+1) d != pack (2^(b+1)) d then
          throw (IO.userError s!"Codec mismatch: {b}, {n}, {z}")
  IO.println "PASS: 2100 signed codec cases"

/-- Exercise the explicit-allocation compiler-facing codec on arbitrary signed input. -/
def checkFoldCodec : IO Unit := do
  let mut checks := 0
  for h in [0,1,2,7,15,31,127,1023] do
    for n in List.range 6 do
      let slots := List.replicate n false
      for z in [-1000000000001, -12345, -1, 0, 1, 12345, 1000000000001] do
        if foldUnpack h slots z != unpack (h+1 : Nat) n z then throw (IO.userError "decode mismatch")
        let x := foldUnpack h slots z
        let y := x.reverse
        if foldPack (2*((h+1 : Nat):Int)) x != pack (2*((h+1 : Nat):Int)) x then throw (IO.userError "pack mismatch")
        if foldPackedProduct h slots x y != packedProduct (h+1 : Nat) n (pack (2*((h+1 : Nat):Int)) x) (pack (2*((h+1 : Nat):Int)) y) then throw (IO.userError "product mismatch")
        checks := checks+1
  IO.println s!"PASS: {checks} signed codec/product cases"

def main : IO Unit := do
  checkFoldCodec
  checkCodec
  let mut contractions := 0
  let mut digits := 0
  let mut nonFirst := 0
  for t in List.range 500 do
    let w := 2 + t%3
    let c := t/3%4
    let p := randomPoly (next (t+1)) w (1+t%5)
    let q := randomPoly (next (t+137)) w (1+t/7%5)
    for a in List.range w do
      let (ok,n,nf) := check c a p q
      if !ok then throw (IO.userError s!"Mismatch: case {t} axis {a}")
      contractions := contractions+1
      digits := digits+n
      nonFirst := nonFirst+nf
  IO.println s!"PASS: 500 products, {contractions} axis contractions, {digits} signed digits, {nonFirst} nonzero non-first-axis readouts"

end GIRTests.PackedInteger

def main : IO Unit := do
  GIRTests.PackedInteger.main
  GIRTests.PackedContraction.run
  GIRTests.PackedScatter.run
  GIRTests.PackedBlocks.run
  GIRTests.PackedSequentialChunks.run
