import GIR.Algebra.PackedCodecResources
import GIR.Algebra.PackedMultiAxis

/-! Compose the allocated signed codec and guarded reduction, retaining the
same numbered fragments and their independent time/output certificates.
The guard layout and digit slots are explicit physical inputs. -/
namespace GIR.Algebra.PackedInteger
open Groundwork
open NumberedPolyTWitness

abbrev AllocatedProductInput := Nat × Nat × List Bool × List Bool × List Int × List Int

/-- One signed integer multiplication with allocated decoding and reduction.
No pair-product list or host routing oracle is evaluated. -/
def compiledPackedProduct (p : AllocatedProductInput) : List Int :=
  reduceAllocated p.1 p.2.2.1
    (foldPackedProduct p.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def compiledPackedProduct_numbered : NumberedPolyTWitness compiledPackedProduct := by
  let codec : NumberedPolyTWitness (fun p : AllocatedProductInput =>
      foldPackedProduct p.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
    comp foldPackedProduct_numbered (by numbered_fun)
  exact comp reduceAllocated_numbered
    (prodMk id'.fst (prodMk id'.snd.snd.fst codec))

private theorem unpack_length (H : Int) (n : Nat) (z : Int) :
    (unpack H n z).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [unpack, ih]

theorem foldPackedProduct_length (h : Nat) (slots : List Bool) (xs ys : List Int) :
    (foldPackedProduct h slots xs ys).length = slots.length := by
  unfold foldPackedProduct
  rw [foldUnpack_eq, unpack_length]

/-- The actual compiled product agrees with the reference block product
on a complete guard allocation. -/
theorem compiledPackedProduct_eq (c h : Nat) (axes slots : List Bool)
    (xs ys : List Int) (hs : slots.length = guardCells c axes.length) :
    compiledPackedProduct (c,h,axes,slots,xs,ys) =
      blockGuardProduct c h axes slots xs ys := by
  unfold compiledPackedProduct blockGuardProduct
  apply reduceAllocated_eq
  rw [foldPackedProduct_length, hs]

/-- The same numbered product agrees with the existing array/scatter
implementation, not a new independent contraction specification. -/
theorem compiledPackedProduct_scatter (c h : Nat) (axes slots : List Bool)
    (xs ys : List Int) (hs : slots.length = guardCells c axes.length) :
    compiledPackedProduct (c,h,axes,slots,xs,ys) =
      allocatedGuardProduct c h axes slots xs ys
        (List.replicate (guardCells c axes.length) 0) := by
  rw [compiledPackedProduct_eq c h axes slots xs ys hs,
    blockGuardProduct_eq c h axes slots xs ys hs]

/-- Direct projections of the actual compiler witness; no independent
hand-maintained complexity constants. -/
def compiledPackedProduct_time : Nat → Nat :=
  compiledPackedProduct_numbered.witness.timeBound

def compiledPackedProduct_output : Nat → Nat :=
  compiledPackedProduct_numbered.witness.outputBound

def compiledPackedProduct_timePolynomial : PBWitness compiledPackedProduct_time :=
  compiledPackedProduct_numbered.witness.timePolynomial

def compiledPackedProduct_outputPolynomial : PBWitness compiledPackedProduct_output :=
  compiledPackedProduct_numbered.witness.outputPolynomial

theorem compiledPackedProduct_output_bound (p : AllocatedProductInput) :
    len (compiledPackedProduct p) ≤ compiledPackedProduct_output (len p) :=
  compiledPackedProduct_numbered.witness.lengthSeparate p

/-- Stronger physical output shape than the generic polynomial estimate:
even malformed allocations cannot create additional coefficient cells. -/
theorem compiledPackedProduct_length (c h : Nat) (axes slots : List Bool)
    (xs ys : List Int) :
    (compiledPackedProduct (c,h,axes,slots,xs,ys)).length = slots.length := by
  unfold compiledPackedProduct reduceAllocated
  have hr := reduceAllocated_resources c axes (1, foldPackedProduct h slots xs ys)
    (by simp)
  exact hr.1.trans (foldPackedProduct_length h slots xs ys)

#print axioms compiledPackedProduct_numbered
#print axioms compiledPackedProduct_eq
#print axioms compiledPackedProduct_scatter
#print axioms compiledPackedProduct_output_bound
#print axioms compiledPackedProduct_length
end GIR.Algebra.PackedInteger
