import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Parameters.Scale

/-! One shared numbered parameter compiler for sparsification and preparation.
The legacy propositional interface is a consequence of these witnesses. -/
namespace GIR.Complexity
open Groundwork GIR.RobustRetrieval NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def gapLimit_unary_numbered {α : Type} [Enc α] {q : α → Nat}
    (hq : UnaryWitness q) : UnaryWitness (fun x => gapLimit (q x)) := by
  let hl := unary_of_le hq (log2' (unary_poly hq)) (fun x => Nat.log2_le_self (q x))
  let hT : UnaryWitness (fun x => doublingLimit (q x)) :=
    unary_add (unary_const 14) (unary_mul (unary_const 7) (unary_add hl (unary_const 1)))
  let hqT := unary_mul hq hT
  exact unary_of_le (unary_add (unary_const 1) hqT)
    (max' (const 1) (unary_poly hqT)) (fun x => by unfold gapLimit; omega)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def retrievalGap_numbered {α : Type} [Enc α] {q : α → Nat}
    (hq : UnaryWitness q) : NumberedPolyTWitness (fun x => retrievalGap (q x)) := by
  let hlimit := gapLimit_unary_numbered hq
  let hi := unary_poly hlimit
  let hStep : NumberedPolyTWitness (fun p : α × Nat × Nat => gapStep (q p.1) p.2.1 p.2.2) := by
    let e := fun p : α × Nat × Nat => gapCandidate (q p.1) p.2.2
    let hid : NumberedPolyTWitness (fun p : α × Nat × Nat => p) := id'
    let hq' := unary_comp hq hid.fst
    let hL := gapLimit_unary_numbered hq'
    let he : UnaryWitness e := unary_of_le hL
      (min' (unary_poly hL) (add hid.snd.snd (const 1))) (fun p => Nat.min_le_left _ _)
    let hQ := unary_poly hq'
    let hE := unary_poly he
    let hP : NumberedPolyTWitness (fun p : α × Nat × Nat => packetPrefactor (q p.1) (e p)) :=
      mul (mul hQ (add hQ (const 1)))
        (add (mul (const 2) (mul hQ hE)) (const 1))
    let hfit : NumberedPolyTWitness (fun p : α × Nat × Nat => decide (gapFits (q p.1) (e p))) :=
      decide_le (mul (pow_const hP 2) (pow_unary hQ he))
        (mul (const 4) (pow_unary (add hQ (const 2)) he))
    unfold gapStep
    exact ite' hfit (min' hid.snd.fst hE) hid.snd.fst
  change NumberedPolyTWitness (fun x => (List.range (gapLimit (q x))).foldl
    (gapStep (q x)) (gapLimit (q x)))
  refine foldl (range hlimit) hi hStep hi.witness.outputPolynomial ?_
  intro x i
  exact (len_nat_mono (gapFold_bounds (q x)
    ((List.range (gapLimit (q x))).take i) (gapLimit (q x))
    (gapLimit_pos _)).2).trans (hi.witness.lengthSeparate x)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def universalK_unary_numbered {α : Type} [Enc α] {q : α → Nat}
    (hq : UnaryWitness q) : UnaryWitness (fun x => universalK (q x)) :=
  unary_mul hq (unary_of_le (gapLimit_unary_numbered hq) (retrievalGap_numbered hq)
    (fun x => retrievalGap_le_limit (q x)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def scale_numbered : NumberedPolyTWitness (fun a : List Unit => scheduleScale a.length) := by
  let L := fun a : List Unit => (a.length+2).log2
  let hL : NumberedPolyTWitness L := log2' (add (length id') (const 2))
  let hEnd := add hL (const 1)
  let hRounds : UnaryWitness (fun a : List Unit => budgetSearchRounds (L a)) :=
    unary_of_le (unary_add (unary_of_length id') (unary_const 3))
      (add (log2' hL) (const 1)) (fun a => by
        have h := Nat.log2_le_self (L a)
        have hh := Nat.log2_le_self (a.length+2)
        dsimp [L,budgetSearchRounds] at *
        omega)
  let hInit : NumberedPolyTWitness (fun a : List Unit => ((0:Nat),L a+1)) :=
    prodMk (const 0) hEnd
  let hStep : NumberedPolyTWitness (fun p : List Unit × (Nat × Nat) × Unit =>
      budgetStep (ambientPlacementBudget (L p.1)) (L p.1) p.2.1) := by
    let hId : NumberedPolyTWitness (fun p : List Unit × (Nat × Nat) × Unit => p) := id'
    let hl := comp hL hId.fst
    let hmid := div (add hId.snd.fst.fst hId.snd.fst.snd) (const 2)
    let m := fun p : List Unit × (Nat × Nat) × Unit => min (L p.1) ((p.2.1.1+p.2.1.2)/2)
    let hL' : UnaryWitness (fun p : List Unit × (Nat × Nat) × Unit => L p.1) :=
      unary_of_le (unary_add (unary_of_length hId.fst) (unary_const 2)) hl
        (fun p => Nat.log2_le_self _)
    let hm : UnaryWitness m := unary_of_le hL' (min' hl hmid)
      (fun p => Nat.min_le_left _ _)
    let hg : UnaryWitness (fun p => (m p)^5) := by
      simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using
        unary_mul (unary_mul (unary_mul (unary_mul hm hm) hm) hm) hm
    let hq := unary_mul (unary_const 4) hg
    let hk := universalK_unary_numbered hq
    let hlog := add (log2' (unary_poly hg)) (const 1)
    let hb : NumberedPolyTWitness (fun p => placementSlackExponent (m p)) :=
      add (const 4) (mul (mul (const 8) (unary_poly hk)) hlog)
    let hfloor : NumberedPolyTWitness (fun p => placementBudgetFloor (m p)) :=
      add (const 4) (mul (mul (const 8) (unary_poly hq)) hlog)
    let hcap := add (div hl (const 2)) (const 1)
    let hbudget : NumberedPolyTWitness (fun p => ambientPlacementBudget (L p.1) (m p)) :=
      ite' (decide_le hcap hfloor) hcap (min' hcap hb)
    let htest := decide_le (mul (const 2) hbudget) hl
    unfold budgetStep
    exact ite' (decide_lt (add hId.snd.fst.fst (const 1)) hId.snd.fst.snd)
      (ite' htest (prodMk hmid hId.snd.fst.snd) (prodMk hId.snd.fst.fst hmid))
      hId.snd.fst
  let hB := hEnd.witness.outputPolynomial
  let hFold : NumberedPolyTWitness (fun a : List Unit =>
      (List.replicate (budgetSearchRounds (L a)) ()).foldl
        (fun p _ => budgetStep (ambientPlacementBudget (L a)) (L a) p) (0,L a+1)) := by
    refine foldl hRounds hInit hStep ((hB.add hB).add (PBWitness.const 2)) ?_
    intro a k
    let out := ((List.replicate (budgetSearchRounds (L a)) ()).take k).foldl
      (fun p _ => budgetStep (ambientPlacementBudget (L a)) (L a) p) (0,L a+1)
    have h := budgetFold_bounds (ambientPlacementBudget (L a)) (L a)
      ((List.replicate (budgetSearchRounds (L a)) ()).take k) (0,L a+1) (by omega)
    change 0 ≤ out.1 ∧ out.1 < out.2 ∧ out.2 ≤ L a+1 at h
    have h₁ : len out.1 ≤ hEnd.witness.outputBound (len a) :=
      (len_nat_mono (show out.1 ≤ L a+1 by omega)).trans (hEnd.witness.lengthSeparate a)
    have h₂ : len out.2 ≤ hEnd.witness.outputBound (len a) :=
      (len_nat_mono h.2.2).trans (hEnd.witness.lengthSeparate a)
    change len (out.1, out.2) ≤ hEnd.witness.outputBound (len a)+hEnd.witness.outputBound (len a)+2
    exact (len_pair out.1 out.2).le.trans (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) 2)
  exact max' (const 3) hFold.fst

end GIR.Complexity
