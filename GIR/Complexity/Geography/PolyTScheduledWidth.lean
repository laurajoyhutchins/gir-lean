import GIR.Complexity.Geography.PolyTSlotAllocation
import GIR.Complexity.Parameters.Scale
import GIR.Complexity.Composition.NumberedParameterSchedule

/-! Compute the coupled geographic parameters from the original ambient
variable list. The explicit width is generated, not supplied by an oracle.
The polynomial certificate pays for the actual unary width. -/
namespace GIR.Complexity.PolyTScheduledWidth
open Groundwork GIR.RobustRetrieval GIR.Geography
open PolyTSlotAllocation

abbrev Ambient := List Unit

/-- The exact rational-power test has polynomial bit cost in the
numeric q and gap bound, not in log q alone. Both are unary-bounded
by the actual ambient input in the scheduled machine. -/
theorem gapLimit_unary {α : Type} [Enc α] {q : α → Nat} (hq : Unary q) :
    Unary (fun x => gapLimit (q x)) := by
  have hl : Unary (fun x => (q x).log2) :=
    Unary.of_le hq (PolyT.log2' hq.poly) (fun x => Nat.log2_le_self _)
  have hT : Unary (fun x => doublingLimit (q x)) :=
    Unary.add (Unary.const 14) (Unary.mul (Unary.const 7) (Unary.add hl (Unary.const 1)))
  have hqT := Unary.mul hq hT
  apply Unary.of_le (Unary.add (Unary.const 1) hqT)
    (PolyT.max' (PolyT.const 1) hqT.poly)
  intro x
  omega

theorem retrievalGap_poly {α : Type} [Enc α] {q : α → Nat} (hq : Unary q) :
    PolyT (fun x => retrievalGap (q x)) := by
  have hlimit := gapLimit_unary hq
  have hRange := PolyT.range hlimit
  have hStep : PolyT (fun p : α × Nat × Nat => gapStep (q p.1) p.2.1 p.2.2) := by
    let e := fun p : α × Nat × Nat => gapCandidate (q p.1) p.2.2
    have hq' := Unary.comp hq (PolyT.id' : PolyT (fun p : α × Nat × Nat => p)).fst
    have hL := gapLimit_unary hq'
    have he : Unary e := by
      apply Unary.of_le hL
        (PolyT.min' hL.poly (by fun_prop))
      intro p
      exact Nat.min_le_left _ _
    have hpow := PolyT.pow_unary hq'.poly he
    have hpow' := PolyT.pow_unary (PolyT.add hq'.poly (PolyT.const 2)) he
    have hP : PolyT (fun p : α × Nat × Nat => packetPrefactor (q p.1) (e p)) := by
      unfold packetPrefactor widthForGap
      exact PolyT.mul (PolyT.mul hq'.poly (PolyT.add hq'.poly (PolyT.const 1)))
        (PolyT.add (PolyT.mul (PolyT.const 2) (PolyT.mul hq'.poly he.poly)) (PolyT.const 1))
    have hfit : PolyT (fun p : α × Nat × Nat => decide (gapFits (q p.1) (e p))) := by
      unfold gapFits
      exact PolyT.decide_le (PolyT.mul (PolyT.pow_const hP 2) hpow)
        (PolyT.mul (PolyT.const 4) hpow')
    unfold gapStep
    change PolyT (fun p : α × Nat × Nat =>
      if gapFits (q p.1) (e p) then min p.2.1 (e p) else p.2.1)
    have hacc : PolyT (fun p : α × Nat × Nat => p.2.1) :=
      (PolyT.id' : PolyT (fun p : α × Nat × Nat => p)).snd.fst
    exact PolyT.ite' hfit (PolyT.min' hacc he.poly) hacc
  obtain ⟨_,T,hT,_,_,hlen⟩ := hlimit.poly.elim
  change PolyT (fun x => (List.range (gapLimit (q x))).foldl
    (gapStep (q x)) (gapLimit (q x)))
  refine PolyT.foldl (g := fun x => gapStep (q x)) hRange hlimit.poly hStep ⟨T,hT,?_⟩
  intro x i
  exact (len_nat_mono (gapFold_bounds (q x)
    ((List.range (gapLimit (q x))).take i) (gapLimit (q x))
    (gapLimit_pos _)).2).trans (hlen x)

theorem universalK_unary {α : Type} [Enc α] {q : α → Nat} (hq : Unary q) :
    Unary (fun x => universalK (q x)) := by
  have hm := Unary.of_le (gapLimit_unary hq) (retrievalGap_poly hq)
    (fun x => retrievalGap_le_limit (q x))
  unfold universalK widthForGap
  exact Unary.mul hq hm

/-- Compatibility projection of the shared numbered selector. -/
theorem scale_poly : PolyT (fun a : Ambient => scheduleScale a.length) :=
  GIR.Complexity.scale_numbered.witness.toPolyT

theorem scale_unary : Unary (fun a : Ambient => scheduleScale a.length) := by
  apply Unary.of_le (g := fun a : Ambient => a.length+3)
    (Unary.add (Unary.of_length PolyT.id') (Unary.const 3)) scale_poly
  intro a
  exact (scheduleScale_le_log a.length).trans
    (Nat.max_le.2 ⟨by omega, (Nat.log2_le_self _).trans (by omega)⟩)

/-- Reuse the exact rate expression from the coupled schedule. -/
def rate (a : Ambient) : Nat := (scheduleScale a.length)^5

theorem rate_unary : Unary rate := by
  unfold rate
  have h := scale_unary
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using Unary.mul (Unary.mul (Unary.mul (Unary.mul h h) h) h) h

def width (a : Ambient) : Nat := 2*universalK (4*rate a)

theorem width_unary : Unary width :=
  Unary.mul (Unary.const 2) (universalK_unary (Unary.mul (Unary.const 4) rate_unary))

def widthList (a : Ambient) : List Unit := List.replicate (width a) ()

theorem widthList_poly : PolyT widthList := width_unary

theorem widthList_length (a : Ambient) : (widthList a).length = 2*universalK (4*rate a) := by
  simp [widthList,width]

def cutoff (a : Ambient) : Nat := universalD 1 (4*rate a)

theorem cutoff_poly : PolyT cutoff := by
  unfold cutoff universalD
  have hq : PolyT (fun a : Ambient => 4*rate a) := (Unary.mul (Unary.const 4) rate_unary).poly
  have hk : PolyT (fun a : Ambient => universalK (4*rate a)) := (universalK_unary (Unary.mul (Unary.const 4) rate_unary)).poly
  exact PolyT.sub (PolyT.sub hk (PolyT.div (PolyT.mul (PolyT.const 1) hk) hq)) (PolyT.const 1)

/-- The original ambient dimension selects the schedule; the reduced leaf
ambient dimension supplies the vertices. No rate is externally selected. -/
abbrev ScheduledPlacementInput := Ambient × Ambient × Rows

def scheduledPlacement (p : ScheduledPlacementInput) : PlacementData :=
  placementData (rate p.1,widthList p.1,p.2.1,p.2.2)

theorem scheduledPlacement_poly : PolyT scheduledPlacement := by
  unfold scheduledPlacement
  exact PolyT.comp placementData_poly
    (PolyT.prodMk (PolyT.comp rate_unary.poly PolyT.id'.fst)
      (PolyT.prodMk (PolyT.comp widthList_poly PolyT.id'.fst) PolyT.id'.snd))

theorem scheduledPlacement_eq (a b : Ambient) (rows : Rows) :
    scheduledPlacement (a,b,rows) =
      encodePlacement (place (rate a) (universalK (4*rate a)) b.length rows) := by
  exact placementData_eq _ _ _ _ _ (widthList_length a)

#print axioms scale_poly
#print axioms scale_unary
#print axioms rate_unary
#print axioms universalK_unary
#print axioms width_unary
#print axioms widthList_poly
#print axioms cutoff_poly
#print axioms scheduledPlacement_poly
#print axioms scheduledPlacement_eq
end GIR.Complexity.PolyTScheduledWidth
