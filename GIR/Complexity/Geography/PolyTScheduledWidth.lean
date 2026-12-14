import GIR.Complexity.Geography.PolyTSlotAllocation
import GIR.Complexity.Parameters.Scale

/-! Compute the coupled geographic parameters from the original ambient
variable list. The explicit width is generated, not supplied by an oracle.
The polynomial certificate pays for the actual unary width. -/
namespace GIR.Complexity.PolyTScheduledWidth
open Groundwork GIR.RobustRetrieval GIR.Geography
open PolyTSlotAllocation

abbrev Ambient := List Unit

theorem scale_poly : PolyT (fun a : Ambient => scheduleScale a.length) := by
  have hlog : PolyT (fun a : Ambient => (a.length+2).log2.log2) := by fun_prop
  have hdiv : PolyT (fun a : Ambient => (a.length+2).log2.log2/21) :=
    PolyT.div hlog (PolyT.const 21)
  have hUnary : Unary (fun a : Ambient => (a.length+2).log2.log2/21) := by
    apply Unary.of_le (g := fun a : Ambient => a.length+2)
      (Unary.add (Unary.of_length PolyT.id') (Unary.const 2)) hdiv
    intro a
    exact (Nat.div_le_self _ _).trans
      ((Nat.log2_le_self _).trans (Nat.log2_le_self _))
  exact PolyT.max' (PolyT.max' (PolyT.const 3) hlog) (PolyT.two_pow hUnary)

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

/-- The original universalK formula admits a unary certificate when its
argument is already bounded by an actual unary construction. -/
theorem universalK_unary {α : Type} [Enc α] {q : α → Nat} (hq : Unary q) :
    Unary (fun a => universalK (q a)) := by
  have hl : Unary (fun a => (q a).log2) :=
    Unary.of_le hq (PolyT.log2' hq.poly) (fun a => Nat.log2_le_self (q a))
  unfold universalK
  exact Unary.mul hq (Unary.mul (Unary.const 2) (Unary.mul hq (Unary.mul (Unary.const 32) (Unary.add hl (Unary.const 1)))))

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
