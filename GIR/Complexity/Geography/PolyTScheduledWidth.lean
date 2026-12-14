import GIR.Complexity.Geography.PolyTSlotAllocation
import GIR.Complexity.Parameters.Scale

/-! Compute the coupled geographic parameters from the original ambient
variable list. The explicit width is generated, not supplied by an oracle.
The polynomial certificate pays for the actual unary width. -/
namespace GIR.Complexity.PolyTScheduledWidth
open Groundwork GIR.RobustRetrieval GIR.Geography
open PolyTSlotAllocation

abbrev Ambient := List Unit

/-- The scan bound is unary in the binary digit length, not the numeric
value of q. Each test uses integer arithmetic and log2 only. -/
theorem retrievalDoublings_poly {α : Type} [Enc α] {q : α → Nat} (hq : PolyT q) :
    PolyT (fun x => retrievalDoublings (q x)) := by
  have hbits := Unary.of_length (PolyT.bits hq)
  have hlog : Unary (fun x => (q x).log2) := by
    apply Unary.of_le hbits (PolyT.log2' hq)
    intro x
    rw [← Nat.size_eq_bits_len]
    by_cases h : q x = 0
    · simp [h]
    · exact Nat.le_of_lt ((Nat.log2_lt h).2 (Nat.lt_size_self _))
  have hlimit : Unary (fun x => doublingLimit (q x)) :=
    Unary.add (Unary.const 14) (Unary.mul (Unary.const 7) (Unary.add hlog (Unary.const 1)))
  have hRange := PolyT.range hlimit
  have hStep : PolyT (fun p : α × Nat × Nat => doublingStep (q p.1) p.2.1 p.2.2) := by
    unfold doublingStep doublingFits packetPrefactor widthForDoublings
    fun_prop
  obtain ⟨_,T,hT,_,_,hlen⟩ := hlimit.poly.elim
  change PolyT (fun x => (List.range (doublingLimit (q x))).foldl
    (doublingStep (q x)) (doublingLimit (q x)))
  refine PolyT.foldl hRange hlimit.poly hStep ⟨T,hT,?_⟩
  intro x i
  exact (len_nat_mono (doublingFold_bounds (q x)
    ((List.range (doublingLimit (q x))).take i) (doublingLimit (q x))
    (by unfold doublingLimit; omega)).2).trans (hlen x)

theorem universalK_poly {α : Type} [Enc α] {q : α → Nat} (hq : PolyT q) :
    PolyT (fun x => universalK (q x)) := by
  unfold universalK widthForDoublings
  exact PolyT.mul hq (PolyT.mul (PolyT.const 2) (PolyT.mul hq (retrievalDoublings_poly hq)))


/-- The search compiles to a fixed fold of log₂(L)+1 bisections.
All intermediate endpoints are bounded by L+1; no candidate range is built. -/
theorem scale_poly : PolyT (fun a : Ambient => scheduleScale a.length) := by
  let L := fun a : Ambient => (a.length+2).log2
  have hL : PolyT L := by unfold L; fun_prop
  have hEnd : PolyT (fun a : Ambient => L a+1) := PolyT.add hL (PolyT.const 1)
  have hRounds : Unary (fun a : Ambient => budgetSearchRounds (L a)) := by
    apply Unary.of_le (g := fun a : Ambient => a.length+3)
      (Unary.add (Unary.of_length PolyT.id') (Unary.const 3))
      (PolyT.add (PolyT.log2' hL) (PolyT.const 1))
    intro a
    have h := Nat.log2_le_self (L a)
    have hh := Nat.log2_le_self (a.length+2)
    dsimp [L,budgetSearchRounds] at *
    omega
  have hList : PolyT (fun a : Ambient => List.replicate (budgetSearchRounds (L a)) ()) := hRounds
  have hInit : PolyT (fun a : Ambient => ((0:Nat),L a+1)) :=
    PolyT.prodMk (PolyT.const 0) hEnd
  have hStep : PolyT (fun p : Ambient × (Nat × Nat) × Unit =>
      budgetStep placementSlackExponent (L p.1) p.2.1) := by
    have hs : PolyT (fun p : Ambient × (Nat × Nat) × Unit => (p.2.1.1+p.2.1.2)/2) := by fun_prop
    have hg : PolyT (fun p : Ambient × (Nat × Nat) × Unit => ((p.2.1.1+p.2.1.2)/2)^5) :=
      PolyT.pow_const hs 5
    have hk := universalK_poly (PolyT.mul (PolyT.const 4) hg)
    have hb : PolyT (fun p : Ambient × (Nat × Nat) × Unit =>
        placementSlackExponent ((p.2.1.1+p.2.1.2)/2)) :=
      PolyT.add (PolyT.const 4) (PolyT.mul (PolyT.mul (PolyT.const 8) hk)
        (PolyT.add (PolyT.log2' hg) (PolyT.const 1)))
    have htest : PolyT (fun p : Ambient × (Nat × Nat) × Unit =>
        decide (2*placementSlackExponent ((p.2.1.1+p.2.1.2)/2) ≤ L p.1)) :=
      PolyT.decide_le (PolyT.mul (PolyT.const 2) hb) (PolyT.comp hL PolyT.id'.fst)
    unfold budgetStep L at *
    fun_prop
  obtain ⟨_,t,ht,_,_,hlen⟩ := hEnd.elim
  have hFold : PolyT (fun a : Ambient =>
      (List.replicate (budgetSearchRounds (L a)) ()).foldl
        (fun p _ => budgetStep placementSlackExponent (L a) p) (0,L a+1)) := by
    refine PolyT.foldl hList hInit hStep
      ⟨fun n => t n+t n+2,(ht.add ht).add (PB.const 2),?_⟩
    intro a k
    let out := ((List.replicate (budgetSearchRounds (L a)) ()).take k).foldl
      (fun p _ => budgetStep placementSlackExponent (L a) p) (0,L a+1)
    have h := budgetFold_bounds placementSlackExponent (L a)
      ((List.replicate (budgetSearchRounds (L a)) ()).take k) (0,L a+1) (by omega)
    change 0 ≤ out.1 ∧ out.1 < out.2 ∧ out.2 ≤ L a+1 at h
    have h₁ := (len_nat_mono (show out.1 ≤ L a+1 by omega)).trans (hlen a)
    have h₂ := (len_nat_mono h.2.2).trans (hlen a)
    change len out ≤ t (len a)+t (len a)+2
    rw [len_pair]
    omega
  exact PolyT.max' (PolyT.const 3) hFold.fst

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
  have hlimit : Unary (fun a => doublingLimit (q a)) :=
    Unary.add (Unary.const 14) (Unary.mul (Unary.const 7) (Unary.add hl (Unary.const 1)))
  have ht := Unary.of_le hlimit (retrievalDoublings_poly hq.poly)
    (fun a => retrievalDoublings_le_limit (q a))
  unfold universalK widthForDoublings
  exact Unary.mul hq (Unary.mul (Unary.const 2) (Unary.mul hq ht))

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
