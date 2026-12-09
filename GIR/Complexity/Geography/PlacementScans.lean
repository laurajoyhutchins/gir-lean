import GIR.Complexity.Parameters.ScheduledBudgets
import Lean.Elab.Tactic.Omega

/-! Physical scan receipts for the actual placement rank searches and
occupied-copy filters. A predicate test may itself involve address
construction, list lookup and comparison. No unit-time assumption about
these operations is made. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval

def countPReceipt (p : α → Bool) : List α → Nat × Nat
  | [] => (0,0)
  | x::xs =>
    let out := countPReceipt p xs
    ((if p x then 1 else 0)+out.1,out.2+1)

theorem countPReceipt_exact (p : α → Bool) (xs : List α) :
    countPReceipt p xs = (xs.countP p,xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [countPReceipt,ih,List.countP_cons,h,Nat.add_comm]

def filterReceipt (p : α → Bool) : List α → List α × Nat
  | [] => ([],0)
  | x::xs =>
    let out := filterReceipt p xs
    (if p x then x::out.1 else out.1,out.2+1)

theorem filterReceipt_exact (p : α → Bool) (xs : List α) :
    filterReceipt p xs = (xs.filter p,xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [filterReceipt,ih,List.filter_cons,h]

private theorem sum_map_bound (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) :
    (xs.map f).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The predicate rank computation in predColors, including each
prefix inspected by countP. -/
def predicateRankReceipt (g u : Nat) (rows : List (List Nat))
    (z : List Nat × Nat) : Address × Nat :=
  let out := countPReceipt (fun r => predType g u r == predType g u z.1)
    (rows.take z.2)
  (vertexColor g u out.1,out.2)

def predicateColorsReceipt (g u : Nat) (rows : List (List Nat)) :
    List Address × Nat :=
  let out := rows.zipIdx.map (predicateRankReceipt g u rows)
  (out.map Prod.fst,(out.map Prod.snd).sum)

theorem predicateColorsReceipt_value (g u : Nat) (rows : List (List Nat)) :
    (predicateColorsReceipt g u rows).1 = predColors g u rows := by
  simp [predicateColorsReceipt,predicateRankReceipt,countPReceipt_exact,
    predColors,List.map_map,Function.comp_def]

theorem predicateColorsReceipt_scans (g u : Nat) (rows : List (List Nat)) :
    (predicateColorsReceipt g u rows).2 ≤ rows.length*rows.length := by
  unfold predicateColorsReceipt
  simp only [List.map_map,Function.comp_def,predicateRankReceipt,countPReceipt_exact]
  have h := sum_map_bound rows.zipIdx (fun z => (rows.take z.2).length)
    rows.length (fun z _ => by simp)
  simpa using h

/-- Exact rank in allocSlot, charging all tested previous incidences.
Unranking and label swapping are left unchanged. -/
def slotRankReceipt (xs ps : List Address) (es : List Edge) (k : Nat)
    (z : Edge × Nat) : Slot × Nat :=
  let (x,y) := pairOf xs ps z.1
  let out := countPReceipt (fun f => pairOf xs ps f == (x,y)) (es.take z.2)
  let L := databaseSizeRun k
  let s := unrank (2*k) k (out.1%L)
  (⟨z.1,out.1/L,swap s x y,s⟩,out.2)

theorem slotRankReceipt_value (xs ps : List Address) (es : List Edge) (k : Nat)
    (z : Edge × Nat) :
    (slotRankReceipt xs ps es k z).1 = allocSlot xs ps es k z := by
  simp [slotRankReceipt,allocSlot,countPReceipt_exact]

theorem slotRankReceipt_scans (xs ps : List Address) (es : List Edge) (k : Nat)
    (z : Edge × Nat) :
    (slotRankReceipt xs ps es k z).2 ≤ es.length := by
  simp [slotRankReceipt,countPReceipt_exact]

def placementSlotReceipt (g k n : Nat) (rows : List (List Nat)) :
    List Slot × Nat :=
  let xs := (List.range n).map (vertexColor g (2*k))
  let ps := predColors g (2*k) rows
  let es := edges rows
  let out := es.zipIdx.map (slotRankReceipt xs ps es k)
  (out.map Prod.fst,(out.map Prod.snd).sum)

theorem placementSlotReceipt_value (g k n : Nat) (rows : List (List Nat)) :
    (placementSlotReceipt g k n rows).1 = (place g k n rows).slots := by
  rw [place_slots]
  simp [placementSlotReceipt,List.map_map,Function.comp_def,slotRankReceipt_value]

theorem placementSlotReceipt_scans (g k n : Nat) (rows : List (List Nat)) :
    (placementSlotReceipt g k n rows).2 ≤ (edges rows).length^2 := by
  unfold placementSlotReceipt
  simp only [List.map_map,Function.comp_def]
  have h := sum_map_bound (edges rows).zipIdx
    (fun z => (slotRankReceipt ((List.range n).map (vertexColor g (2*k)))
      (predColors g (2*k) rows) (edges rows) k z).2)
    (edges rows).length (fun z _ => slotRankReceipt_scans _ _ _ _ _)
  simpa [pow_two] using h

theorem placementSlotReceipt_admitted_scans (g k n : Nat) (rows : List (List Nat))
    (hv : validGraph n rows = true) :
    (placementSlotReceipt g k n rows).2 ≤ (3*n)^2 :=
  (placementSlotReceipt_scans g k n rows).trans (Nat.pow_le_pow_left (edges_bound n rows hv) 2)

/-- The actual copy filters test every slot for each retained copy key.
Key deduplication itself is deliberately not charged by this receipt. -/
def copyFilterReceipt (p : Placement) : List (List Slot) × Nat :=
  let keys := (p.slots.map copyKey).eraseDups
  let out := keys.map fun key => filterReceipt (fun s => copyKey s == key) p.slots
  (out.map Prod.fst,(out.map Prod.snd).sum)

theorem copyFilterReceipt_value (p : Placement) :
    (copyFilterReceipt p).1 = copies p := by
  simp [copyFilterReceipt,copies,List.map_map,Function.comp_def,filterReceipt_exact]

private theorem sum_const (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem copyFilterReceipt_scans (p : Placement) :
    (copyFilterReceipt p).2 = (copies p).length*p.slots.length := by
  simp [copyFilterReceipt,copies,List.map_map,Function.comp_def,filterReceipt_exact,sum_const]

/-- Full-list scans in balanceOK's peak calculation, before max reduction.
The comparison of the endpoint pairs is still an unmetered predicate. -/
def peakScanReceipt (pairs : List Pair) : List Nat × Nat :=
  let out := pairs.eraseDups.map fun a => countPReceipt (· == a) pairs
  (out.map Prod.fst,(out.map Prod.snd).sum)

theorem peakScanReceipt_exact (pairs : List Pair) :
    peakScanReceipt pairs =
      (pairs.eraseDups.map (fun a => pairs.countP (· == a)),
        pairs.eraseDups.length*pairs.length) := by
  simp [peakScanReceipt,List.map_map,Function.comp_def,countPReceipt_exact,sum_const]

/-- A rectangular loop budget for the cluster balance scan in placementOK.
The count includes all axis/color tests; actual Boolean short-circuit
evaluation may inspect fewer. -/
def clusterBalanceScanBudget (p : Placement) : Nat :=
  ((List.range (2*p.k)).map fun _ =>
    ((List.range p.g).map fun _ => p.variables.length).sum).sum

theorem clusterBalanceScanBudget_exact (p : Placement) :
    clusterBalanceScanBudget p = 2*p.k*p.g*p.variables.length := by
  simp [clusterBalanceScanBudget,sum_const,Nat.mul_assoc]

#print axioms countPReceipt_exact
#print axioms filterReceipt_exact
#print axioms predicateColorsReceipt_value
#print axioms predicateColorsReceipt_scans
#print axioms slotRankReceipt_value
#print axioms slotRankReceipt_scans
#print axioms placementSlotReceipt_value
#print axioms placementSlotReceipt_scans
#print axioms placementSlotReceipt_admitted_scans
#print axioms copyFilterReceipt_value
#print axioms copyFilterReceipt_scans
#print axioms peakScanReceipt_exact
#print axioms clusterBalanceScanBudget_exact
end GIR.Complexity
