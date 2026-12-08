import GIR.Complexity.ConstructionVisits
import GIR.Complexity.PlacementScans
import Mathlib.Tactic

/-! Composed legacy reference receipt for the prepared value. Its retrieval
charge is the inclusion-exclusion derivation, not the canonical binomial
execution. The canonical coefficient component is independently metered by
PreparedCoefficientWork. This legacy receipt also counts candidate visits,
block and incidence traversal, copy-filter scans and the full hint-key
filter input. It must not be interpreted as a trace of canonical execution
or as a finite-machine bit-cost bound. -/
namespace GIR.Complexity
open GIR.Counting GIR.Embedding GIR.RobustRetrieval

def termCandidateReceipt (p : Placement) (d : Nat) (s t : Slot) :
    Option LinearTerm × Nat :=
  let out := coefficientReceipt s.mask t.mask d
  (if out.1 == 0 then none else some
    ⟨t.edge.2,out.1,mismatches p.predicates[s.edge.1]! p.variables[t.edge.2]!⟩,
    out.2+1)

theorem termCandidateReceipt_value (p : Placement) (d : Nat) (s t : Slot) :
    (termCandidateReceipt p d s t).1 =
      (if GIR.Linear.coefficient s.mask t.mask d == 0 then none else some
        ⟨t.edge.2,GIR.Linear.coefficient s.mask t.mask d,
          mismatches p.predicates[s.edge.1]! p.variables[t.edge.2]!⟩) := by
  simp [termCandidateReceipt,(coefficientReceipt_correct s.mask t.mask d).1]

theorem termCandidateReceipt_cost (p : Placement) (d : Nat) (s t : Slot) :
    (termCandidateReceipt p d s t).2 ≤ 2^(s.mask.length+1) :=
  (coefficientReceipt_correct s.mask t.mask d).2

def filterMapReceipt (step : α → Option β × Nat) : List α → List β × Nat
  | [] => ([],0)
  | x::xs =>
    let h := step x
    let t := filterMapReceipt step xs
    (match h.1 with | none => t.1 | some v => v::t.1, h.2+t.2)

theorem filterMapReceipt_value (step : α → Option β × Nat) (xs : List α) :
    (filterMapReceipt step xs).1 = xs.filterMap (fun x => (step x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : (step x).1 <;> simp [filterMapReceipt,List.filterMap_cons,hx,ih]

theorem filterMapReceipt_cost (step : α → Option β × Nat) (xs : List α) (B : Nat)
    (h : ∀ x ∈ xs, (step x).2 ≤ B) :
    (filterMapReceipt step xs).2 ≤ xs.length*B := by
  induction xs with
  | nil => simp [filterMapReceipt]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [filterMapReceipt,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def occupiedTermsReceipt (p : Placement) (d : Nat) (b : List Slot) (s : Slot) :
    List LinearTerm × Nat := filterMapReceipt (termCandidateReceipt p d s) b

theorem occupiedTermsReceipt_value (p : Placement) (d : Nat) (b : List Slot) (s : Slot) :
    (occupiedTermsReceipt p d b s).1 = occupiedTerms p d b s := by
  unfold occupiedTermsReceipt occupiedTerms
  rw [filterMapReceipt_value]
  simp only [termCandidateReceipt_value]

theorem occupiedTermsReceipt_cost (p : Placement) (d : Nat) (b : List Slot) (s : Slot) :
    (occupiedTermsReceipt p d b s).2 ≤ b.length*2^(s.mask.length+1) :=
  filterMapReceipt_cost _ _ _ (fun t _ => termCandidateReceipt_cost p d s t)

def preparedSlotReceipt (p : Placement) (d : Nat) (f : Formula)
    (j : Nat) (b : List Slot) (s : Slot) : Incidence × Nat :=
  let out := occupiedTermsReceipt p d b s
  (⟨s.edge,j,s.mask,((f[s.edge.1]!).find? (fun l => l.1 == s.edge.2)).map Prod.snd |>.getD false,
    out.1⟩,out.2+1)

theorem preparedSlotReceipt_value (p : Placement) (d : Nat) (f : Formula)
    (j : Nat) (b : List Slot) (s : Slot) :
    (preparedSlotReceipt p d f j b s).1 = preparedSlot p d f j b s := by
  simp [preparedSlotReceipt,preparedSlot,occupiedTermsReceipt_value]

def blockPrepareReceipt (p : Placement) (d : Nat) (f : Formula)
    (b : List Slot) (j : Nat) : List Incidence × Nat :=
  let out := b.map (preparedSlotReceipt p d f j b)
  (out.map Prod.fst,(out.map Prod.snd).sum+1)

theorem blockPrepareReceipt_value (p : Placement) (d : Nat) (f : Formula)
    (b : List Slot) (j : Nat) :
    (blockPrepareReceipt p d f b j).1 = b.map (preparedSlot p d f j b) := by
  simp [blockPrepareReceipt,List.map_map,Function.comp_def,preparedSlotReceipt_value]

private theorem sum_map_bound (xs : List α) (cost : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, cost x ≤ B) : (xs.map cost).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem blockPrepareReceipt_cost (p : Placement) (d : Nat) (f : Formula)
    (b : List Slot) (j B W : Nat) (hb : b.length ≤ B)
    (hw : ∀ s ∈ b, s.mask.length ≤ W) :
    (blockPrepareReceipt p d f b j).2 ≤ b.length*(B*2^(W+1)+1)+1 := by
  have hh := sum_map_bound b (fun s => (preparedSlotReceipt p d f j b s).2)
    (B*2^(W+1)+1) (by
      intro s hs
      have h := occupiedTermsReceipt_cost p d b s
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.add_le_add_right (hw s hs) 1)
      exact Nat.add_le_add_right (h.trans (Nat.mul_le_mul hb hp)) 1)
  simpa [blockPrepareReceipt,List.map_map,Function.comp_def] using Nat.add_le_add_right hh 1

/-- Full prepared value, with separately identified structural charges. -/
def prepareReceipt (p : Placement) (d : Nat) (f : Formula) : Prepared × Nat :=
  let bs := copyFilterReceipt p
  let out := bs.1.zipIdx.map fun (b,j) => blockPrepareReceipt p d f b j
  let ks := filterReceipt (fun s : Mask => decide (weight s ≤ d)) (words (2*p.k))
  (⟨p,ks.1,bs.1,out.flatMap Prod.fst,d⟩,bs.2+(out.map Prod.snd).sum+ks.2)

theorem prepareReceipt_value (p : Placement) (d : Nat) (f : Formula) :
    (prepareReceipt p d f).1 = prepare p d f := by
  simp only [prepareReceipt,copyFilterReceipt_value,filterReceipt_exact]
  unfold prepare hintKeys
  congr 1
  -- Reassociate the map and flatMap and project each block receipt.
  simp only [List.flatMap_map,Function.comp_def,blockPrepareReceipt_value]
  rfl

theorem prepareReceipt_cost_components (p : Placement) (d : Nat) (f : Formula) :
    (prepareReceipt p d f).2 =
      (copies p).length*p.slots.length +
      (((copies p).zipIdx).map fun z => (blockPrepareReceipt p d f z.1 z.2).2).sum +
      2^(2*p.k) := by
  simp [prepareReceipt,copyFilterReceipt_value,copyFilterReceipt_scans,
    filterReceipt_exact,words_length,List.map_map,Function.comp_def]

#print axioms termCandidateReceipt_value
#print axioms termCandidateReceipt_cost
#print axioms filterMapReceipt_value
#print axioms filterMapReceipt_cost
#print axioms occupiedTermsReceipt_value
#print axioms occupiedTermsReceipt_cost
#print axioms preparedSlotReceipt_value
#print axioms blockPrepareReceipt_value
#print axioms blockPrepareReceipt_cost
#print axioms prepareReceipt_value
#print axioms prepareReceipt_cost_components
end GIR.Complexity
