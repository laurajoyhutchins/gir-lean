import GIR.Complexity.Geography.PreparedCoefficientWork
import GIR.Complexity.Geography.PlacementScans
import GIR.Geography.PreparedRetrieval

/-! Value-preserving receipt for canonical preparation. Charges coefficient
length/distance scans and binomial iterations, candidate visits, incidence
and block visits, copy-filter scans, and hint-filter candidates. Does not
charge deduplication, word construction, lookup payloads, marker arithmetic,
nor finite-machine bit transitions. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval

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
  simp [termCandidateReceipt,coefficientReceipt_value]

theorem termCandidateReceipt_cost (p : Placement) (d : Nat) (s t : Slot) (W : Nat)
    (hs : s.mask.length ≤ W) (ht : t.mask.length ≤ W) :
    (termCandidateReceipt p d s t).2 ≤ 4*(W+1)+1 :=
  Nat.add_le_add_right (coefficientReceipt_cost s.mask t.mask d W hs ht) 1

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

theorem occupiedTermsReceipt_cost (p : Placement) (d : Nat) (b : List Slot) (s : Slot)
    (W : Nat) (hs : s.mask.length ≤ W) (hw : ∀ t ∈ b, t.mask.length ≤ W) :
    (occupiedTermsReceipt p d b s).2 ≤ b.length*(4*(W+1)+1) :=
  filterMapReceipt_cost _ _ _ (fun t ht => termCandidateReceipt_cost p d s t W hs (hw t ht))

def preparedSlotReceipt (p : Placement) (d : Nat) (f : GIR.CNF.Formula)
    (j : Nat) (b : List Slot) (s : Slot) : Incidence × Nat :=
  let out := occupiedTermsReceipt p d b s
  (⟨s.edge,j,s.mask,((f[s.edge.1]!).find? (fun l => l.1 == s.edge.2)).map Prod.snd |>.getD false,
    out.1⟩,out.2+1)

theorem preparedSlotReceipt_value (p : Placement) (d : Nat) (f : GIR.CNF.Formula)
    (j : Nat) (b : List Slot) (s : Slot) :
    (preparedSlotReceipt p d f j b s).1 = preparedSlot p d f j b s := by
  simp [preparedSlotReceipt,preparedSlot,occupiedTermsReceipt_value]

def blockPrepareReceipt (p : Placement) (d : Nat) (f : GIR.CNF.Formula)
    (b : List Slot) (j : Nat) : List Incidence × Nat :=
  let out := b.map (preparedSlotReceipt p d f j b)
  (out.map Prod.fst,(out.map Prod.snd).sum+1)

theorem blockPrepareReceipt_value (p : Placement) (d : Nat) (f : GIR.CNF.Formula)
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

theorem blockPrepareReceipt_cost (p : Placement) (d : Nat) (f : GIR.CNF.Formula)
    (b : List Slot) (j B W : Nat) (hb : b.length ≤ B)
    (hw : ∀ s ∈ b, s.mask.length ≤ W) :
    (blockPrepareReceipt p d f b j).2 ≤ b.length*(B*(4*(W+1)+1)+1)+1 := by
  have hh := sum_map_bound b (fun s => (preparedSlotReceipt p d f j b s).2)
    (B*(4*(W+1)+1)+1) (by
      intro s hs
      have h := occupiedTermsReceipt_cost p d b s W (hw s hs) hw
      exact Nat.add_le_add_right (Nat.le_trans h (Nat.mul_le_mul_right _ hb)) 1)
  simpa [blockPrepareReceipt,List.map_map,Function.comp_def] using Nat.add_le_add_right hh 1

/-- Full prepared value, with separately identified structural charges. -/
def prepareReceipt (p : Placement) (d : Nat) (f : GIR.CNF.Formula) : Prepared × Nat :=
  let bs := copyFilterReceipt p
  let out := bs.1.zipIdx.map fun (b,j) => blockPrepareReceipt p d f b j
  let ks := filterReceipt (fun s : Mask => decide (weight s ≤ d)) (words (2*p.k))
  (⟨p,ks.1,bs.1,out.flatMap Prod.fst,d⟩,bs.2+(out.map Prod.snd).sum+ks.2)

theorem prepareReceipt_value (p : Placement) (d : Nat) (f : GIR.CNF.Formula) :
    (prepareReceipt p d f).1 = prepare p d f := by
  simp only [prepareReceipt,copyFilterReceipt_value,filterReceipt_exact]
  unfold prepare hintKeys
  congr 1
  simp only [List.flatMap_map,Function.comp_def,blockPrepareReceipt_value]
  rfl

theorem prepareReceipt_cost_components (p : Placement) (d : Nat) (f : GIR.CNF.Formula) :
    (prepareReceipt p d f).2 =
      (copies p).length*p.slots.length +
      (((copies p).zipIdx).map fun z => (blockPrepareReceipt p d f z.1 z.2).2).sum +
      2^(2*p.k) := by
  simp [prepareReceipt,copyFilterReceipt_value,copyFilterReceipt_scans,
    filterReceipt_exact,words_length,List.map_map,Function.comp_def]

private theorem zipIdx_charge_le (xs : List α) (start : Nat)
    (cost : α × Nat → Nat) (bound : α → Nat)
    (h : ∀ x ∈ xs, ∀ j, cost (x,j) ≤ bound x) :
    ((xs.zipIdx start).map cost).sum ≤ (xs.map bound).sum := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp) start)
      (ih (start+1) (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem sum_block_charge (bs : List (List α)) (C : Nat) :
    (bs.map fun b => b.length*C+1).sum = (bs.map List.length).sum*C+bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul]; omega

/-- Structural bound on all currently charged preparation operations.
The candidate charge is linear in mask width, not exponential. -/
theorem prepareReceipt_cost_bound (p : Placement) (d : Nat) (f : GIR.CNF.Formula) (B W : Nat)
    (hb : ∀ b ∈ copies p, b.length ≤ B)
    (hw : ∀ b ∈ copies p, ∀ s ∈ b, s.mask.length ≤ W) :
    (prepareReceipt p d f).2 ≤ (copies p).length*p.slots.length +
      p.slots.length*(B*(4*(W+1)+1)+1)+(copies p).length+2^(2*p.k) := by
  rw [prepareReceipt_cost_components]
  have h := zipIdx_charge_le (copies p) 0
    (fun z => (blockPrepareReceipt p d f z.1 z.2).2)
    (fun b => b.length*(B*(4*(W+1)+1)+1)+1)
    (fun b hm j => blockPrepareReceipt_cost p d f b j B W (hb b hm) (hw b hm))
  rw [sum_block_charge,copies_total_length] at h
  omega

private theorem occupiedCopies_le_slots (p : Placement) : (copies p).length ≤ p.slots.length := by
  have h (bs : List (List Slot)) (h : ∀ b ∈ bs, b ≠ []) : bs.length ≤ (bs.map List.length).sum := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
      have hb : 1 ≤ b.length := by
        cases b with
        | nil => exact False.elim (h [] (by simp) rfl)
        | cons x xs => simp
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  rw [← copies_total_length p]
  exact h _ (copies_nonempty p)

/-- Actual geographic allocation supplies both the width and the block
capacity hypotheses. This bound still excludes unmetered bit operations. -/
theorem placed_prepareReceipt_cost (g k n d : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    (prepareReceipt (place g k n (f.map (List.map Prod.fst))) d f).2 ≤
      (3*n)*(3*n) + (3*n)*(2^(2*k)*(4*(2*k+1)+1)+1) + 3*n + 2^(2*k) := by
  let rows := f.map (List.map Prod.fst)
  let p := place g k n rows
  have hb : ∀ b ∈ copies p, b.length ≤ 2^(2*k) := fun b h =>
    Nat.le_trans (place_copy_capacity g k n rows hg hv b h) (statsRun_bounds (2*k) k).1
  have hw : ∀ b ∈ copies p, ∀ s ∈ b, s.mask.length ≤ 2*k := by
    intro b h s hs
    have hm : s ∈ p.slots := by
      unfold copies at h
      obtain ⟨key,_,rfl⟩ := List.mem_map.mp h
      exact (List.mem_filter.mp hs).1
    exact Nat.le_of_eq ((mem_addresses k s.mask).mp (place_mask_mem g k n rows s hm)).1
  have hc := prepareReceipt_cost_bound p d f (2^(2*k)) (2*k) hb hw
  have hs : p.slots.length ≤ 3*n := by
    change (place g k n rows).slots.length ≤ 3*n
    rw [place_slots]
    simpa using edges_bound n rows hv
  have hcopy := Nat.le_trans (occupiedCopies_le_slots p) hs
  have hk : p.k = k := rfl
  rw [hk] at hc
  exact Nat.le_trans hc (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hcopy hs) (Nat.mul_le_mul_right _ hs)) hcopy) _)

#print axioms prepareReceipt_cost_bound
#print axioms placed_prepareReceipt_cost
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
