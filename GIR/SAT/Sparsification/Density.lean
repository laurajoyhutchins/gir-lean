import GIR.SAT.Sparsification.Bridge
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCountProgram
import GIR.SAT.Reduction

/-! GIR.CNF.Literal-slot bound at the actual GIR occurrence-copy boundary.
The proof of leaf_literal_degree_le is extracted from SparseBudget.leaf_occurrences_le,
openai/math 4eaee87548250b2682affda7d05d947c05554bae (Apache-2.0). -/
namespace GIR.SAT.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open Finset
open scoped BigOperators

variable {n : Nat}

theorem leaf_literal_degree_le (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) (k M : ℕ)
    (hM : 2 ≤ M) (hWidth : ∀ C ∈ F, C.card ≤ k)
    (hTerminal : SparsePriority.select F M = none) (x : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)) :
    (F.filter (fun C => x ∈ C)).card ≤ ∑ j ∈ range k, M ^ j := by
  calc
    (F.filter (fun C => x ∈ C)).card ≤
        ∑ j ∈ range (k + 1), if j = 0 then 0 else M ^ (j - 1) := by
      apply Sunflower.literal_total_occurrence_le F k _ x hWidth
      intro j _
      rcases j with _ | j
      · have hempty : F.filter (fun C => C.card = 0 ∧ x ∈ C) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro C hC
          obtain ⟨_, hc, hx⟩ := Finset.mem_filter.mp hC
          rw [Finset.card_eq_zero.mp hc] at hx
          simp at hx
        rw [hempty]
        simp
      · cases j with
        | zero => simpa using Sunflower.unit_literal_occurrence_le F x
        | succ j =>
          have hd := SparsePriority.select_none_degree_lt (F := F) (M := M)
            (c := j + 1 + 1) (H := {x}) (by omega) hTerminal (by simp) (by simp)
          simpa [SparsePriority.degree, DisjointBranch.selected] using hd.le
    _ = ∑ j ∈ range k, M ^ j := by rw [Finset.sum_range_succ']; simp

def literalEquiv (n : Nat) : (Fin n × Bool) ≃ OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n) where
  toFun p := ⟨p.1, p.2⟩
  invFun l := (l.variable, l.positive)
  left_inv := by intro p; cases p; rfl
  right_inv := by intro l; cases l; rfl

/-- Sum over literal polarities, not merely clauses mentioning a variable.
No no-tautology hypothesis is needed for this bound on the set representation. -/
theorem leaf_literalMass_le (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) (M : Nat)
    (hM : 2 ≤ M) (hWidth : ∀ C ∈ F, C.card ≤ 3)
    (hTerminal : SparsePriority.select F M = none) :
    SunflowerBranch.literalMass F ≤ 4 * M ^ 2 * n := by
  classical
  letI : Fintype (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)) := Fintype.ofEquiv (Fin n × Bool) (literalEquiv n)
  have hc : Fintype.card (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)) = n * 2 := by
    rw [Fintype.card_congr (literalEquiv n).symm]
    simp
  have hsum : (∑ j ∈ range 3, M ^ j) ≤ 2 * M ^ 2 := by
    simp [Finset.sum_range_succ]
    nlinarith
  unfold SunflowerBranch.literalMass
  calc
    ∑ C ∈ F, C.card =
        ∑ C ∈ F, ∑ l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n), if l ∈ C then (1 : Nat) else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n), ∑ C ∈ F, if l ∈ C then (1 : Nat) else 0 :=
      Finset.sum_comm
    _ = ∑ l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n), (F.filter (fun C => l ∈ C)).card := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ _l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n), 2 * M ^ 2 :=
      Finset.sum_le_sum (fun l _ => (leaf_literal_degree_le F 3 M hM hWidth hTerminal l).trans hsum)
    _ = 4 * M ^ 2 * n := by
      simp [hc]
      <;> ring

theorem raw_mass_eq (F : RawCNF n) (hC : ∀ C ∈ F, C.Nodup)
    (hF : (F.map ExecCNF.clauseSet).Nodup) :
    (F.map List.length).sum = SunflowerBranch.literalMass (ExecCNF.formulaSet F) := by
  induction F with
  | nil => simp [SunflowerBranch.literalMass, ExecCNF.formulaSet]
  | cons C F ih =>
    have hd := List.nodup_cons.mp
      (show (ExecCNF.clauseSet C :: F.map ExecCNF.clauseSet).Nodup from hF)
    have hnot : ExecCNF.clauseSet C ∉ ExecCNF.formulaSet F := by
      simpa [ExecCNF.formulaSet] using hd.1
    have hnC := hC C (by simp)
    have hnF : ∀ D ∈ F, D.Nodup := fun D hD => hC D (List.mem_cons_of_mem _ hD)
    have hc : (ExecCNF.clauseSet C).card = C.length := List.toFinset_card_of_nodup hnC
    rw [List.map_cons, List.sum_cons, ExecCNF.formulaSet_cons]
    unfold SunflowerBranch.literalMass
    rw [Finset.sum_insert hnot, hc]
    exact congrArg (fun x => C.length + x) (ih hnF hd.2)

theorem toGIR_flatten_length (F : RawCNF n) :
    (toGIR F).flatten.length = (F.map List.length).sum := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    change ((C.map (fun l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n) => (l.variable.val, l.positive))) ++
      (toGIR F).flatten).length = C.length + (F.map List.length).sum
    rw [List.length_append, List.length_map, ih]

/-- The actual reduction allocates no more than 4*M^2*n variables on a
duplicate-free terminal raw formula. This is a size theorem, not the
assignment-multiplicity or leaf-correctness theorem. -/
theorem reduction_size_le (F : RawCNF n) (M : Nat)
    (hM : 2 ≤ M) (hC : ∀ C ∈ F, C.Nodup)
    (hF : (F.map ExecCNF.clauseSet).Nodup) (hw : ∀ C ∈ F, C.length ≤ 3)
    (ht : SparsePriority.select (ExecCNF.formulaSet F) M = none) :
    (GIR.SAT.Occurrence.reduce n (toGIR F)).n ≤ 4 * M ^ 2 * n := by
  change ((toGIR F).flatten.map Prod.fst).length ≤ _
  rw [List.length_map, toGIR_flatten_length, raw_mass_eq F hC hF]
  exact leaf_literalMass_le _ M hM (formulaSet_width_le F hw) ht

#print axioms leaf_literal_degree_le
#print axioms leaf_literalMass_le
#print axioms raw_mass_eq
#print axioms reduction_size_le

end GIR.SAT.Sparsification
