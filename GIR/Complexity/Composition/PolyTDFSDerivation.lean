import GIR.Complexity.Composition.PolyTBranchTransport
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudget
import GIR.Complexity.Parameters.SparsificationSchedule
import Mathlib.Data.Fintype.Sum

/-! The concrete selector produces a finite proof-only derivation.
Reuses the source's literal-mass decrease and charged path lemmas.
No tree or typed finite-set representation is retained by the counter. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.CNF (Formula)
set_option maxHeartbeats 1000000

structure Normalized {n : Nat} (f : Formula) (F : TFormula n) : Prop where
  repr : represented f F
  literal_nodup : ∀ c ∈ f, c.Nodup
  clause_nodup : (f.map ExecCNF.clauseSet).Nodup
  width : SAT.WidthAtMost 3 F
  antichain : SunflowerBranch.Antichain F
  not_tautological : ∀ C ∈ F, ¬ C.IsTautology

theorem Normalized.initial {n : Nat} {f : Formula} {F : TFormula n}
    (hr : represented f F) (hw : SAT.WidthAtMost 3 F) : Normalized (normalize f) (SAT.normalize F) :=
  ⟨represented_normalize hr, normalize_literals_distinct f, normalize_distinct f,
    fun C hc => hw C (SAT.normalize_subset F hc), SunflowerBranch.antichain_normalize F,
    fun _ hc => SAT.normalize_not_tautology hc⟩

theorem Normalized.children {n : Nat} {f : Formula} {F : TFormula n} {m : Nat}
    (hv : Normalized f F) {p : Candidate} (hs : priority (f,m) = some p)
    {H : TClause n} (he : ExecCNF.clauseSet p.2 = clauseEmbedding n H)
    (hp : SparsePriority.Priority F m p.1 H) :
    Normalized (split f p.1 p.2).1 (DisjointBranch.childA F p.1 H) ∧
    Normalized (split f p.1 p.2).2 (DisjointBranch.childB F p.1 H) := by
  obtain ⟨ha,hb⟩ := represented_split hv.repr he hv.literal_nodup p.1
  obtain ⟨hna,hnb,hla,hlb⟩ := split_distinct f p.1 p.2 hv.literal_nodup
    (candidate_core_nodup (priority_sound (f,m) p hs).1)
  obtain ⟨C,hC,hcw,hCH⟩ := hp.exists_clause
  have hsel : (DisjointBranch.selected F p.1 H).Nonempty :=
    ⟨C,DisjointBranch.mem_selected.mpr ⟨hC,hcw,hCH⟩⟩
  exact ⟨⟨ha,hla,hna,DisjointBranch.childA_widthAtMost hv.width hsel hp.core_proper,
    DisjointBranch.childA_antichain _ _ _,DisjointBranch.childA_not_tautological hv.not_tautological hsel⟩,
    ⟨hb,hlb,hnb,DisjointBranch.childB_widthAtMost hv.width hsel (Finset.card_pos.mp hp.core_nonempty) hp.core_proper,
    DisjointBranch.childB_antichain _ _ _,DisjointBranch.childB_not_tautological hv.not_tautological⟩⟩

/-- The source `SparseCountProgram.priority_literalMass_lt` argument, isolated
from its legacy stack-controller imports. -/
theorem priority_mass_decrease {n m w : Nat} {F : TFormula n} {H : TClause n}
    (hm : 2 ≤ m) (hp : SparsePriority.Priority F m w H) :
    SunflowerBranch.literalMass (DisjointBranch.childA F w H) < SunflowerBranch.literalMass F ∧
    SunflowerBranch.literalMass (DisjointBranch.childB F w H) < SunflowerBranch.literalMass F := by
  obtain ⟨⟨C,hC,hcw,hCH⟩,hpos,hproper,hdegree⟩ := hp.spec
  have hsel : (DisjointBranch.selected F w H).Nonempty :=
    ⟨C,DisjointBranch.mem_selected.mpr ⟨hC,hcw,hCH⟩⟩
  have hpow : m ≤ m^(w-H.card) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < m) (by omega : 1 ≤ w-H.card)
  exact ⟨DisjointBranch.literalMass_childA_lt hsel hproper,
    DisjointBranch.literalMass_childB_lt (Finset.card_pos.mp hpos) hproper (hm.trans (hpow.trans hdegree))⟩

/-- Semantic model space over exactly the declared variable type. -/
abbrev TypedModel {n : Nat} (F : TFormula n) :=
  { a : SAT.Assignment (Fin n) // F.eval a = true }

/-- Disjoint sparsification partitions the parent model type into a sum
of its two actual child model types. Branch selection is decidable;
the inverse forgets the branch tag and retains the same assignment. -/
def branchModelEquiv {n : Nat} (F : TFormula n) (w : Nat) (H : TClause n) :
    TypedModel F ≃
      TypedModel (DisjointBranch.childA F w H) ⊕
        TypedModel (DisjointBranch.childB F w H) where
  toFun a :=
    if h : (DisjointBranch.childA F w H).eval a.val = true then
      .inl ⟨a.val, h⟩
    else
      .inr ⟨a.val, ((DisjointBranch.eval_children_iff a.val F w H).mp
        a.property).resolve_left h⟩
  invFun
    | .inl a => ⟨a.val, (DisjointBranch.eval_children_iff a.val F w H).mpr
        (.inl a.property)⟩
    | .inr b => ⟨b.val, (DisjointBranch.eval_children_iff b.val F w H).mpr
        (.inr b.property)⟩
  left_inv a := by
    dsimp only
    split <;> rfl
  right_inv p := by
    cases p with
    | inl a =>
      dsimp only
      simp only [dif_pos a.property]
    | inr b =>
      have h : ¬ (DisjointBranch.childA F w H).eval b.val = true :=
        fun ha => DisjointBranch.children_disjoint b.val F w H ⟨ha, b.property⟩
      dsimp only
      simp only [dif_neg h]

/-- Count conservation is now the cardinality law for the sum type. -/
theorem branch_count_eq_sum {n : Nat} (F : TFormula n) (w : Nat) (H : TClause n) :
    SAT.count F = SAT.count (DisjointBranch.childA F w H) +
      SAT.count (DisjointBranch.childB F w H) := by
  simpa only [TypedModel, Fintype.card_sum, ← SAT.count_eq_card_subtype] using
    Fintype.card_congr (branchModelEquiv F w H)

#print axioms branchModelEquiv
#print axioms branch_count_eq_sum

/-- A logical witness of the branches of the actual concrete selector. -/
inductive ConcreteDerivation {n : Nat} (m : Nat) : Formula → TFormula n → BranchTree.Tree → Prop
  | leaf {f F} : Normalized f F → priority (f,m) = none → ConcreteDerivation m f F .leaf
  | branch {f F p H A B} : Normalized f F → priority (f,m) = some p →
      SparsePriority.Priority F m p.1 H →
      ConcreteDerivation m (split f p.1 p.2).1 (DisjointBranch.childA F p.1 H) A →
      ConcreteDerivation m (split f p.1 p.2).2 (DisjointBranch.childB F p.1 H) B →
      ConcreteDerivation m f F (.branch A B)

theorem exists_concreteDerivation {n m : Nat} {f : Formula} {F : TFormula n}
    (hm : 2 ≤ m) (hv : Normalized f F) : ∃ t, ConcreteDerivation m f F t := by
  generalize he : SunflowerBranch.literalMass F = r
  induction r using Nat.strong_induction_on generalizing f F with
  | ind r ih =>
    cases hs : priority (f,m) with
    | none => exact ⟨.leaf,.leaf hv hs⟩
    | some p =>
      obtain ⟨H,hH,hp⟩ := typed_priority_some hv.repr hv.width hv.literal_nodup hv.clause_nodup (by omega) hs
      obtain ⟨ha,hb⟩ := hv.children hs hH hp
      obtain ⟨hma,hmb⟩ := priority_mass_decrease hm hp
      obtain ⟨A,hA⟩ := ih _ (he ▸ hma) ha rfl
      obtain ⟨B,hB⟩ := ih _ (he ▸ hmb) hb rfl
      exact ⟨.branch A B,.branch hv hs hp hA hB⟩

/-- Every path in the concrete derivation is a charged source path.
Tie-breaking is not part of the charging assumptions. -/
theorem ConcreteDerivation.selectedPaths {n m : Nat} {f : Formula} {F : TFormula n} {t : BranchTree.Tree}
    (h : ConcreteDerivation m f F t) :
    ∀ p ∈ t.paths, ∃ G, SparseCharging.SelectedPath m F p G := by
  induction h with
  | @leaf f F hv hs =>
    intro p hp
    simp only [BranchTree.Tree.paths,Finset.mem_singleton] at hp
    subst p
    exact ⟨F,.nil F⟩
  | @branch f F p H A B hv hs hpriority hA hB ihA ihB =>
    intro q hq
    simp only [BranchTree.Tree.paths,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hq
    rcases hq with rfl | ⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩
    · exact ⟨F,.nil F⟩
    · obtain ⟨G,hG⟩ := ihA r hr
      exact ⟨G,.step false hpriority hG⟩
    · obtain ⟨G,hG⟩ := ihB r hr
      exact ⟨G,.step true hpriority hG⟩

theorem ConcreteDerivation.normalized {n m : Nat} {f : Formula} {F : TFormula n} {t : BranchTree.Tree}
    (h : ConcreteDerivation m f F t) : Normalized f F := by cases h <;> assumption

#print axioms Normalized.initial
#print axioms Normalized.children
#print axioms exists_concreteDerivation
#print axioms ConcreteDerivation.selectedPaths

/-! Scheduled path charge for the concrete selector. -/
@[simp] theorem width_three_depth (M : Nat) : SparseCharging.depthConstant 3 M = 4+12*M := by
  simp [SparseCharging.depthConstant,Finset.sum_range_succ]
  ring

@[simp] theorem width_three_right : SparseCharging.rightConstant 3 = 16 := by
  norm_num [SparseCharging.rightConstant,Finset.sum_range_succ]

theorem schedule_real_budget (n : Nat) :
    (16 : ℝ) / sparsificationThreshold n *
      Real.logb 2 (4 * ((4+12*sparsificationThreshold n : Nat) : ℝ) * sparsificationThreshold n) ≤
      1 / (scheduleScale n : ℝ) := by
  let M := sparsificationThreshold n
  let s := scheduleScale n
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by have := sparsificationThreshold_ge n; omega)
  have hsr : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by have := scheduleScale_ge n; omega)
  have hceil : Real.logb 2 (4 * ((4+12*M : Nat) : ℝ) * M) ≤
      (Nat.clog 2 (4*(4+12*M)*M) : ℝ) := by
    have h := Nat.le_ceil (Real.logb (2 : ℕ) (4*(4+12*M)*M : ℕ))
    rw [Real.natCeil_logb_natCast 2 (4*(4+12*M)*M)] at h
    simpa using h
  have ht : (16 : ℝ) * Nat.clog 2 (4*(4+12*M)*M) * s ≤ M := by
    exact_mod_cast sparsification_dyadic_budget n
  change (16 : ℝ) / M * _ ≤ 1 / s
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ hMr hsr).mpr
  simpa using (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil (by norm_num : (0:ℝ) ≤ 16)) hsr.le).trans ht

/-- Bound *all* visits of the concrete derivation, with exact integer
rounding and a fixed uniform threshold. -/
theorem ConcreteDerivation.scheduled_visit_bound {n : Nat} {f : Formula} {F : TFormula n} {t : BranchTree.Tree}
    (h : ConcreteDerivation (sparsificationThreshold n) f F t) :
    t.nodeCount ≤ ((4+12*sparsificationThreshold n)*n+1)^2 * 2^(sparseVisitExponent n) := by
  let M := sparsificationThreshold n
  let C := 4+12*M
  let A := sparseVisitNumerator n
  have hM : 16 ≤ M := sparsificationThreshold_ge n
  have hM' : 2 ≤ M := by omega
  have hv := h.normalized
  have hdepth : ∀ p ∈ t.paths, p.length ≤ C*n := by
    intro p hp
    obtain ⟨G,hG⟩ := h.selectedPaths p hp
    simpa [C] using hG.length_le hM' hv.antichain hv.not_tautological hv.width
  have hB : ∀ p ∈ t.paths, p.count true ≤ 16*n/M := by
    intro p hp
    obtain ⟨G,hG⟩ := h.selectedPaths p hp
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    simpa using hG.count_true_mul_le hM' hv.antichain hv.not_tautological hv.width
  have hMpos : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hceil : Real.logb 2 (4 * ((4+12*M : Nat) : ℝ) * M) ≤
      (Nat.clog 2 (4*(4+12*M)*M) : ℝ) := by
    have h := Nat.le_ceil (Real.logb (2 : ℕ) (4*(4+12*M)*M : ℕ))
    rw [Real.natCeil_logb_natCast 2 (4*(4+12*M)*M)] at h
    simpa using h
  have hbudget : (16 : ℝ)/M * Real.logb 2 (4 * (C : ℝ) * M) ≤ (A : ℝ)/M := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hMr.le
    have h := mul_le_mul_of_nonneg_left hceil (by norm_num : (0:ℝ) ≤ 16)
    simpa [A,sparseVisitNumerator,M,C] using h
  have hr := SparseBudget.nodeCount_le t C 16 n M ((A:ℝ)/M)
    (by dsimp [C]; omega) (by decide) hM hbudget hdepth hB
  have hround : ((n*A:Nat):ℝ)/M ≤ ((n*A/M+1:Nat):ℝ) := by
    apply (div_le_iff₀ hMr).mpr
    exact_mod_cast (show n*A ≤ (n*A/M+1)*M by
      have hm := Nat.mod_lt (n*A) hMpos
      have hd := Nat.div_add_mod (n*A) M
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n*A/M) M]
      omega)
  have hpow : (2 : ℝ)^((A:ℝ)/M*(n:ℝ)) ≤ (2 : ℝ)^(n*A/M+1 : Nat) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simpa only [Nat.cast_mul,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hround
  have hr' := hr.trans (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ ((C*n+1:Nat):ℝ)^2))
  exact_mod_cast hr'

#print axioms schedule_real_budget
#print axioms ConcreteDerivation.scheduled_visit_bound
end GIR.Complexity.PolyTSparsificationSyntax
