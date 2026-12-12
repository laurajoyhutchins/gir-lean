import GIR.Complexity.Composition.PolyTBranchTransport
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudget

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
end GIR.Complexity.PolyTSparsificationSyntax
