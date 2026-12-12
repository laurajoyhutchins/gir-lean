import GIR.Complexity.Composition.PolyTDFSDerivation
import GIR.SAT.Sparsification.Density
import GIR.SAT.Sparsification.TerminalAdmission
import GIR.Complexity.Parameters.SparsificationSchedule
import GIR.Complexity.Composition.PolyTConcreteLeafResources

/-! A normalized terminal reached by the actual selector satisfies the
concrete leaf's admission bounds. No terminal service is assumed. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.CNF (Formula)
open GIR.SAT.Occurrence
set_option maxHeartbeats 1000000

theorem Normalized.literal_width {n : Nat} {f : Formula} {F : TFormula n}
    (hv : Normalized f F) {c : Clause} (hc : c ∈ f) : c.length ≤ 3 := by
  have hm : ExecCNF.clauseSet c ∈ F.map (clauseEmbedding n) := by
    rw [← hv.repr]
    exact ExecCNF.mem_formulaSet.mpr ⟨c,hc,rfl⟩
  obtain ⟨C,hC,he⟩ := Finset.mem_map.mp hm
  have hcard : c.length = C.card := by
    rw [← List.toFinset_card_of_nodup (hv.literal_nodup c hc)]
    change (ExecCNF.clauseSet c).card = _
    rw [← he,clauseEmbedding_card]
  rw [hcard]
  exact hv.width C hC

theorem Normalized.literal_in_range {n : Nat} {f : Formula} {F : TFormula n}
    (hv : Normalized f F) {c : Clause} (hc : c ∈ f) {l : GIR.CNF.Literal} (hl : l ∈ c) : l.1 < n := by
  obtain ⟨a,rfl⟩ := flatten_preimage hv.repr (List.mem_flatten.mpr ⟨c,hc,hl⟩)
  exact a.variable.isLt

theorem Normalized.validInput {n : Nat} {f : Formula} {F : TFormula n}
    (hv : Normalized f F) : GIR.SAT.Occurrence.validInput n f = true := by
  apply List.all_eq_true.mpr
  intro c hc
  rw [Bool.and_eq_true]
  refine ⟨by simpa using hv.literal_width hc,?_⟩
  apply List.all_eq_true.mpr
  intro l hl
  simpa using hv.literal_in_range hc hl

theorem Normalized.clause_length {n : Nat} {f : Formula} {F : TFormula n}
    (hv : Normalized f F) : f.length = F.card := by
  have h : (ExecCNF.formulaSet f).card = f.length := by
    simpa only [ExecCNF.formulaSet,List.length_map] using List.toFinset_card_of_nodup hv.clause_nodup
  rw [hv.repr,Finset.card_map] at h
  exact h.symm

theorem Normalized.flatten_length {n : Nat} {f : Formula} {F : TFormula n}
    (hv : Normalized f F) : f.flatten.length = SunflowerBranch.literalMass F := by
  obtain ⟨g,hg,hF⟩ := represented_lift hv.repr
  have hg' : GIR.SAT.Sparsification.toGIR g = f := hg
  have hl : ∀ c ∈ g, c.Nodup := by
    intro c hc
    apply List.Nodup.of_map (literalEmbedding n)
    apply hv.literal_nodup
    rw [← hg]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  have hd : (g.map ExecCNF.clauseSet).Nodup := by
    apply List.Nodup.of_map (clauseEmbedding n)
    have he : (g.map ExecCNF.clauseSet).map (clauseEmbedding n) = f.map ExecCNF.clauseSet := by
      rw [← hg]
      simp [encodeRaw,List.map_map,Function.comp_def]
    rw [he]
    exact hv.clause_nodup
  rw [← hg',GIR.SAT.Sparsification.toGIR_flatten_length,GIR.SAT.Sparsification.raw_mass_eq g hl hd,hF]

/-- All physical terminal assumptions in the closed leaf theorem hold
for a terminal of the actual uniform sparsification scan. -/
theorem Normalized.terminal_admits_geographicCounting {a : PolyTScheduledWidth.Ambient} {f : Formula} {F : TFormula a.length}
    (hv : Normalized f F) (ht : priority (f,sparsificationThreshold a.length) = none) :
    GIR.SAT.Occurrence.validInput a.length f = true ∧ PolyTLeafRun.TerminalSize (4*256^2) (a,f) := by
  have hm : 2 ≤ sparsificationThreshold a.length := by have := sparsificationThreshold_ge a.length; omega
  have ht' := typed_priority_none hv.repr hv.width hv.literal_nodup hv.clause_nodup (by omega) ht
  have hmass := GIR.SAT.Sparsification.leaf_literalMass_le F _ hm hv.width ht'
  have hr : (reduce a.length f).n ≤ 4*(sparsificationThreshold a.length)^2*a.length := by
    change (f.flatten.map Prod.fst).length ≤ _
    rw [List.length_map,hv.flatten_length]
    exact hmass
  exact ⟨hv.validInput,GIR.SAT.Sparsification.scheduled_terminal_dimensions 256 _ _ f
    (List.Nodup.of_map ExecCNF.clauseSet hv.clause_nodup) le_rfl hr⟩

#print axioms Normalized.literal_width
#print axioms Normalized.literal_in_range
#print axioms Normalized.validInput
#print axioms Normalized.clause_length
#print axioms Normalized.flatten_length
#print axioms Normalized.terminal_admits_geographicCounting
end GIR.Complexity.PolyTSparsificationSyntax
