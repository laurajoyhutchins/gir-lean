import GIR.Complexity.Composition.PolyTSparsificationTransport
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority

/-! Proof-only transport through the injective representation of typed literals.
The actual selector continues to operate on the concrete lists. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.CNF (Formula)
set_option maxHeartbeats 800000

abbrev TLit (n : Nat) := SAT.Literal (Fin n)
abbrev TClause (n : Nat) := SAT.Clause (Fin n)
abbrev TFormula (n : Nat) := SAT.CNF (Fin n)

def literalEmbedding (n : Nat) : TLit n ↪ GIR.CNF.Literal where
  toFun l := (l.variable.val,l.positive)
  inj' := by
    intro a b h
    cases a with | mk av ap =>
      cases b with | mk bv bp =>
        have h' : av.val = bv.val ∧ ap = bp := Prod.mk.inj h
        exact SAT.Literal.mk.injEq _ _ _ _ |>.mpr ⟨Fin.ext h'.1,h'.2⟩

def clauseEmbedding (n : Nat) : TClause n ↪ Finset GIR.CNF.Literal :=
  (Finset.mapEmbedding (literalEmbedding n)).toEmbedding

def represented {n : Nat} (f : Formula) (F : TFormula n) : Prop :=
  ExecCNF.formulaSet f = F.map (clauseEmbedding n)

@[simp] theorem clauseEmbedding_card {n : Nat} (H : TClause n) :
    (clauseEmbedding n H).card = H.card := Finset.card_map _

@[simp] theorem clauseEmbedding_subset {n : Nat} (H C : TClause n) :
    clauseEmbedding n H ⊆ clauseEmbedding n C ↔ H ⊆ C := Finset.map_subset_map

@[simp] theorem encoded_clause {n : Nat} (H : List (TLit n)) :
    ExecCNF.clauseSet (H.map (literalEmbedding n)) = clauseEmbedding n (ExecCNF.clauseSet H) := by
  ext x
  simp [clauseEmbedding, ExecCNF.mem_clauseSet, Finset.mem_map]

/-- Selected concrete records count exactly the typed selected finite set. -/
theorem selected_degree {n : Nat} {f : Formula} {F : TFormula n} {h : Clause} {H : TClause n}
    (hr : represented f F) (hc : ExecCNF.clauseSet h = clauseEmbedding n H)
    (hn : ∀ c ∈ f, c.Nodup) (hd : (f.map ExecCNF.clauseSet).Nodup) (w : Nat) :
    (selected f w h).length = SparsePriority.degree F w H := by
  rw [selected_length f w h hn hd, hr, hc, Finset.filter_map, Finset.card_map]
  unfold SparsePriority.degree DisjointBranch.selected
  congr 1
  ext C
  simp

/-- All possible selected candidates have a nonempty, duplicate-free core
of one of the three allowed shapes. -/
theorem candidate_shape {f : Formula} {p : Candidate} (hp : p ∈ candidates f) :
    (∃ l ∈ f.flatten, p = (2,[l])) ∨
    (∃ l ∈ f.flatten, ∃ r ∈ f.flatten, l ≠ r ∧ p = (3,[l,r])) ∨
    (∃ l ∈ f.flatten, p = (3,[l])) := by
  simp only [candidates,List.mem_append,List.mem_map] at hp
  rcases hp with (⟨h,hh,rfl⟩ | ⟨h,hh,rfl⟩) | ⟨h,hh,rfl⟩
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hh
    exact Or.inl ⟨l,hl,rfl⟩
  · obtain ⟨l,hl,hl'⟩ := List.mem_flatMap.mp hh
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl'
    obtain ⟨hr',hne⟩ := List.mem_filter.mp hr
    exact Or.inr (Or.inl ⟨l,hl,r,hr',by simpa using hne,rfl⟩)
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hh
    exact Or.inr (Or.inr ⟨l,hl,rfl⟩)

theorem candidate_core_nodup {f : Formula} {p : Candidate} (hp : p ∈ candidates f) : p.2.Nodup := by
  rcases candidate_shape hp with ⟨l,_,rfl⟩ | ⟨l,_,r,_,hne,rfl⟩ | ⟨l,_,rfl⟩ <;> simp_all

/-- Any literal of a represented formula has a typed preimage. -/
theorem flatten_preimage {n : Nat} {f : Formula} {F : TFormula n} (hr : represented f F)
    {l : GIR.CNF.Literal} (hl : l ∈ f.flatten) : ∃ a : TLit n, literalEmbedding n a = l := by
  obtain ⟨c,hc,hlc⟩ := List.mem_flatten.mp hl
  have hm : ExecCNF.clauseSet c ∈ F.map (clauseEmbedding n) := by
    rw [← hr]
    exact ExecCNF.mem_formulaSet.mpr ⟨c,hc,rfl⟩
  obtain ⟨C,_,hC⟩ := Finset.mem_map.mp hm
  have hmem : l ∈ (C.map (literalEmbedding n)) := by
    change l ∈ clauseEmbedding n C
    rw [hC]
    exact ExecCNF.mem_clauseSet.mpr hlc
  obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hmem
  exact ⟨a,ha⟩

/-- Every literal of a typed clause appearing in a represented formula is
present in the executable flattened list. -/
theorem typed_member_flatten {n : Nat} {f : Formula} {F : TFormula n} (hr : represented f F)
    {C : TClause n} (hC : C ∈ F) {a : TLit n} (ha : a ∈ C) : literalEmbedding n a ∈ f.flatten := by
  have hm : clauseEmbedding n C ∈ ExecCNF.formulaSet f := by
    rw [hr]
    exact Finset.mem_map.mpr ⟨C,hC,rfl⟩
  obtain ⟨c,hc,he⟩ := ExecCNF.mem_formulaSet.mp hm
  apply List.mem_flatten.mpr
  refine ⟨c,hc,ExecCNF.mem_clauseSet.mp ?_⟩
  rw [he]
  exact Finset.mem_map.mpr ⟨a,ha,rfl⟩

#print axioms selected_degree
#print axioms candidate_shape
#print axioms candidate_core_nodup
#print axioms flatten_preimage
#print axioms typed_member_flatten
end GIR.Complexity.PolyTSparsificationSyntax
