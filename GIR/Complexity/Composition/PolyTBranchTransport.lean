import GIR.Complexity.Composition.PolyTPriorityTransport

/-! Transport the actual disjoint children through the literal embedding. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.CNF (Formula)
set_option maxHeartbeats 1000000

private theorem mapped_image {α β γ δ : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq δ] (e : α ↪ β) (g : γ ↪ δ)
    (u : α → γ) (v : β → δ) (h : ∀ a, g (u a) = v (e a)) (s : Finset α) :
    (s.image u).map g = (s.map e).image v := by
  ext b
  simp only [Finset.mem_map,Finset.mem_image]
  constructor
  · rintro ⟨c,⟨a,ha,rfl⟩,hc⟩
    exact ⟨e a,⟨a,ha,rfl⟩,(h a).symm.trans hc⟩
  · rintro ⟨d,⟨a,ha,rfl⟩,hd⟩
    exact ⟨u a,⟨a,ha,rfl⟩,(h a).trans hd⟩

private theorem map_absorb {n : Nat} (F : TFormula n) :
    (SAT.absorb F).map (clauseEmbedding n) =
      (F.map (clauseEmbedding n)).filter (fun c => ¬ ∃ d ∈ F.map (clauseEmbedding n), d ⊂ c) := by
  rw [Finset.filter_map]
  unfold SAT.absorb
  congr 1
  ext C
  simp only [Finset.mem_filter,Function.comp_apply,Finset.mem_map]
  have h : (∃ D ∈ F, D ⊂ C) ↔
      (∃ d, (∃ a ∈ F, clauseEmbedding n a = d) ∧ d ⊂ clauseEmbedding n C) := by
    constructor
    · rintro ⟨D,hD,hDC⟩
      exact ⟨clauseEmbedding n D,⟨D,hD,rfl⟩,Finset.map_ssubset_map.mpr hDC⟩
    · rintro ⟨d,⟨D,hD,rfl⟩,hd⟩
      exact ⟨D,hD,Finset.map_ssubset_map.mp hd⟩
  rw [h]

private theorem map_selected {n : Nat} (F : TFormula n) (w : Nat) (H : TClause n) :
    (DisjointBranch.selected F w H).map (clauseEmbedding n) =
      (F.map (clauseEmbedding n)).filter (fun c => c.card = w ∧ clauseEmbedding n H ⊆ c) := by
  rw [Finset.filter_map]
  unfold DisjointBranch.selected
  congr 1
  ext C
  simp

private theorem map_petals {n : Nat} (F : TFormula n) (w : Nat) (H : TClause n) :
    (DisjointBranch.petals F w H).map (clauseEmbedding n) =
      ((DisjointBranch.selected F w H).map (clauseEmbedding n)).image
        (fun c => c \ clauseEmbedding n H) := by
  unfold DisjointBranch.petals SunflowerBranch.petalFamily
  exact mapped_image _ _ _ _ (fun C => Finset.map_sdiff C H) _

private theorem map_units {n : Nat} (H : TClause n) :
    (DisjointBranch.negatedCoreUnits H).map (clauseEmbedding n) =
      (clauseEmbedding n H).image (fun l => {opposite l}) := by
  unfold DisjointBranch.negatedCoreUnits
  exact mapped_image _ _ _ _ (fun l => by simp [clauseEmbedding]; rfl) _

/-- Both actual children represent the source's absorbed children. -/
theorem represented_split {n : Nat} {f : Formula} {F : TFormula n} {h : Clause} {H : TClause n}
    (hr : represented f F) (he : ExecCNF.clauseSet h = clauseEmbedding n H)
    (hn : ∀ c ∈ f, c.Nodup) (w : Nat) :
    represented (split f w h).1 (DisjointBranch.childA F w H) ∧
    represented (split f w h).2 (DisjointBranch.childB F w H) := by
  have hs := split_sets f w h hn
  dsimp only at hs
  rw [hr,he,← map_selected] at hs
  constructor
  · unfold represented DisjointBranch.childA
    rw [map_absorb,Finset.map_insert,Finset.map_sdiff]
    exact hs.1
  · unfold represented DisjointBranch.childB
    rw [map_absorb,Finset.map_union,Finset.map_union,Finset.map_sdiff,map_petals,map_units]
    exact hs.2

/-- Absorption removes clauses, but never introduces repeated literals. -/
private theorem absorb_nodup_literals (f : Formula) (h : ∀ c ∈ f, c.Nodup) :
    ∀ c ∈ absorb f, c.Nodup := by
  rw [absorb_reference]
  exact fun c hc => h c (ExecCNF.absorb_subset _ hc)

theorem split_distinct (f : Formula) (w : Nat) (h : Clause)
    (hn : ∀ c ∈ f, c.Nodup) (hh : h.Nodup) :
    ((split f w h).1.map ExecCNF.clauseSet).Nodup ∧
    ((split f w h).2.map ExecCNF.clauseSet).Nodup ∧
    (∀ c ∈ (split f w h).1, c.Nodup) ∧ (∀ c ∈ (split f w h).2, c.Nodup) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [split,absorb_reference]
    exact ExecCNF.absorb_map_nodup _
  · simp only [split,absorb_reference]
    exact ExecCNF.absorb_map_nodup _
  · unfold split
    apply absorb_nodup_literals
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hh
    · exact hn c (List.mem_filter.mp hc).1
  · unfold split
    apply absorb_nodup_literals
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact hn c (List.mem_filter.mp hc).1
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
        exact (List.Sublist.nodup List.filter_sublist (hn d (List.mem_filter.mp hd).1))
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
      simp

/-- Negating a typed literal commutes with its concrete encoding. -/
@[simp] theorem encode_negate {n : Nat} (l : TLit n) :
    literalEmbedding n l.negate = opposite (literalEmbedding n l) := rfl

private theorem map_tautology {n : Nat} (C : TClause n) :
    (∃ l ∈ clauseEmbedding n C, opposite l ∈ clauseEmbedding n C) ↔ C.IsTautology := by
  constructor
  · rintro ⟨l,hl,hneg⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp hneg
    have h : b = a.negate := (literalEmbedding n).injective (he.trans (encode_negate a).symm)
    exact ⟨a,ha,h ▸ hb⟩
  · rintro ⟨a,ha,hneg⟩
    exact ⟨literalEmbedding n a,Finset.mem_map.mpr ⟨a,ha,rfl⟩,
      Finset.mem_map.mpr ⟨a.negate,hneg,encode_negate a⟩⟩

/-- Concrete normalization denotes exactly typed normalization. -/
theorem represented_normalize {n : Nat} {f : Formula} {F : TFormula n}
    (hr : represented f F) : represented (normalize f) (SAT.normalize F) := by
  unfold represented SAT.normalize
  rw [normalize_reference,ExecCNF.normalize,ExecCNF.formulaSet_absorb,
    ExecCNF.formulaSet_removeTautologies,ExecCNF.formulaSet_cleanLiterals,hr,map_absorb]
  have ht : (F.map (clauseEmbedding n)).filter (fun C => ¬ ∃ l ∈ C, opposite l ∈ C) =
      (SAT.removeTautologies F).map (clauseEmbedding n) := by
    rw [Finset.filter_map]
    unfold SAT.removeTautologies
    congr 1
    ext C
    simp only [Finset.mem_filter,Function.comp_apply,map_tautology]
  rw [ht]

/-- A concrete formula is represented by the typed list obtained by
encoding its literal positions, with no reordering. -/
def encodeRaw {n : Nat} (f : List (List (TLit n))) : Formula :=
  f.map (List.map (literalEmbedding n))

theorem represented_encodeRaw {n : Nat} (f : List (List (TLit n))) :
    represented (encodeRaw f) (ExecCNF.formulaSet f) := by
  induction f with
  | nil => simp [represented,encodeRaw]
  | cons c f ih =>
    change ExecCNF.formulaSet (c.map (literalEmbedding n) :: encodeRaw f) = _
    rw [ExecCNF.formulaSet_cons,encoded_clause,ih,ExecCNF.formulaSet_cons,Finset.map_insert]

/-- Any represented concrete formula can be lifted back to typed list
syntax preserving order and duplicate information. -/
theorem represented_lift {n : Nat} {f : Formula} {F : TFormula n}
    (hr : represented f F) : ∃ g : List (List (TLit n)), encodeRaw g = f ∧ ExecCNF.formulaSet g = F := by
  have hl : ∀ c ∈ f, ∃ d : List (TLit n), d.map (literalEmbedding n) = c := by
    intro c hc
    have hpre : ∀ l ∈ c, ∃ a : TLit n, literalEmbedding n a = l :=
      fun l hm => flatten_preimage hr (List.mem_flatten.mpr ⟨c,hc,hm⟩)
    clear hc hr
    induction c with
    | nil => exact ⟨[],rfl⟩
    | cons l rest ih =>
      obtain ⟨a,ha⟩ := hpre l (by simp)
      obtain ⟨d,hd⟩ := ih (fun x hx => hpre x (by simp [hx]))
      exact ⟨a::d,by simp [ha,hd]⟩
  have hlist : ∃ g : List (List (TLit n)), encodeRaw g = f := by
    clear hr F
    induction f with
    | nil => exact ⟨[],rfl⟩
    | cons c rest ih =>
      obtain ⟨d,hd⟩ := hl c (by simp)
      obtain ⟨g,hg⟩ := ih (fun e he => hl e (by simp [he]))
      exact ⟨d::g,by change d.map (literalEmbedding n) :: encodeRaw g = c::rest; rw [hd,hg]⟩
  obtain ⟨g,rfl⟩ := hlist
  exact ⟨g,rfl,Finset.map_injective _ ((represented_encodeRaw g).symm.trans hr)⟩

#print axioms represented_normalize
#print axioms represented_encodeRaw
#print axioms represented_lift
#print axioms represented_split
#print axioms split_distinct
end GIR.Complexity.PolyTSparsificationSyntax
