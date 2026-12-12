import GIR.Complexity.Composition.PolyTTypedPriority

/-! The concrete fixed-width scan satisfies the source's tie-independent
priority relation and detects exactly the terminal finite-set formulas. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.CNF (Formula)
set_option maxHeartbeats 1000000

private theorem typed_candidate {n : Nat} {f : Formula} {F : TFormula n}
    (hr : represented f F) (hw : ∀ C ∈ F, C.card ≤ 3)
    {w : Nat} {H : TClause n} (hp : 0 < H.card) (hq : H.card < w)
    (hd : 0 < SparsePriority.degree F w H) :
    ∃ h : Clause, (w,h) ∈ candidates f ∧ h.Nodup ∧
      ExecCNF.clauseSet h = clauseEmbedding n H ∧ h.length = H.card ∧
      ∀ m : Nat, threshold m (w,h) = m^(w-H.card) := by
  obtain ⟨C,hC⟩ := Finset.card_pos.mp hd
  obtain ⟨hCF,hCw,hHC⟩ := DisjointBranch.mem_selected.mp hC
  have hw' := hw C hCF
  have hw3 : w ≤ 3 := hCw ▸ hw'
  clear hCw
  have hm (a : TLit n) (ha : a ∈ H) : literalEmbedding n a ∈ f.flatten :=
    typed_member_flatten hr hCF (hHC ha)
  have casesCard : H.card = 1 ∨ H.card = 2 := by omega
  rcases casesCard with h1 | h2
  · obtain ⟨a,he⟩ := Finset.card_eq_one.mp h1
    have ha := hm a (by simp [he])
    have hh : ExecCNF.clauseSet [literalEmbedding n a] = clauseEmbedding n H := by
      rw [he]; simp [clauseEmbedding,Finset.map_insert]
    have hs := mem_candidates_single f _ ha
    have hcases : w = 2 ∨ w = 3 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨_,hs.1,by simp,hh,by simp [h1],by intro m; simp [threshold,h1]⟩
    · exact ⟨_,hs.2,by simp,hh,by simp [h1],by intro m; simp [threshold,h1,pow_two]⟩
  · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp h2
    have ha := hm a (by simp [he])
    have hb := hm b (by simp [he])
    have hn : literalEmbedding n a ≠ literalEmbedding n b := fun h => hab ((literalEmbedding n).injective h)
    have hh : ExecCNF.clauseSet [literalEmbedding n a,literalEmbedding n b] = clauseEmbedding n H := by
      rw [he]; simp [clauseEmbedding,Finset.map_insert]
    have h3 : w = 3 := by omega
    subst w
    exact ⟨_,mem_candidates_pair f _ _ ha hb hn,by simp [hn],hh,by simp [h2],by intro m; simp [threshold,h2]⟩

/-- A concrete terminal result is terminal in the source semantics. -/
theorem typed_priority_none {n : Nat} {f : Formula} {F : TFormula n} {m : Nat}
    (hr : represented f F) (hw : ∀ C ∈ F, C.card ≤ 3)
    (hn : ∀ c ∈ f, c.Nodup) (hd : (f.map ExecCNF.clauseSet).Nodup)
    (hm : 0 < m) (ht : priority (f,m) = none) : SparsePriority.select F m = none := by
  apply SparsePriority.select_eq_none_of_degrees
  intro w H hp hq
  by_contra! hv
  have hpos : 0 < SparsePriority.degree F w H := (pow_pos hm _).trans_le hv
  obtain ⟨h,hmem,_,he,_,hthreshold⟩ := typed_candidate hr hw hp hq hpos
  have hl := priority_none (f,m) ht (w,h) hmem
  change (selected f w h).length < threshold m (w,h) at hl
  rw [selected_degree hr he hn hd, hthreshold] at hl
  exact (Nat.not_lt_of_ge hv) hl

private theorem raw_candidate_typed {n : Nat} {f : Formula} {F : TFormula n}
    (hr : represented f F) {p : Candidate} (hp : p ∈ candidates f) :
    ∃ H : TClause n, ExecCNF.clauseSet p.2 = clauseEmbedding n H ∧
      0 < H.card ∧ H.card < p.1 ∧ p.1 ≤ 3 ∧ H.card = p.2.length ∧
      ∀ m : Nat, threshold m p = m^(p.1-H.card) := by
  rcases candidate_shape hp with ⟨l,hl,rfl⟩ | ⟨l,hl,r,hr',hne,rfl⟩ | ⟨l,hl,rfl⟩
  · obtain ⟨a,rfl⟩ := flatten_preimage hr hl
    exact ⟨{a},by simp [clauseEmbedding,Finset.map_insert],by simp,by simp,by simp,by simp,by intro m; simp [threshold]⟩
  · obtain ⟨a,rfl⟩ := flatten_preimage hr hl
    obtain ⟨b,rfl⟩ := flatten_preimage hr hr'
    have hab : a ≠ b := fun h => hne (congrArg (literalEmbedding n) h)
    have hcard : ({a,b} : TClause n).card = 2 := by simp [hab]
    exact ⟨{a,b},by simp [clauseEmbedding,Finset.map_insert],by omega,by omega,by simp,by simpa using hcard,by intro m; simp [threshold,hcard]⟩
  · obtain ⟨a,rfl⟩ := flatten_preimage hr hl
    exact ⟨{a},by simp [clauseEmbedding,Finset.map_insert],by simp,by simp,by simp,by simp,by intro m; simp [threshold,pow_two]⟩

/-- The actual scan chooses a core satisfying every premise of the
charging theorem, with no constraint on tie-breaking. -/
theorem typed_priority_some {n : Nat} {f : Formula} {F : TFormula n} {m : Nat}
    (hr : represented f F) (hw : ∀ C ∈ F, C.card ≤ 3)
    (hn : ∀ c ∈ f, c.Nodup) (hd : (f.map ExecCNF.clauseSet).Nodup)
    (hm : 0 < m) {p : Candidate} (ht : priority (f,m) = some p) :
    ∃ H : TClause n, ExecCNF.clauseSet p.2 = clauseEmbedding n H ∧
      SparsePriority.Priority F m p.1 H := by
  obtain ⟨hmem,hthreshold⟩ := priority_sound (f,m) p ht
  obtain ⟨H,he,hpos,hproper,hw3,hlen,hth⟩ := raw_candidate_typed hr hmem
  change threshold m p ≤ (selected f p.1 p.2).length at hthreshold
  rw [hth, selected_degree hr he hn hd] at hthreshold
  have hp : 0 < SparsePriority.degree F p.1 H := (pow_pos hm _).trans_le hthreshold
  obtain ⟨C,hC⟩ := Finset.card_pos.mp hp
  refine ⟨H,he,⟨⟨C,DisjointBranch.mem_selected.mp hC⟩,hpos,hproper,hthreshold,?_,?_⟩⟩
  · intro j S hs hsj hj
    by_contra! hbad
    have hdeg : 0 < SparsePriority.degree F j S := (pow_pos hm _).trans_le hbad
    obtain ⟨h,hmem',_,he',hlen',hth'⟩ := typed_candidate hr hw hs hsj hdeg
    have hj2 : j = 2 := by omega
    have hp3 : p.1 = 3 := by omega
    have hs1 : S.card = 1 := by omega
    have hl1 : h.length = 1 := hlen'.trans hs1
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp hl1
    have hl : l ∈ f.flatten := by
      rcases candidate_shape hmem' with ⟨a,ha,hh⟩ | ⟨a,ha,b,hb,hab,hh⟩ | ⟨a,ha,hh⟩ <;> simp_all
    have hb := priority_width_two_first (f,m) p ht hp3 l hl
    change (selected f 2 [l]).length < m at hb
    rw [← hj2, selected_degree hr he' hn hd] at hb
    have heq : j - S.card = 1 := by omega
    simpa [heq] using (Nat.not_lt_of_ge hbad : ¬ SparsePriority.degree F j S < m^(j-S.card)) (by simpa [heq] using hb)
  · intro S hs hsp
    by_contra! hbad
    have hdeg : 0 < SparsePriority.degree F p.1 S := (pow_pos hm _).trans_le hbad
    obtain ⟨h,hmem',_,he',hlen',hth'⟩ := typed_candidate hr hw (by omega) hsp hdeg
    have hp3 : p.1 = 3 := by omega
    have hs2 : S.card = 2 := by omega
    have hh1 : p.2.length = 1 := by omega
    have hl2 : h.length = 2 := hlen'.trans hs2
    have hshape : ∃ l r, h = [l,r] := by
      cases h with
      | nil => simp at hl2
      | cons a t =>
        cases t with
        | nil => simp at hl2
        | cons b u =>
          cases u with
          | nil => exact ⟨a,b,rfl⟩
          | cons c v => simp at hl2
    obtain ⟨l,r,rfl⟩ := hshape
    have hm' : l ∈ f.flatten ∧ r ∈ f.flatten ∧ l ≠ r := by
      rcases candidate_shape hmem' with ⟨a,ha,hh⟩ | ⟨a,ha,b,hb,hab,hh⟩ | ⟨a,ha,hh⟩ <;> simp_all
    have hb := priority_pair_first (f,m) p ht hp3 hh1 l r hm'.1 hm'.2.1 hm'.2.2
    change (selected f 3 [l,r]).length < m at hb
    rw [← hp3, selected_degree hr he' hn hd] at hb
    have heq : p.1 - S.card = 1 := by omega
    exact (Nat.not_lt_of_ge hbad) (by simpa [heq] using hb)

#print axioms typed_priority_none
#print axioms typed_priority_some
end GIR.Complexity.PolyTSparsificationSyntax
