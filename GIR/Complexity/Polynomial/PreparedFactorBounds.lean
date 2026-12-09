import GIR.Complexity.Polynomial.PreparedClusterProduction

/-! Uniform source-charge envelope for the actual prepared literal, clause
and cluster factor receipts. Bounds are on physical keys and visits, not
net coefficients. The incidence envelope is a structural premise to be
instantiated from native preparation/certification; no cost oracle. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

def linearVisitBudget (p : Prepared) (D m t : Nat) : Nat :=
  (p.keys.length+2)*2^m+1+((D+1)^(2*p.placement.k)+2)*t

def literalVisitBudget (p : Prepared) (D m t : Nat) : Nat :=
  let K := (D+1)^(2*p.placement.k)
  linearVisitBudget p D m t + K + (K+2)*K + 1

/-- Bound each actual incidence decoder by common mask, term and key bounds. -/
theorem preparedLinearReceipt_uniform (p : Prepared) (eta : Hints) (axis : Nat)
    (remote : Bool) (i : Incidence) (x : Nat → Bool) (D m t : Nat)
    (hk : ∀ a ∈ i.terms, BoundedKey (2*p.placement.k) D a.degree)
    (hm : i.mask.length ≤ m) (ht : i.terms.length ≤ t) :
    (preparedLinearReceipt p eta axis remote i x).2 ≤ linearVisitBudget p D m t := by
  unfold linearVisitBudget
  exact (preparedLinearReceipt_cost p eta axis remote i x D hk).trans
    (Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hm)) 1)
      (Nat.mul_le_mul_left _ ht))

/-- The decoder's actual value has bounded unique physical keys. -/
theorem preparedLinearReceipt_support (p : Prepared) (eta : Hints)
    (axis : Nat) (remote : Bool) (i : Incidence) (x : Nat → Bool) (D : Nat)
    (hk : ∀ a ∈ i.terms, BoundedKey (2*p.placement.k) D a.degree) :
    KeysWithin (BoundedKey (2*p.placement.k) D)
      (preparedLinearReceipt p eta axis remote i x).1 ∧
      (keys (preparedLinearReceipt p eta axis remote i x).1).Nodup := by
  rw [preparedLinearReceipt_value]
  exact ⟨schemeLinearPart_support (preparedView p) eta axis remote i x D hk,
    schemeLinearPart_keys_nodup (preparedView p) eta axis remote i x⟩

private theorem neg_keys_eq (q : Poly) : keys (neg q) = keys q := by
  simp [keys,neg,List.map_map,Function.comp_def]

/-- Include the positive-literal negation and insertion scan; selected
literal constants need no decoder. -/
theorem literalFactorReceipt_uniform (p : Prepared) (eta : Hints) (axis : Nat)
    (x : Nat → Bool) (z : Incidence × Bool) (D m t : Nat)
    (hk : ∀ a ∈ z.1.terms, BoundedKey (2*p.placement.k) D a.degree)
    (hm : z.1.mask.length ≤ m) (ht : z.1.terms.length ≤ t) :
    KeysWithin (BoundedKey (2*p.placement.k) D)
      (literalFactorReceipt p eta axis x z).1 ∧
    (keys (literalFactorReceipt p eta axis x z).1).Nodup ∧
    (literalFactorReceipt p eta axis x z).2 ≤ literalVisitBudget p D m t := by
  rcases z with ⟨i,b⟩
  let u := 2*p.placement.k
  let K := (D+1)^u
  let l := preparedLinearReceipt p eta axis false i x
  have hl := preparedLinearReceipt_support p eta axis false i x D hk
  have hc := preparedLinearReceipt_uniform p eta axis false i x D m t hk hm ht
  have hn : (keys (neg l.1)).Nodup := by rw [neg_keys_eq]; exact hl.2
  have hs := neg_support (BoundedKey u D) l.1 hl.1
  have hlen : l.1.length ≤ K := bounded_support_length_le u D _ hl.2 hl.1
  have ha := addReceipt_bounded_cost u D (scalar u 1) (neg l.1)
    (scalar_support u D 1) (scalar_keys_nodup u 1) hs hn
  cases b with
  | false =>
    by_cases h : i.positive = true
    · simp only [literalFactorReceipt,h,if_true,if_false,Bool.false_eq_true]
      refine ⟨ha.2.1,ha.1,?_⟩
      change l.2+l.1.length+(addReceipt (scalar u 1) (neg l.1)).2+1 ≤
        linearVisitBudget p D m t+K+(K+2)*K+1
      have hb := ha.2.2
      change (addReceipt (scalar u 1) (neg l.1)).2 ≤ (K+2)*K at hb
      change l.2 ≤ linearVisitBudget p D m t at hc
      omega
    · have hf : i.positive = false := by cases hi : i.positive <;> simp_all
      simp only [literalFactorReceipt,hf,if_false,Bool.false_eq_true]
      exact ⟨hl.1,hl.2,by change l.2 ≤ linearVisitBudget p D m t + K + (K+2)*K + 1; change l.2 ≤ linearVisitBudget p D m t at hc; omega⟩
  | true =>
    simp only [literalFactorReceipt,if_true]
    exact ⟨scalar_support u D _,scalar_keys_nodup u _,by
      change 1 ≤ linearVisitBudget p D m t + K + (K+2)*K + 1
      exact Nat.succ_le_succ (Nat.zero_le _)⟩

private theorem sum_visits_le (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ B*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hb := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

/-- A common support universe includes all intermediate clause products. -/
def clauseVisitBudget (p : Prepared) (D m t E : Nat) : Nat :=
  let K := (E*D+1)^(2*p.placement.k)
  E + literalVisitBudget p D m t*E +
    (((K+2)*K+1)*K+1)*E + K + E + (K+2)*K + 1

theorem preparedClauseReceipt_uniform (p : Prepared) (eta : Hints) (axis row : Nat)
    (selected : List (Incidence × Bool)) (x : Nat → Bool) (D m t : Nat)
    (hk : ∀ z ∈ selected, ∀ a ∈ z.1.terms, BoundedKey (2*p.placement.k) D a.degree)
    (hm : ∀ z ∈ selected, z.1.mask.length ≤ m)
    (ht : ∀ z ∈ selected, z.1.terms.length ≤ t) :
    (preparedClauseReceipt p eta axis row selected x).2 ≤
      clauseVisitBudget p D m t selected.length := by
  let u := 2*p.placement.k
  let E := selected.length
  let K := (E*D+1)^u
  let ins := selected.filter (fun z => z.1.edge.1 == row)
  let lf := literalFactorReceipt p eta axis x
  let fs := ins.map (fun z => (lf z).1)
  let prod := physicalProductReceipt u fs
  have hi : ins.length ≤ E := List.length_filter_le _ _
  have hl : fs.length = ins.length := by simp [fs]
  have hF : ∀ z ∈ ins, KeysWithin (BoundedKey u D) (lf z).1 ∧
      (keys (lf z).1).Nodup ∧ (lf z).2 ≤ literalVisitBudget p D m t := by
    intro z hz
    have hsel : z ∈ selected := (List.mem_filter.mp hz).1
    exact literalFactorReceipt_uniform p eta axis x z D m t
      (hk z hsel) (hm z hsel) (ht z hsel)
  have hfs : ∀ q ∈ fs, KeysWithin (BoundedKey u D) q ∧ (keys q).Nodup := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact ⟨(hF z hz).1,(hF z hz).2.1⟩
  have hsum := (sum_visits_le ins (fun z => (lf z).2)
    (literalVisitBudget p D m t) (fun z hz => (hF z hz).2.2)).trans
    (Nat.mul_le_mul_left _ hi)
  have hflen : fs.length ≤ E := by rw [hl]; exact hi
  have hdeg : fs.length*D ≤ E*D := Nat.mul_le_mul_right D hflen
  have hpc : prod.2 ≤ (((K+2)*K+1)*K+1)*E := by
    have h := physicalProductFold_cost u D 0 (E*D) fs (scalar u 1)
      (scalar_support u 0 1) (scalar_keys_nodup u 1) hfs (by simpa using hdeg)
    exact h.trans (Nat.mul_le_mul_left _ hflen)
  have hps : KeysWithin (BoundedKey u (E*D)) prod.1 := by
    rw [show prod.1 = product u fs from physicalProductReceipt_value u fs]
    intro e he
    have hh := product_support u D fs (fun q hq => (hfs q hq).1) e he
    exact ⟨hh.1,fun a ha => (hh.2 a ha).trans hdeg⟩
  have hpn : (keys prod.1).Nodup := by
    rw [show prod.1 = product u fs from physicalProductReceipt_value u fs]
    exact product_keys_nodup u fs
  have hlen : prod.1.length ≤ K := bounded_support_length_le u (E*D) _ hpn hps
  have ha := addReceipt_bounded_cost u (E*D) (scalar u 1) (neg prod.1)
    (scalar_support u (E*D) 1) (scalar_keys_nodup u 1)
    (neg_support _ _ hps) (by rwa [neg_keys_eq])
  have hac : (addReceipt (scalar u 1) (neg prod.1)).2 ≤ (K+2)*K := ha.2.2
  unfold preparedClauseReceipt
  rw [filterReceipt_exact]
  simp only [List.map_map,Function.comp_def]
  change (if ins.any Prod.snd then
      (neg prod.1,E+(ins.map fun z => (lf z).2).sum+prod.2+prod.1.length+ins.length)
    else ( (addReceipt (scalar u 1) (neg prod.1)).1,
      E+(ins.map fun z => (lf z).2).sum+prod.2+prod.1.length+ins.length+
        (addReceipt (scalar u 1) (neg prod.1)).2+1)).2 ≤
    E+literalVisitBudget p D m t*E+(((K+2)*K+1)*K+1)*E+K+E+(K+2)*K+1
  split <;> omega

/-- Uniform factor construction bound across the real ordered row and
remote lists. Uses the full selected-list length, including rejected slots. -/
def clusterFactorVisitBudget (p : Prepared) (D m t E : Nat) : Nat :=
  p.placement.predicates.length * clauseVisitBudget p D m t E +
    E * linearVisitBudget p D m t

theorem preparedFactorReceipts_uniform (p : Prepared) (eta : Hints)
    (axis color : Nat) (selected : List (Incidence × Bool)) (x : Nat → Bool)
    (D m t : Nat)
    (hk : ∀ z ∈ selected, ∀ a ∈ z.1.terms, BoundedKey (2*p.placement.k) D a.degree)
    (hm : ∀ z ∈ selected, z.1.mask.length ≤ m)
    (ht : ∀ z ∈ selected, z.1.terms.length ≤ t) :
    ((preparedFactorReceipts p eta axis color selected x).map Prod.snd).sum ≤
      clusterFactorVisitBudget p D m t selected.length := by
  let s := preparedView p
  let rows := (List.range s.predicates.length).filter fun i =>
    (s.predicates[i]!)[axis]! == color
  let remotes := selected.filter fun (i,b) => b &&
    (s.variables[(s.edge i).2]!)[axis]! == color
  let C := clauseVisitBudget p D m t selected.length
  let L := linearVisitBudget p D m t
  have hr : rows.length ≤ p.placement.predicates.length := by
    have h := List.length_filter_le
      (fun i => (s.predicates[i]!)[axis]! == color) (List.range s.predicates.length)
    rw [List.length_range] at h
    exact h
  have hrem : remotes.length ≤ selected.length := List.length_filter_le _ _
  have hc := (sum_visits_le rows (fun i =>
    (preparedClauseReceipt p eta axis i selected x).2) C
    (fun i _ => preparedClauseReceipt_uniform p eta axis i selected x D m t hk hm ht)).trans
    (Nat.mul_le_mul_left C hr)
  have hd := (sum_visits_le remotes (fun z =>
    (preparedLinearReceipt p eta axis true z.1 x).2) L
    (fun z hz => by
      have hz' : z ∈ selected := (List.mem_filter.mp hz).1
      exact preparedLinearReceipt_uniform p eta axis true z.1 x D m t
        (hk z hz') (hm z hz') (ht z hz'))).trans
    (Nat.mul_le_mul_left L hrem)
  unfold preparedFactorReceipts
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def]
  change (rows.map fun i => (preparedClauseReceipt p eta axis i selected x).2).sum +
    (remotes.map fun z => (preparedLinearReceipt p eta axis true z.1 x).2).sum ≤
    p.placement.predicates.length*C + selected.length*L
  rw [Nat.mul_comm p.placement.predicates.length C, Nat.mul_comm selected.length L]
  exact Nat.add_le_add hc hd

/-- Uniform structural charge supplement, now with no premise on factor
receipt costs themselves. Only native incidence data bounds remain. -/
theorem preparedClusterPolynomialReceipt_uniform (p : Prepared) (eta gamma : Hints)
    (axis color : Nat) (selected : List (Incidence × Bool)) (D m t : Nat)
    (hk : ∀ z ∈ selected, ∀ a ∈ z.1.terms, BoundedKey (2*p.placement.k) D a.degree)
    (hm : ∀ z ∈ selected, z.1.mask.length ≤ m)
    (ht : ∀ z ∈ selected, z.1.terms.length ≤ t) :
    (preparedClusterPolynomialReceipt p eta gamma axis color selected).2 ≤
      (clusterPolynomialReceipt (preparedView p) eta gamma axis color selected).2 +
      (2*p.keys.length*(p.blocks.map List.length).sum+p.blocks.length+
        clusterFactorVisitBudget p D m t selected.length) *
        2^(clusterVariableCount (preparedView p) axis color) := by
  apply preparedClusterPolynomialReceipt_cost_additive
  intro bits _
  exact preparedClusterExtra_le p eta gamma axis color selected bits _
    (preparedFactorReceipts_uniform p eta axis color selected
      (clusterAssignment (preparedView p) axis color bits) D m t hk hm ht)

#print axioms preparedFactorReceipts_uniform
#print axioms preparedClusterPolynomialReceipt_uniform

#print axioms preparedLinearReceipt_uniform
#print axioms preparedLinearReceipt_support
#print axioms literalFactorReceipt_uniform
#print axioms preparedClauseReceipt_uniform
end GIR.Complexity
