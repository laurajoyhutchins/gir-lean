import GIR.Complexity.ClusterMass
import GIR.Complexity.EnumerationAccounting
import Mathlib.Tactic

/-! A deliberately conservative global magnitude envelope. It bounds actual
signed values rather than their signed sum at one, and remains polynomial
in its input dimensions after taking a binary logarithm. No tight global
incidence partition is needed for this first magnitude envelope. The
abstract decoder bound must later be instantiated by concrete preparation. -/
namespace GIR.Complexity
open GIR.Counting GIR.RobustRetrieval

def contractionMassBudget (s : Scheme I H) (L : Nat) : Nat :=
  (2^s.variables.length *
    (1+(1+L)^s.incidences.length)^(s.predicates.length+s.incidences.length))^s.colors

/-- Bound the entire stored contraction polynomial before any ownership
filter or cancellation. This is the envelope needed by two-bucket
accumulation, which cannot use just the magnitude of the signed readout. -/
theorem schemeContract_polynomial_mass_on_incidence (s : Scheme I H) (eta gamma : H)
    (axis : Nat) (selection : Mask) (L : Nat)
    (hL : ∀ (x : Nat → Bool) (i : I), i ∈ s.incidences → ∀ (remote : Bool),
      coefficientMass (schemeLinearPart s eta axis remote i x) ≤ L) :
    coefficientMass (product s.width ((List.range s.colors).map fun color =>
      schemeClusterSum s eta gamma axis color (s.incidences.zip selection))) ≤
      contractionMassBudget s L := by
  let selected := s.incidences.zip selection
  let Q := 1+(1+L)^s.incidences.length
  let P := Q^(s.predicates.length+s.incidences.length)
  have hs : selected.length ≤ s.incidences.length := by
    simp [selected,List.length_zip]
  have hQ : 0 < Q := by simp [Q]
  have hslot (t : I × Bool) (ht : t ∈ selected) : t.1 ∈ s.incidences := by
    change t ∈ s.incidences.zip selection at ht
    have aux (xs : List I) (ys : List Bool) (z : I × Bool)
        (hz : z ∈ xs.zip ys) : z.1 ∈ xs := by
      induction xs generalizing ys with
      | nil => simp at hz
      | cons x xs ih =>
        cases ys with
        | nil => simp at hz
        | cons y ys =>
          simp only [List.zip_cons_cons,List.mem_cons] at hz
          rcases hz with he | he
          · subst z; simp
          · exact List.mem_cons_of_mem _ (ih ys he)
    exact aux _ _ t ht
  -- The remote comparison is needed only when there is a selected slot.
  have hremote (i : I) (b : Bool) (hi : (i,b) ∈ selected) : L ≤ Q := by
    have hpos : 0 < s.incidences.length := by
      have hn : selected ≠ [] := by
        intro hz
        simp [hz] at hi
      have hp : 0 < selected.length := by
        by_contra hzero
        have hz : selected.length = 0 := by omega
        exact hn (List.length_eq_zero_iff.mp hz)
      omega
    have hp : (1+L)^1 ≤ (1+L)^s.incidences.length :=
      Nat.pow_le_pow_right (by omega) hpos
    simp only [pow_one] at hp
    dsimp [Q]
    omega
  have hc (color : Nat) : coefficientMass (schemeClusterSum s eta gamma axis color selected) ≤
      2^s.variables.length*P := by
    let rows := (List.range s.predicates.length).filter
      (fun i => ((s.predicates[i]! : List Nat)[axis]!) == color)
    let remotes := selected.filter (fun (i,b) => b &&
      ((s.variables[(s.edge i).2]! : List Nat)[axis]!) == color)
    have hB (x : Nat → Bool) :
        coefficientMass (product s.width
          (rows.map (fun i => schemeClausePart s eta axis i selected x) ++
            remotes.map (fun (i,_) => schemeLinearPart s eta axis true i x))) ≤ P := by
      let fs := rows.map (fun i => schemeClausePart s eta axis i selected x) ++
        remotes.map (fun (i,_) => schemeLinearPart s eta axis true i x)
      have hf : ∀ p ∈ fs, coefficientMass p ≤ Q := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨row,_,rfl⟩ := List.mem_map.mp hp
          have hb := schemeClausePart_mass_selected s eta axis row selected x L (fun t ht => hL x t.1 (hslot t ht) false)
          have hn := (List.length_filter_le (fun e => (s.edge e.1).1 == row) selected).trans hs
          exact hb.trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega : 0 < 1+L) hn) 1)
        · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
          rcases t with ⟨i,b⟩
          exact (hL x i (hslot (i,b) (List.mem_filter.mp ht).1) true).trans (hremote i b (List.mem_filter.mp ht).1)
      have hrows : rows.length ≤ s.predicates.length := by
        dsimp [rows]
        simpa using List.length_filter_le _ (List.range s.predicates.length)
      have hrem : remotes.length ≤ s.incidences.length :=
        (List.length_filter_le _ selected).trans hs
      have hlen : fs.length ≤ s.predicates.length+s.incidences.length := by
        simp only [fs,List.length_append,List.length_map]
        omega
      calc
        _ ≤ (fs.map coefficientMass).prod := coefficientMass_product _ _
        _ ≤ Q^fs.length := prod_le_pow fs coefficientMass Q hf
        _ ≤ P := Nat.pow_le_pow_right hQ hlen
    have hh := schemeClusterSum_mass s eta gamma axis color selected P hB
    have hv : ((List.range s.variables.length).filter
        (fun j => ((s.variables[j]! : List Nat)[axis]!) == color)).length ≤ s.variables.length := by
      simpa using List.length_filter_le _ (List.range s.variables.length)
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hv))
  have hb := coefficientMass_product s.width ((List.range s.colors).map fun color =>
    schemeClusterSum s eta gamma axis color (s.incidences.zip selection))
  rw [List.map_map] at hb
  have hp := prod_le_pow (List.range s.colors)
    (fun color => coefficientMass (schemeClusterSum s eta gamma axis color selected))
    (2^s.variables.length*P) (fun color _ => hc color)
  exact hb.trans (by simpa [contractionMassBudget,P,Q,selected,Function.comp_def] using hp)

/-- The historical signed-readout bound is retained as a consequence of
the stronger physical mass bound. -/
theorem schemeContract_mass_on_incidence (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (selection : Mask) (L : Nat)
    (hL : ∀ (x : Nat → Bool) (i : I), i ∈ s.incidences → ∀ (remote : Bool),
      coefficientMass (schemeLinearPart s eta axis remote i x) ≤ L) :
    (schemeContract s eta gamma axis cap selection).natAbs ≤
      contractionMassBudget s L := by
  change (ownedSum cap axis (product s.width ((List.range s.colors).map fun color =>
    schemeClusterSum s eta gamma axis color (s.incidences.zip selection)))).natAbs ≤ _
  exact (ownedSum_natAbs_le_mass _ _ _).trans
    (schemeContract_polynomial_mass_on_incidence s eta gamma axis selection L hL)

/-- Compatibility wrapper for unrestricted decoder hypotheses. -/
theorem schemeContract_mass_uniform (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (selection : Mask) (L : Nat)
    (hL : ∀ (x : Nat → Bool) (i : I) (remote : Bool),
      coefficientMass (schemeLinearPart s eta axis remote i x) ≤ L) :
    (schemeContract s eta gamma axis cap selection).natAbs ≤
      contractionMassBudget s L :=
  schemeContract_mass_on_incidence s eta gamma axis cap selection L
    (fun x i _ remote => hL x i remote)

/-- A prefix of the actual addition fold cannot exceed the sum of the
absolute values of the entries already visited. The initial accumulator
is arbitrary, so this applies to intermediate as well as final states. -/
theorem signedFoldl_mass (xs : List α) (f : α → Int) (z : Int) (B : Nat)
    (h : ∀ x ∈ xs, (f x).natAbs ≤ B) :
    (xs.foldl (fun a x => a+f x) z).natAbs ≤ z.natAbs + xs.length*B := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    have hh := ih (z+f x) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hz := Int.natAbs_add_le z (f x)
    have hx := h x (by simp)
    simp only [List.foldl_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Prefix of an inner physical product row, using the native mass lemma
on the actual truncated list rather than a new multiplication routine. -/
theorem coefficientMass_take_le (p : Poly) (j : Nat) :
    coefficientMass (p.take j) ≤ coefficientMass p := by
  induction p generalizing j with
  | nil => simp [coefficientMass]
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    cases j with
    | zero => simp [coefficientMass]
    | succ j =>
      simp only [List.take_succ_cons,coefficientMass]
      exact Nat.add_le_add_left (ih j) _

theorem multiplication_row_prefix_mass (e : Exponent) (c : Int)
    (q acc : Poly) (j : Nat) :
    coefficientMass ((q.take j).foldl (fun a (f,v) =>
      insertTerm (List.zipWith (·+·) e f) (c*v) a) acc) ≤
      coefficientMass acc + c.natAbs*coefficientMass q :=
  (coefficientMass_mulRow e c (q.take j) acc).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (coefficientMass_take_le q j)) _)

theorem multiplication_prefix_mass (p q : Poly) (j : Nat) :
    coefficientMass ((p.take j).foldl (fun a (e,c) =>
      q.foldl (fun b (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) b) a) []) ≤
      coefficientMass p*coefficientMass q := by
  have h := coefficientMass_mulFold (p.take j) q []
  simp only [coefficientMass,Nat.zero_add] at h
  exact h.trans (Nat.mul_le_mul_right _ (coefficientMass_take_le p j))

#print axioms schemeContract_polynomial_mass_on_incidence
#print axioms schemeContract_mass_on_incidence
#print axioms schemeContract_mass_uniform
#print axioms signedFoldl_mass
#print axioms coefficientMass_take_le
#print axioms multiplication_row_prefix_mass
#print axioms multiplication_prefix_mass
end GIR.Complexity
