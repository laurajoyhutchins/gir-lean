import GIR.Complexity.Polynomial.ContractionBounds

/-! Parameter-explicit bounds for the actual linear decoder, clause factor
and cluster sum. Bounds on the concrete advice and term lists are supplied
by the preparation layer, not a hypothetical arithmetic-cost oracle. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval

private theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

private theorem sum_le_length_mul (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ a ∈ xs, f a ≤ B) :
    (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
    omega

theorem prod_le_pow (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ a ∈ xs, f a ≤ B) :
    (xs.map f).prod ≤ B ^ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (B ^ xs.length) B]
    exact Nat.mul_le_mul ha ht

private theorem linearFold_mass (ts : List LinearTerm) (axis : Nat)
    (remote : Bool) (x : Nat → Bool) (acc : Poly) :
    coefficientMass (ts.foldl (fun a t =>
      if (t.degree[axis]! != 0) == remote && x t.varId then
        insertTerm t.degree t.coefficient a else a) acc) ≤
      coefficientMass acc + (ts.map fun t => t.coefficient.natAbs).sum := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    split
    · have h₁ := ih (insertTerm t.degree t.coefficient acc)
      have h₂ := coefficientMass_insert t.degree t.coefficient acc
      omega
    · have h₁ := ih acc
      omega

/-- The actual decoder's constant and every emitted coefficient are charged,
even if assignment tests or cancellation subsequently eliminate them. -/
theorem schemeLinearPart_mass (s : Scheme I H) (eta : H) (axis : Nat)
    (remote : Bool) (i : I) (x : Nat → Bool) :
    coefficientMass (schemeLinearPart s eta axis remote i x) ≤
      (if remote then 0 else (s.adviceConstant eta i).natAbs) +
        ((s.terms i).map fun t => t.coefficient.natAbs).sum := by
  simp only [schemeLinearPart_unfold]
  have h := linearFold_mass (s.terms i) axis remote x
    (scalar s.width (if remote then 0 else s.adviceConstant eta i))
  cases remote <;> simpa [coefficientMass_scalar] using h

theorem schemeLinearPart_mass_uniform (s : Scheme I H) (eta : H)
    (axis : Nat) (remote : Bool) (i : I) (x : Nat → Bool) (A T B : Nat)
    (ha : (s.adviceConstant eta i).natAbs ≤ A)
    (ht : (s.terms i).length ≤ T)
    (hb : ∀ t ∈ s.terms i, t.coefficient.natAbs ≤ B) :
    coefficientMass (schemeLinearPart s eta axis remote i x) ≤ A + T*B := by
  have h := schemeLinearPart_mass s eta axis remote i x
  have hs := sum_le_length_mul (s.terms i) (fun t => t.coefficient.natAbs) B hb
  have hm := Nat.mul_le_mul_right B ht
  cases remote <;> simp at h <;> omega

/-- A clause with r actual incident slots has mass at most 1+(1+L)^r,
including every polarity and both remote-selection cases. -/
theorem schemeClausePart_mass_selected (s : Scheme I H) (eta : H) (axis row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) (L : Nat)
    (hL : ∀ t ∈ selected, coefficientMass (schemeLinearPart s eta axis false t.1 x) ≤ L) :
    coefficientMass (schemeClausePart s eta axis row selected x) ≤
      1+(1+L)^((selected.filter fun e => (s.edge e.1).1 == row).length) := by
  let ins := selected.filter (fun e => (s.edge e.1).1 == row)
  let factor : I × Bool → Poly := fun (i,b) =>
    if b then scalar s.width (if s.positive i then -1 else 1) else
      let l := schemeLinearPart s eta axis false i x
      if s.positive i then add (scalar s.width 1) (neg l) else l
  have hf : ∀ t ∈ ins, coefficientMass (factor t) ≤ 1+L := by
    intro t ht
    have hsel := List.mem_filter.mp ht |>.1
    rcases t with ⟨i,b⟩
    cases b <;> cases hp : s.positive i
    · simpa [factor,hp] using (Nat.le_trans (hL (i,false) hsel) (Nat.le_add_left L 1))
    · have h := coefficientMass_add (scalar s.width 1)
          (neg (schemeLinearPart s eta axis false i x))
      simp only [coefficientMass_scalar, coefficientMass_neg] at h
      have hl : coefficientMass (schemeLinearPart s eta axis false i x) ≤ L := hL (i,false) hsel
      simp [factor,hp]
      omega
    · simp [factor,hp,coefficientMass_scalar]
    · simp [factor,hp,coefficientMass_scalar]
  have hp := coefficientMass_product s.width (ins.map factor)
  rw [List.map_map] at hp
  have hb := prod_le_pow ins (fun t => coefficientMass (factor t)) (1+L) hf
  have hv : coefficientMass (neg (product s.width (ins.map factor))) ≤ (1+L)^ins.length := by
    rw [coefficientMass_neg]
    exact Nat.le_trans hp hb
  change coefficientMass (if ins.any Prod.snd then neg (product s.width (ins.map factor))
    else add (scalar s.width 1) (neg (product s.width (ins.map factor)))) ≤
      1+(1+L)^ins.length
  split
  · omega
  · have hh := coefficientMass_add (scalar s.width 1) (neg (product s.width (ins.map factor)))
    simp only [coefficientMass_scalar] at hh
    omega

/-- Compatibility wrapper for the stronger global hypothesis. -/
theorem schemeClausePart_mass (s : Scheme I H) (eta : H) (axis row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) (L : Nat)
    (hL : ∀ i, coefficientMass (schemeLinearPart s eta axis false i x) ≤ L) :
    coefficientMass (schemeClausePart s eta axis row selected x) ≤
      1+(1+L)^((selected.filter fun e => (s.edge e.1).1 == row).length) :=
  schemeClausePart_mass_selected s eta axis row selected x L (fun t _ => hL t.1)

private theorem clusterFold_mass (xs : List α) (emit : α → Option Poly)
    (acc : Poly) (B : Nat)
    (h : ∀ a ∈ xs, ∀ p, emit a = some p → coefficientMass p ≤ B) :
    coefficientMass (xs.foldl (fun a v => match emit v with
      | none => a
      | some p => add a p) acc) ≤ coefficientMass acc + xs.length*B := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    have ht := fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.foldl_cons,List.length_cons,Nat.add_mul]
    cases he : emit a with
    | none =>
      have hr := ih acc ht
      calc
        _ ≤ coefficientMass acc + xs.length*B := hr
        _ ≤ _ := by omega
    | some p =>
      have hr := ih (add acc p) ht
      have hm := coefficientMass_add acc p
      have hp := h a (by simp) p he
      calc
        _ ≤ coefficientMass (add acc p) + xs.length*B := hr
        _ ≤ _ := by omega

/-- Count precisely the local assignment list used by schemeClusterSum.
The uniform B here bounds the actual per-assignment product, not the
cost of computing it. The result is valid even when no assignment passes. -/
theorem schemeClusterSum_mass (s : Scheme I H) (eta gamma : H)
    (axis color : Nat) (selected : List (I × Bool)) (B : Nat)
    (hB : ∀ x : Nat → Bool,
      coefficientMass (product s.width
        (((List.range s.predicates.length).filter
          (fun i => ((s.predicates[i]! : List Nat)[axis]!) == color)).map
            (fun i => schemeClausePart s eta axis i selected x) ++
          (selected.filter (fun (i,b) => b &&
            ((s.variables[(s.edge i).2]! : List Nat)[axis]!) == color)).map
            (fun (i,_) => schemeLinearPart s eta axis true i x))) ≤ B) :
    coefficientMass (schemeClusterSum s eta gamma axis color selected) ≤
      2^((List.range s.variables.length).filter
        (fun j => ((s.variables[j]! : List Nat)[axis]!) == color)).length * B := by
  let vars := (List.range s.variables.length).filter fun j =>
    ((s.variables[j]! : List Nat)[axis]!) == color
  let rows := (List.range s.predicates.length).filter fun i =>
    ((s.predicates[i]! : List Nat)[axis]!) == color
  let remotes := selected.filter fun (i,b) => b &&
    ((s.variables[(s.edge i).2]! : List Nat)[axis]!) == color
  let emit : Mask → Option Poly := fun bits =>
    let x := fun j => (vars.zip bits).any (fun (v,b) => v == j && b)
    if s.localChecks eta gamma axis color x then
      some (product s.width
        (rows.map (fun i => schemeClausePart s eta axis i selected x) ++
          remotes.map (fun (i,_) => schemeLinearPart s eta axis true i x)))
    else none
  have he : ∀ bits ∈ words vars.length, ∀ p, emit bits = some p → coefficientMass p ≤ B := by
    intro bits _ p hp
    dsimp [emit] at hp
    split at hp
    · cases hp
      exact hB _
    · contradiction
  have hh := clusterFold_mass (words vars.length) emit [] B he
  rw [words_length] at hh
  simp only [coefficientMass, Nat.zero_add] at hh
  unfold schemeClusterSum
  -- Pointwise equality of the two accumulator steps on the same word list.
  have eqStep (a : Poly) (bits : Mask) :
      (match emit bits with | none => a | some p => add a p) =
      (let x := fun j => (vars.zip bits).any (fun (v,b) => v == j && b)
       if s.localChecks eta gamma axis color x then
         add a (product s.width
           (rows.map (fun i => schemeClausePart s eta axis i selected x) ++
            remotes.map (fun (i,_) => schemeLinearPart s eta axis true i x)))
       else a) := by
    dsimp [emit]
    cases s.localChecks eta gamma axis color (fun j => (vars.zip bits).any (fun (v,b) => v == j && b)) <;> simp
  simp only [eqStep] at hh
  exact hh

#print axioms schemeLinearPart_mass
#print axioms schemeLinearPart_mass_uniform
#print axioms schemeClausePart_mass_selected
#print axioms schemeClausePart_mass
#print axioms schemeClusterSum_mass
end GIR.Complexity
