import GIR.Counting.MassBitWidth

namespace GIR.Counting
open GIR.Algebra GIR.Scheme GIR.RobustRetrieval

/-- Independent of assignment bits and of local-check outcomes. -/
def staticLinearMass (s : Scheme I H) (eta : H) (i : I) : Nat :=
  max 1 (s.adviceConstant eta i).natAbs + ((s.terms i).map fun t => t.coefficient.natAbs).sum

def staticLinearWidth (s : Scheme I H) (eta : H) (i : I) : Nat :=
  strictWidth (staticLinearMass s eta i)

private theorem linearFold_le (axis : Nat) (remote : Bool)
    (x : Nat → Bool) (ts : List LinearTerm) (n : Nat) :
    ts.foldl (fun acc t => if (t.degree[axis]! != 0) == remote && x t.varId then
      positiveMassAlgebra.insert t.degree t.coefficient acc else acc) n ≤
      n + (ts.map fun t => t.coefficient.natAbs).sum := by
  induction ts generalizing n with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    split
    · have h := ih (positiveMassAlgebra.insert t.degree t.coefficient n)
      change _ ≤ t.coefficient.natAbs+n+_ at h
      omega
    · have h := ih n
      omega

theorem linearMass_static (s : Scheme I H) (eta : H) (axis : Nat) (remote : Bool)
    (i : I) (x : Nat → Bool) : linearWith positiveMassAlgebra s eta axis remote i x ≤ staticLinearMass s eta i := by
  unfold linearWith staticLinearMass
  apply Nat.le_trans (linearFold_le axis remote x _ _)
  cases remote <;> simp [positiveMassAlgebra, Nat.le_max_left]

def staticClauseWidth (s : Scheme I H) (eta : H) (row : Nat) (selected : List (I × Bool)) : Nat :=
  (((selected.filter fun z => (s.edge z.1).1 == row).map fun z => staticLinearWidth s eta z.1+1).sum)+1

private theorem factorMass_le (s : Scheme I H) (eta : H) (axis : Nat) (x : Nat → Bool) (z : I × Bool) :
    clauseFactorWith positiveMassAlgebra s eta axis x z ≤ 2^(staticLinearWidth s eta z.1+1) := by
  rcases z with ⟨i,b⟩
  have h := Nat.lt_of_le_of_lt (linearMass_static s eta axis false i x) (strictWidth_sound (staticLinearMass s eta i))
  change _ < 2^staticLinearWidth s eta i at h
  have hp : 0 < 2^staticLinearWidth s eta i := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  cases b <;> cases he : s.positive i <;> simp [clauseFactorWith,positiveMassAlgebra,he] <;> (simp only [positiveMassAlgebra] at h; omega)

private theorem productMass_le (xs : List X) (f w : X → Nat) (n b : Nat)
    (hn : n ≤ 2^b) (hf : ∀ x ∈ xs, f x ≤ 2^w x) :
    (xs.map f).foldl Nat.mul n ≤ 2^(b+(xs.map w).sum) := by
  induction xs generalizing n b with
  | nil => simpa using hn
  | cons x xs ih =>
    have h := ih (n*f x) (b+w x) (by rw [Nat.pow_add]; exact Nat.mul_le_mul hn (hf x (by simp))) (fun y hy => hf y (by simp [hy]))
    simpa [Nat.add_assoc] using h

private theorem productMass_map (swidth : Nat) (xs : List X) (f w : X → Nat)
    (hf : ∀ x ∈ xs, f x ≤ 2^w x) :
    positiveMassAlgebra.product swidth (xs.map f) ≤ 2^((xs.map w).sum) := by
  simpa [MarkedAlgebra.product,positiveMassAlgebra] using productMass_le xs f w 1 0 (by decide) hf

theorem clauseMass_static (s : Scheme I H) (eta : H) (axis row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) :
    clauseWith positiveMassAlgebra s eta axis row selected x ≤ 2^staticClauseWidth s eta row selected := by
  let ins := selected.filter (fun z => (s.edge z.1).1 == row)
  have h := productMass_map s.width ins (clauseFactorWith positiveMassAlgebra s eta axis x)
    (fun z => staticLinearWidth s eta z.1+1) (fun z _ => factorMass_le s eta axis x z)
  have hp : 0 < 2^((ins.map fun z => staticLinearWidth s eta z.1+1).sum) := Nat.pow_pos (by decide)
  unfold clauseWith staticClauseWidth
  change (if ins.any Prod.snd then _ else _) ≤ 2^((ins.map fun z => staticLinearWidth s eta z.1+1).sum+1)
  rw [Nat.pow_succ]
  simp only [positiveMassAlgebra, id_eq]
  change (if ins.any Prod.snd then (ins.map (clauseFactorWith positiveMassAlgebra s eta axis x)).foldl Nat.mul 1 else 1+(ins.map (clauseFactorWith positiveMassAlgebra s eta axis x)).foldl Nat.mul 1) ≤ _
  change (ins.map (clauseFactorWith positiveMassAlgebra s eta axis x)).foldl Nat.mul 1 ≤ _ at h
  split <;> omega

private theorem wordCount (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

/-- Each accepted assignment has mass at most 2^w. This bound counts all
assignments by their cardinality, not by constructing their list. -/
private theorem clusterFold_le (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) (vars rows : List Nat) (remotes : List (I × Bool))
    (bits : List Mask) (n : Nat) :
    bits.foldl (clusterStepWith positiveMassAlgebra s eta gamma axis color selected vars rows remotes) n ≤
    n + bits.length * 2^((rows.map fun i => staticClauseWidth s eta i selected).sum + (remotes.map fun z => staticLinearWidth s eta z.1).sum) := by
  let w := (rows.map fun i => staticClauseWidth s eta i selected).sum + (remotes.map fun z => staticLinearWidth s eta z.1).sum
  have hstep (acc : Nat) (bs : Mask) : clusterStepWith positiveMassAlgebra s eta gamma axis color selected vars rows remotes acc bs ≤ acc+2^w := by
    let x := fun j => (vars.zip bs).any (fun (v,b) => v == j && b)
    have hl := productMass_map s.width rows (fun i => clauseWith positiveMassAlgebra s eta axis i selected x) (fun i => staticClauseWidth s eta i selected) (fun i _ => clauseMass_static s eta axis i selected x)
    change (rows.map (fun i => clauseWith positiveMassAlgebra s eta axis i selected x)).foldl Nat.mul 1 ≤ _ at hl
    have hr := productMass_le remotes (fun z => linearWith positiveMassAlgebra s eta axis true z.1 x) (fun z => staticLinearWidth s eta z.1) _ _ hl (fun z _ => Nat.le_of_lt (Nat.lt_of_le_of_lt (linearMass_static s eta axis true z.1 x) (strictWidth_sound _)))
    unfold clusterStepWith
    dsimp only
    change (if s.localChecks eta gamma axis color x then acc + ((rows.map fun i => clauseWith positiveMassAlgebra s eta axis i selected x) ++ (remotes.map fun z => linearWith positiveMassAlgebra s eta axis true z.1 x)).foldl Nat.mul 1 else acc) ≤ _
    rw [List.foldl_append]
    split
    · exact Nat.add_le_add_left hr acc
    · exact Nat.le_add_right _ _
  induction bits generalizing n with
  | nil => simp
  | cons b bits ih =>
    simp only [List.foldl_cons,List.length_cons,Nat.succ_mul]
    have h := ih (clusterStepWith positiveMassAlgebra s eta gamma axis color selected vars rows remotes n b)
    have hs := hstep n b
    change _ ≤ _ + bits.length * 2^w at h
    change _ ≤ n + (bits.length*2^w+2^w)
    omega

def staticClusterWidth (s : Scheme I H) (eta : H) (axis color : Nat) (selected : List (I × Bool)) : Nat :=
  let vars := (List.range s.variables.length).filter fun j => s.variables[j]![axis]! == color
  let rows := (List.range s.predicates.length).filter fun i => s.predicates[i]![axis]! == color
  let remotes := selected.filter fun (i,b) => b && s.variables[(s.edge i).2]![axis]! == color
  vars.length + ((rows.map fun i => staticClauseWidth s eta i selected).sum + (remotes.map fun z => staticLinearWidth s eta z.1).sum) + 1

theorem clusterMass_static (s : Scheme I H) (eta gamma : H) (axis color : Nat) (selected : List (I × Bool)) :
    clusterWith positiveMassAlgebra s eta gamma axis color selected ≤ 2^staticClusterWidth s eta axis color selected := by
  let vars := (List.range s.variables.length).filter fun j => s.variables[j]![axis]! == color
  let rows := (List.range s.predicates.length).filter fun i => s.predicates[i]![axis]! == color
  let remotes := selected.filter fun (i,b) => b && s.variables[(s.edge i).2]![axis]! == color
  let w := (rows.map fun i => staticClauseWidth s eta i selected).sum + (remotes.map fun z => staticLinearWidth s eta z.1).sum
  change (words vars.length).foldl (clusterStepWith positiveMassAlgebra s eta gamma axis color selected vars rows remotes) 1 ≤ 2^(vars.length+w+1)
  apply Nat.le_trans (clusterFold_le s eta gamma axis color selected vars rows remotes _ 1)
  change 1+(words vars.length).length*2^w ≤ 2^(vars.length+w+1)
  rw [wordCount, Nat.pow_succ, Nat.pow_add 2 vars.length w]
  have hp : 0 < 2^vars.length * 2^w := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  omega

def staticContractionWidth (s : Scheme I H) (eta : H) (axis : Nat) (m : Mask) : Nat :=
  ((List.range s.colors).map fun color => staticClusterWidth s eta axis color (s.incidences.zip m)).sum + 1

theorem contractionPositiveMass_static (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) :
    contractionPositiveMass s eta gamma axis m < 2^staticContractionWidth s eta axis m := by
  unfold contractionPositiveMass contractionWith staticContractionWidth
  have h := productMass_map s.width (List.range s.colors) (fun color => clusterWith positiveMassAlgebra s eta gamma axis color (s.incidences.zip m)) (fun color => staticClusterWidth s eta axis color (s.incidences.zip m)) (fun color _ => clusterMass_static s eta gamma axis color (s.incidences.zip m))
  rw [Nat.pow_succ]
  have hp : 0 < 2^((List.range s.colors).map fun color => staticClusterWidth s eta axis color (s.incidences.zip m)).sum := Nat.pow_pos (by decide)
  omega

theorem ownerContraction_static_peak_width (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (m : Mask) :
    (ownerContractionMassReceipt s eta gamma axis cap m).peak < 2^staticContractionWidth s eta axis m :=
  ownerContractionMassReceipt_width s eta gamma axis cap m _ (contractionPositiveMass_static s eta gamma axis m)

#print axioms ownerContraction_static_peak_width
end GIR.Counting
