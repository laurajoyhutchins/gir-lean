import GIR.Counting.StaticMassWidth

namespace GIR.Counting
open GIR.Algebra GIR.Scheme GIR.RobustRetrieval

private theorem sum_map_le (xs : List X) (f : X → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have hx := h x (by simp)
    omega

/-- A deliberately loose envelope in dimensions and a uniform input
linear-decoder width, independent of mask, addresses and advice pair. -/
def dimensionWidth (v r e g L : Nat) : Nat :=
  g*(v + r*(e*(L+1)+1) + e*L + 1)+1

private theorem clause_width_le (s : Scheme I H) (eta : H) (row L : Nat) (xs : List (I × Bool))
    (h : ∀ z ∈ xs, staticLinearWidth s eta z.1 ≤ L) :
    staticClauseWidth s eta row xs ≤ xs.length*(L+1)+1 := by
  unfold staticClauseWidth
  apply Nat.add_le_add_right
  apply Nat.le_trans (sum_map_le _ _ (L+1) _)
  · exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)
  · intro z hz
    exact Nat.add_le_add_right (h z (List.mem_filter.mp hz).1) 1

private theorem cluster_width_le (s : Scheme I H) (eta : H) (axis color L : Nat) (xs : List (I × Bool))
    (h : ∀ z ∈ xs, staticLinearWidth s eta z.1 ≤ L) :
    staticClusterWidth s eta axis color xs ≤ s.variables.length + s.predicates.length*(xs.length*(L+1)+1)+xs.length*L+1 := by
  let vars := (List.range s.variables.length).filter fun j => s.variables[j]![axis]! == color
  let rows := (List.range s.predicates.length).filter fun i => s.predicates[i]![axis]! == color
  let remotes := xs.filter fun (i,b) => b && s.variables[(s.edge i).2]![axis]! == color
  have hv : vars.length ≤ s.variables.length := by simpa [vars] using List.length_filter_le (fun j => s.variables[j]![axis]! == color) (List.range s.variables.length)
  have hr : rows.length ≤ s.predicates.length := by simpa [rows] using List.length_filter_le (fun i => s.predicates[i]![axis]! == color) (List.range s.predicates.length)
  have hm : remotes.length ≤ xs.length := List.length_filter_le _ _
  have hrows := Nat.le_trans (sum_map_le rows (fun i => staticClauseWidth s eta i xs) _ (fun i _ => clause_width_le s eta i L xs h)) (Nat.mul_le_mul_right _ hr)
  have hremotes := Nat.le_trans (sum_map_le remotes (fun z => staticLinearWidth s eta z.1) L (fun z hz => h z (List.mem_filter.mp hz).1)) (Nat.mul_le_mul_right _ hm)
  change vars.length+((rows.map fun i => staticClauseWidth s eta i xs).sum+(remotes.map fun z => staticLinearWidth s eta z.1).sum)+1 ≤ _
  omega

theorem staticContractionWidth_dimension (s : Scheme I H) (eta : H) (axis L : Nat) (m : Mask)
    (h : ∀ z ∈ s.incidences.zip m, staticLinearWidth s eta z.1 ≤ L) :
    staticContractionWidth s eta axis m ≤ dimensionWidth s.variables.length s.predicates.length s.incidences.length s.colors L := by
  let xs := s.incidences.zip m
  have he : xs.length ≤ s.incidences.length := by simp [xs,List.length_zip,Nat.min_le_left]
  have hc := fun color => cluster_width_le s eta axis color L xs h
  have hb : ∀ color ∈ List.range s.colors,
      staticClusterWidth s eta axis color xs ≤ s.variables.length+s.predicates.length*(s.incidences.length*(L+1)+1)+s.incidences.length*L+1 := by
    intro color _
    have h₁ := Nat.mul_le_mul_left s.predicates.length (Nat.add_le_add_right (Nat.mul_le_mul_right (L+1) he) 1)
    have h₂ := Nat.mul_le_mul_right L he
    have h₃ := hc color
    omega
  unfold staticContractionWidth dimensionWidth
  have hs := sum_map_le (List.range s.colors) (fun color => staticClusterWidth s eta axis color xs) _ hb
  rw [List.length_range] at hs
  exact Nat.add_le_add_right hs 1

theorem ownerContraction_dimension_peak (s : Scheme I H) (eta gamma : H) (axis cap L : Nat) (m : Mask)
    (h : ∀ z ∈ s.incidences.zip m, staticLinearWidth s eta z.1 ≤ L) :
    (ownerContractionMassReceipt s eta gamma axis cap m).peak < 2^dimensionWidth s.variables.length s.predicates.length s.incidences.length s.colors L :=
  Nat.lt_of_lt_of_le (ownerContraction_static_peak_width s eta gamma axis cap m)
    (Nat.pow_le_pow_right (by decide) (staticContractionWidth_dimension s eta axis L m h))

#print axioms ownerContraction_dimension_peak
end GIR.Counting
