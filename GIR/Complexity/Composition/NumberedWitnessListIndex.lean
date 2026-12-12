import GIR.Complexity.Composition.NumberedWitnessInt

/-! Existing charged list operations used by the sparsification controller. -/
namespace Groundwork.NumberedPolyTWitness
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

def contains [DecidableEq β] [NumberedEqT β] [BEq β] [LawfulBEq β]
    {b : α → β} {l : α → List β}
    (hb : NumberedPolyTWitness b) (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).contains (b x)) :=
  (any (f := fun x e => decide (b x = e)) (decide_eq (comp hb (fst id')) (snd id')) hl).congr
    (fun x => by rw [Bool.eq_iff_iff]; simp)

private theorem range_fold {β : Type} (m : List β) (j : Nat) :
    m.foldl (fun (a : List Nat) _ => a ++ [a.length]) (List.range j) =
      List.range (j + m.length) := by
  induction m generalizing j with
  | nil => simp
  | cons e m ih =>
    rw [List.foldl_cons, List.length_range, ← List.range_succ, ih, List.length_cons]
    congr 1; omega

private theorem range_len_le {m M : Nat} (h : m ≤ M) :
    len (List.range m) ≤ m * (3*M+4)+2 := by
  induction m with
  | zero => simp [len_nil]
  | succ m ih =>
    have h1 := ih (by omega)
    have h2 := len_append (List.range m) [m]
    have h3 : len [m] = len m+4 := by rw [len_cons,len_nil]
    have h4 : Nat.size m ≤ m := Nat.size_le.2 Nat.lt_two_pow_self
    rw [List.range_succ,Nat.succ_mul]
    rw [h3,len_nat] at h2
    omega

/-- The explicit range is charged against the length of the actual list. -/
def rangeLength {l : α → List β} (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => List.range (l x).length) := by
  obtain ⟨_, t, ht, _, _, hlen⟩ := hl.elim
  let h : NumberedPolyTWitness (fun x =>
      (l x).foldl (fun (a : List Nat) _ => a ++ [a.length]) []) := by
    refine foldl (g := fun _ (a : List Nat) (_ : β) => a ++ [a.length]) hl (const [])
      (append (fst (snd id')) (cons' (length (fst (snd id'))) (const [])))
      ((ht.mul (((PBWitness.const 3).mul ht).add (PBWitness.const 4))).add (PBWitness.const 2)) ?_
    intro x k
    change len (((l x).take k).foldl (fun a _ => a ++ [a.length]) (List.range 0)) ≤ _
    rw [range_fold]
    have h1 : 0 + ((l x).take k).length ≤ t (len x) := by
      have := length_le_len (l x)
      have := hlen x
      have := List.length_take_le' k (l x)
      omega
    exact (range_len_le h1).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) 2)
  exact h.congr fun x => by
    change (l x).foldl (fun a _ => a ++ [a.length]) (List.range 0) = _
    rw [range_fold]; simp

def zipIdx {l : α → List β} (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).zipIdx) :=
  (zip hl (rangeLength hl)).congr
    (fun x => by rw [List.zipIdx_eq_zip_range', List.range_eq_range'])

end Groundwork.NumberedPolyTWitness
