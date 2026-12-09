import Mathlib.Data.Fin.Embedding

/-! Physical producer stack ABI. Six named ports connect directly to the
existing DFS words; all other local stacks lie in a disjoint low window.
The used-variable marker never belongs to this window. -/
namespace GIR.Complexity.RegisterDFS

def producerPortValue (i : Nat) : Nat :=
  if i = 0 then 95 else if i = 1 then 66 else if i = 2 then 259 else
  if i = 3 then 264 else if i = 4 then 267 else if i = 5 then 263 else i+100

theorem producerPortValue_scratch {i : Nat} (hi : 6 ≤ i) :
    producerPortValue i = i+100 := by
  unfold producerPortValue
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  have h2 : i ≠ 2 := by omega
  have h3 : i ≠ 3 := by omega
  have h4 : i ≠ 4 := by omega
  have h5 : i ≠ 5 := by omega
  simp [h0,h1,h2,h3,h4,h5]

theorem producerPortValue_cases (i : Nat) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ 6 ≤ i := by omega

theorem producerPortValue_injective_bounded {i j : Nat} (hi : i < 156) (hj : j < 156)
    (h : producerPortValue i = producerPortValue j) : i = j := by
  rcases producerPortValue_cases i with rfl | rfl | rfl | rfl | rfl | rfl | hil <;>
    rcases producerPortValue_cases j with rfl | rfl | rfl | rfl | rfl | rfl | hjl <;>
    (try rw [producerPortValue_scratch hil] at h) <;>
    (try rw [producerPortValue_scratch hjl] at h) <;>
    simp [producerPortValue] at h <;> omega

def producerStackWindow (S : Nat) (hS : S ≤ 156) : Fin S ↪ Fin 1220 where
  toFun i := ⟨producerPortValue i.val, by
    have hi := i.isLt
    rcases producerPortValue_cases i.val with h | h | h | h | h | h | h
    all_goals first | rw [h]; decide | rw [producerPortValue_scratch h]; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    apply producerPortValue_injective_bounded (by have := i.isLt; omega)
      (by have := j.isLt; omega)
    exact congrArg Fin.val h

theorem producerStackWindow_marker {S : Nat} (hS : S ≤ 156) (i : Fin S) :
    producerStackWindow S hS i ≠ 86 := by
  intro h
  have hv : producerPortValue i.val = 86 := congrArg Fin.val h
  rcases producerPortValue_cases i.val with hi | hi | hi | hi | hi | hi | hi
  all_goals first | (rw [hi] at hv; simp [producerPortValue] at hv) | (rw [producerPortValue_scratch hi] at hv; omega)

theorem producerStackWindow_range {S : Nat} (hS : S ≤ 156) (i : Fin S) :
    (producerStackWindow S hS i).val < 256 ∨
      producerStackWindow S hS i = 259 ∨ producerStackWindow S hS i = 264 ∨
      producerStackWindow S hS i = 267 ∨ producerStackWindow S hS i = 263 := by
  have hval : (producerStackWindow S hS i).val = producerPortValue i.val := rfl
  rcases producerPortValue_cases i.val with h | h | h | h | h | h | h
  · left; rw [hval,h]; decide
  · left; rw [hval,h]; decide
  · right; left; apply Fin.ext; rw [hval,h]; rfl
  · right; right; left; apply Fin.ext; rw [hval,h]; rfl
  · right; right; right; left; apply Fin.ext; rw [hval,h]; rfl
  · right; right; right; right; apply Fin.ext; rw [hval,h]; rfl
  · left; rw [hval,producerPortValue_scratch h]; have := i.isLt; omega

/-- Existing 109-stack routing bank, with six boundary ports and 103
scratch stacks. An implementation may permute its local indices. -/
def integrationStacks : Fin 109 ↪ Fin 1220 := producerStackWindow 109 (by decide)

#print axioms producerPortValue_injective_bounded
#print axioms producerStackWindow_marker
#print axioms producerStackWindow_range
end GIR.Complexity.RegisterDFS
