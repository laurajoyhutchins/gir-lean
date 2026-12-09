import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Function.Basic

/-! Small finite vector frame equalities, independently of SAT semantics. -/
namespace GIR.Complexity.OccurrencePortFrames

def originalPorts : Fin 4 ↪ Fin 7 where
  toFun i := ![1,2,6,4] i
  inj' := by
    intro a b h
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> (first | rfl | exact False.elim (by contradiction))

private theorem outside (i : Fin 7) (hi : i = 0 ∨ i = 3 ∨ i = 5) :
    ¬ ∃ j, originalPorts j = i := by
  rintro ⟨j,h⟩
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi with rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;> exact (by decide : ¬ originalPorts _ = _) h

private theorem frame_eq {α β γ : Type} (port : α ↪ β)
    (frame target : β → γ) (source : α → γ)
    (hit : ∀ i, target (port i) = source i)
    (miss : ∀ i, (¬ ∃ j, port j = i) → target i = frame i) :
    Function.extend port source frame = target := by
  funext i
  by_cases h : ∃ j, port j = i
  · obtain ⟨j,rfl⟩ := h
    exact (port.injective.extend_apply _ _ j).trans (hit j).symm
  · exact (Function.extend_apply' _ _ _ h).trans (miss i h).symm

private theorem originalHit {α : Type} (src marks row new empty : α) (j : Fin 4) :
    (![src,empty,marks,empty,empty,row,new] : Fin 7 → α) (originalPorts j) =
      (![empty,marks,new,empty] : Fin 4 → α) j := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

private theorem originalMiss {α : Type} (src original marks tmp row old new empty : α)
    (j : Fin 7) (h : ¬ ∃ i, originalPorts i = j) :
    (![src,empty,marks,empty,empty,row,new] : Fin 7 → α) j =
      (![src,original,marks,empty,tmp,row,old] : Fin 7 → α) j := by
  have h0 : j ≠ 1 := fun he => h ⟨0,he.symm⟩
  have h1 : j ≠ 2 := fun he => h ⟨1,he.symm⟩
  have h2 : j ≠ 4 := fun he => h ⟨3,he.symm⟩
  have h3 : j ≠ 6 := fun he => h ⟨2,he.symm⟩
  have hj : j = 0 ∨ j = 3 ∨ j = 5 := by omega
  rcases hj with h0 | h3 | h5
  · simp only [h0, Matrix.cons_val_zero]
  · simp [h3, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  · have h5' : j = (4 : Fin 6).succ := h5
    rw [h5', Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_four]
    simp

theorem extendOriginal {α : Type} (src original marks tmp row old new empty : α) :
    Function.extend originalPorts (![empty,marks,new,empty] : Fin 4 → α)
      (![src,original,marks,empty,tmp,row,old] : Fin 7 → α) =
      (![src,empty,marks,empty,empty,row,new] : Fin 7 → α) :=
  frame_eq originalPorts _ _ _ (originalHit src marks row new empty)
    (originalMiss src original marks tmp row old new empty)

#print axioms extendOriginal
end GIR.Complexity.OccurrencePortFrames
