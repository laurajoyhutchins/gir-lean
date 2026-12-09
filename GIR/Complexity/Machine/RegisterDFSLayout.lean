import Mathlib.Data.Fin.Embedding

/-! Fixed register windows for the native DFS and producer. -/
namespace GIR.Complexity.RegisterDFS

def window {R count : Nat} (offset : Nat) (h : offset+count ≤ R) : Fin count ↪ Fin R where
  toFun i := ⟨offset+i.val,by have := i.isLt; omega⟩
  inj' := by
    intro i j he
    apply Fin.ext
    have hv := congrArg Fin.val he
    change offset+i.val = offset+j.val at hv
    omega

theorem window_disjoint {R a b : Nat} (ha : a ≤ R) (hb : a+b ≤ R)
    (i : Fin a) (j : Fin b) : Fin.castLEEmb ha i ≠ window a hb j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = a+j.val at hv
  have := i.isLt
  omega

def controllerRegs : Fin 80 ↪ Fin 256 := Fin.castLEEmb (by decide)
def producerRegs : Fin 145 ↪ Fin 256 := window 80 (by decide)

theorem integration_disjoint (i : Fin 80) (j : Fin 145) :
    controllerRegs i ≠ producerRegs j :=
  window_disjoint (by decide) (by decide) i j

theorem producer_range (j : Fin 145) : 80 ≤ (producerRegs j).val ∧ (producerRegs j).val < 225 := by
  change 80 ≤ 80+j.val ∧ 80+j.val < 225
  have := j.isLt
  omega

#print axioms window_disjoint
#print axioms integration_disjoint
#print axioms producer_range
end GIR.Complexity.RegisterDFS
