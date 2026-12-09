import GIR.Complexity.Machine.ProducerAssignmentWord

/-! Runtime lookup in a copied dense assignment. A unary-delimited
variable index is consumed; every skipped variable costs a real pop.
This is used for every slot occurrence in the local hint tally, including
repeated occurrences of the same variable. -/
namespace GIR.Complexity.ProducerTruthLookup
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram
open ProducerControl (radixWord)

abbrev Data := State 4 2
abbrev Code := Cmd 4 2

def state (r : Fin 4 → Bool) (xs ix : List Bool) : Data := ⟨r,![xs,ix]⟩
def atom (a : StructuredProgram.Atom 4 2) : Code := .base (.atom a)
def readIndex : Code := atom (.pop 1 0 1)
def readBit : Code := atom (.pop 0 2 3)
def loop : Code := .while 0 (.seq readBit readIndex)
def command : Code := .seq readIndex (.seq loop readBit)

def ready (r : Fin 4 → Bool) (xs ix : List Bool) : Data :=
  state (readRegs r 0 1 ix.head?) xs ix.tail

theorem readIndex_eval (r : Fin 4 → Bool) (xs ix : List Bool) :
    Eval readIndex 1 (state r xs ix) (ready r xs ix) := by
  have he : (StructuredProgram.Atom.pop (1 : Fin 2) (0 : Fin 4) 1).eval (state r xs ix) =
      ready r xs ix := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  rw [← he]
  exact .base (.atom _ _)

theorem readBit_eval (r : Fin 4 → Bool) (v : Bool) (xs ix : List Bool) :
    Eval readBit 1 (state r (v::xs) ix) (state (readRegs r 2 3 (some v)) xs ix) := by
  have he : (StructuredProgram.Atom.pop (0 : Fin 2) (2 : Fin 4) 3).eval (state r (v::xs) ix) =
      state (readRegs r 2 3 (some v)) xs ix := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  rw [← he]
  exact .base (.atom _ _)

theorem loop_eval (r : Fin 4 → Bool) (pre xs : List Bool) :
    ∃ q, Eval loop (3*pre.length+1)
      (ready r (pre++xs) (radixWord pre.length)) (ready q xs (radixWord 0)) := by
  induction pre generalizing r with
  | nil => exact ⟨r,.while_false (by rfl)⟩
  | cons v pre ih =>
    let a := readRegs r 0 1 (some true)
    let b := readRegs a 2 3 (some v)
    have hstart : ready r ((v::pre)++xs) (radixWord (v::pre).length) =
        state a (v::(pre++xs)) (radixWord pre.length) := by
      simp [ready,radixWord,List.replicate_succ,a]
    obtain ⟨q,he⟩ := ih b
    have hr := readIndex_eval b (pre++xs) (radixWord pre.length)
    have hb := readBit_eval a v (pre++xs) (radixWord pre.length)
    have hbody : Eval (.seq readBit readIndex) 2
        (ready r ((v::pre)++xs) (radixWord (v::pre).length))
        (ready b (pre++xs) (radixWord pre.length)) := by
      rw [hstart]
      exact hb.seq hr
    have hg : (ready r ((v::pre)++xs) (radixWord (v::pre).length)).regs 0 = true := by
      rw [hstart]; rfl
    refine ⟨q,?_⟩
    rw [show 3*(v::pre).length+1 = 2+(3*pre.length+1)+1 by simp; omega]
    exact .while_true hg hbody he

theorem command_eval (r : Fin 4 → Bool) (pre : List Bool) (v : Bool) (rest : List Bool) :
    ∃ q, Eval command (3*pre.length+3)
      (state r (pre++v::rest) (radixWord pre.length))
      (state q rest []) ∧ q 2 = v := by
  obtain ⟨q,he⟩ := loop_eval r pre (v::rest)
  let a := readRegs q 0 1 (some false)
  have hstate : ready q (v::rest) (radixWord 0) = state a (v::rest) [] := rfl
  rw [hstate] at he
  let z := readRegs a 2 3 (some v)
  have hb := readBit_eval a v rest []
  refine ⟨z,?_,rfl⟩
  rw [show 3*pre.length+3 = 1+((3*pre.length+1)+1) by omega]
  exact (readIndex_eval r (pre++v::rest) (radixWord pre.length)).seq (he.seq hb)

/-- A bounded runtime index returns exactly the dense assignment's bit. -/
theorem lookup_eval (r : Fin 4 → Bool) (xs : List Bool) (j : Nat) (h : j < xs.length) :
    ∃ q, Eval command (3*j+3) (state r xs (radixWord j))
      (state q (xs.drop (j+1)) []) ∧ q 2 = xs[j]! := by
  have hl : (xs.take j).length = j := by simp [List.length_take,Nat.min_eq_left (Nat.le_of_lt h)]
  have hx : xs.take j++xs[j]::xs.drop (j+1) = xs := by
    rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
  obtain ⟨q,he,hq⟩ := command_eval r (xs.take j) xs[j] (xs.drop (j+1))
  rw [hl,hx] at he
  exact ⟨q,he,hq.trans (getElem!_pos xs j h).symm⟩

#print axioms command_eval
#print axioms lookup_eval
end GIR.Complexity.ProducerTruthLookup
