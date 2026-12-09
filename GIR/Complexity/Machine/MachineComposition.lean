import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! Shared-port composition of fixed physical commands.
The caller specifies the local port embeddings and the semantic handoff.
Each local command is compiled and linked once, and the two return
instructions are included in the exact composition cost. -/
namespace GIR.Complexity.MachineComposition
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

/-- Private second-component ports occupy the appended range. Only
explicit aliases may refer to first-component ports. Unused reserved
slots avoid compaction and its associated dependent arithmetic. -/
def stackMap {s v : Nat} (aliases : Fin v → Option (Fin s)) (i : Fin v) : Fin (s+v) :=
  match aliases i with
  | some j => ⟨j.val, by omega⟩
  | none => ⟨s+i.val, by omega⟩

theorem stackMap_inj {s v : Nat} (aliases : Fin v → Option (Fin s))
    (h : ∀ i j k, aliases i = some k → aliases j = some k → i = j) :
    Function.Injective (stackMap aliases) := by
  intro i j he
  have hv := congrArg (fun x : Fin (s+v) => x.val) he
  cases hi : aliases i with
  | none =>
    cases hj : aliases j with
    | none =>
      simp [stackMap,hi,hj] at hv
      exact Fin.ext (by omega)
    | some k =>
      have hk := k.isLt
      simp [stackMap,hi,hj] at hv
      omega
  | some k =>
    cases hj : aliases j with
    | none =>
      have hk := k.isLt
      simp [stackMap,hi,hj] at hv
      omega
    | some l =>
      have hkl : k = l := Fin.ext (by simpa [stackMap,hi,hj] using hv)
      subst l
      exact h i j k hi hj

theorem stackMap_frame {s v : Nat} (aliases : Fin v → Option (Fin s))
    (i : Fin v) (hi : aliases i = none) (j : Fin s) :
    stackMap aliases i ≠ Fin.castAdd v j := by
  intro h
  have hv := congrArg (fun x : Fin (s+v) => x.val) h
  have hj := j.isLt
  simp [stackMap,hi] at hv
  omega

theorem stackMap_shared {s v : Nat} (aliases : Fin v → Option (Fin s))
    (i : Fin v) (j : Fin s) (hi : aliases i = some j) :
    stackMap aliases i = Fin.castAdd v j := by
  apply Fin.ext
  simp [stackMap,hi]

def registers {r u : Nat} (i : Fin u) : Fin (r+u) := ⟨r+i.val,by omega⟩

theorem registers_inj {r u : Nat} : Function.Injective (@registers r u) := by
  intro i j h
  apply Fin.ext
  have h' := congrArg (fun x : Fin (r+u) => x.val) h
  change r+i.val = r+j.val at h'
  omega

theorem registers_frame {r u : Nat} (i : Fin u) (j : Fin r) :
    @registers r u i ≠ Fin.castAdd u j := by
  intro h
  have hv := congrArg (fun x : Fin (r+u) => x.val) h
  have hj := j.isLt
  change r+i.val = j.val at hv
  omega

theorem stack_shared {r s R S u v : Nat}
    (ar : Fin r → Fin R) (ast : Fin s → Fin S)
    (br : Fin u → Fin R) (bst : Fin v → Fin S)
    (a : State R S) (z : State r s)
    (ha : Function.Injective ast) (i : Fin v) (j : Fin s)
    (h : bst i = ast j) :
    (projectState br bst (embedState ar ast a z)).stacks i = z.stacks j := by
  change (embedState ar ast a z).stacks (bst i) = _
  rw [h]
  exact embedState_stack ar ast a z ha j

theorem stack_frame {r s R S u v : Nat}
    (ar : Fin r → Fin R) (ast : Fin s → Fin S)
    (br : Fin u → Fin R) (bst : Fin v → Fin S)
    (a : State R S) (z : State r s) (i : Fin v)
    (h : ∀ j, bst i ≠ ast j) :
    (projectState br bst (embedState ar ast a z)).stacks i =
      (projectState br bst a).stacks i := by
  change (embedState ar ast a z).stacks (bst i) = a.stacks (bst i)
  apply embedState_stack_frame ar ast a z (bst i)
  rintro ⟨j,hj⟩
  exact h j hj.symm

theorem register_frame {r s R S u v : Nat}
    (ar : Fin r → Fin R) (ast : Fin s → Fin S)
    (br : Fin u → Fin R) (bst : Fin v → Fin S)
    (a : State R S) (z : State r s) (i : Fin u)
    (h : ∀ j, br i ≠ ar j) :
    (projectState br bst (embedState ar ast a z)).regs i =
      (projectState br bst a).regs i := by
  change (embedState ar ast a z).regs (br i) = a.regs (br i)
  apply embedState_register_frame ar ast a z (br i)
  rintro ⟨j,hj⟩
  exact h j hj.symm

/-- Sequential composition with exact shared-port handoff. The second
execution starts in the actual projected result of the first, not a
separately supplied ideal state. -/
theorem seq_eval {r s u v R S : Nat}
    (first : Cmd r s) (second : Cmd u v)
    (ai ao : Fin s) (bi bo : Fin v)
    (ar : Fin r → Fin R) (ast : Fin s → Fin S)
    (br : Fin u → Fin R) (bst : Fin v → Fin S)
    (har : Function.Injective ar) (has : Function.Injective ast)
    (hbr : Function.Injective br) (hbs : Function.Injective bst)
    (a : State R S) (z : State r s) (y : State u v) (n m : Nat)
    (ha : Eval first n (projectState ar ast a) z)
    (hb : Eval second m (projectState br bst (embedState ar ast a z)) y) :
    let b := embedState br bst (embedState ar ast a z) y
    Eval (.seq (liftCommand first ai ao ar ast) (liftCommand second bi bo br bst))
      (n+1+(m+1)) a b ∧ projectState br bst b = y := by
  exact ⟨(eval_liftCommand_from_state first ai ao ar ast a har has ha).seq
    (eval_liftCommand_from_state second bi bo br bst _ hbr hbs hb),
    projectState_embed br bst _ y hbr hbs⟩

#print axioms stackMap_inj
#print axioms stackMap_frame
#print axioms seq_eval
#print axioms stack_shared
#print axioms stack_frame
#print axioms register_frame
end GIR.Complexity.MachineComposition
