import GIR

/-! Check that the minimal public entry point still exposes the frozen
machine, its acceptance theorem and the existential headline theorem without auxiliary imports. -/

#check GIR.Complexity.PolyTFinalTheorem.theMachine
#check GIR.Complexity.PolyTFinalTheorem.theMachine_accepts

#check GIR.Complexity.PolyTFinalTheorem.exists_subexponential_countSAT

open GIR.Contract.V1 in
example : ∃ M : Program, ExactOn M (fun _ => True) ∧ UniformOn M width3 :=
  GIR.Complexity.PolyTFinalTheorem.exists_subexponential_countSAT
