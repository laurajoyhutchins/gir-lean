import GIR

/-! Check that the minimal public entry point still exposes the frozen
machine and its acceptance theorem without auxiliary imports. -/

#check GIR.Complexity.PolyTFinalTheorem.theMachine
#check GIR.Complexity.PolyTFinalTheorem.theMachine_accepts
