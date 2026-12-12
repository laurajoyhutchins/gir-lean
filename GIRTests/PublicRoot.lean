import GIR
import GIR.Complexity.Composition.ConventionalETH

#check GIR.Complexity.PolyTFinalTheorem.theMachine
#check GIR.Complexity.PolyTFinalTheorem.theMachine_accepts
#check GIR.Complexity.PolyTFinalTheorem.exists_subexponential_countSAT
#check GIR.Complexity.ETHCorollary.exists_subexponential_decideSAT
#check GIR.Complexity.ETHCorollary.not_ETH

open GIR.Contract.V1 in
example : ∃ M : Program, ExactOn M (fun _ => True) ∧ UniformOn M width3 :=
  GIR.Complexity.PolyTFinalTheorem.exists_subexponential_countSAT

#check GIR.Complexity.ConventionalETH.eth_is_false
