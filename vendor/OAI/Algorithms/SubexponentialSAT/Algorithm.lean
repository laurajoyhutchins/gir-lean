namespace OAI.Algorithms

namespace SubexponentialSAT.Algorithm

universe u

/-- The three actual instructions of the arithmetic kernel. -/
inductive Instr (R : Type u) where
  | push : R → Instr R
  | add : Instr R
  | mul : Instr R

end SubexponentialSAT.Algorithm

end OAI.Algorithms
