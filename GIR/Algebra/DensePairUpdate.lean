import Lean

/-! The list observation of the dense array pair update. This is the
semantic input to the shared PolyT compiler, not a second storage model
or a separate convolution algorithm. -/
namespace GIR.Algebra.DensePairUpdate

def applyPair (target : Option Nat) (x y : Int) (xs : List Int) : List Int :=
  match target with
  | none => xs
  | some k => xs.modify k (fun z => z+x*y)

def asMap (target : Option Nat) (x y : Int) (xs : List Int) : List Int :=
  (List.range xs.length).map fun i =>
    if target = some i then xs.getD i 0 + x*y else xs.getD i 0

theorem applyPair_eq_map (target : Option Nat) (x y : Int) (xs : List Int) :
    applyPair target x y xs = asMap target x y xs := by
  cases target with
  | none =>
    apply List.ext_getElem
    · simp [applyPair,asMap]
    · intro i hi hj
      have h : i < xs.length := hi
      simp [applyPair,asMap,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  | some k =>
    apply List.ext_getElem
    · simp [applyPair,asMap]
    · intro i hi hj
      have h : i < xs.length := by simpa [applyPair] using hi
      simp [applyPair,asMap,List.getElem_modify,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]

#print axioms applyPair_eq_map

end GIR.Algebra.DensePairUpdate
