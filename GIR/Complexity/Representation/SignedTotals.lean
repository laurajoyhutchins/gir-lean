import GIR.Algebra.Polynomial

/-! Exact signed accumulation via two nonnegative totals. This is an
algebraic refinement of the owned-coefficient sum; bit-machine costs are
proved at the separately composed call boundary. -/
namespace GIR.Complexity
open GIR.Algebra

structure SignedTotals where
  positive : Nat
  negative : Nat
  deriving DecidableEq, Repr

def SignedTotals.value (s : SignedTotals) : Int := (s.positive : Int) - s.negative

def SignedTotals.push (s : SignedTotals) (negative : Bool) (magnitude : Nat) : SignedTotals :=
  if negative then ⟨s.positive,s.negative+magnitude⟩ else ⟨s.positive+magnitude,s.negative⟩

def SignedTotals.addInt (s : SignedTotals) (z : Int) : SignedTotals :=
  s.push (decide (z < 0)) z.natAbs

theorem SignedTotals.push_value (s : SignedTotals) (neg : Bool) (m : Nat) :
    (s.push neg m).value = s.value + (if neg then -(m : Int) else (m : Int)) := by
  cases neg <;> simp [SignedTotals.push,SignedTotals.value] <;> omega

theorem SignedTotals.addInt_value (s : SignedTotals) (z : Int) :
    (s.addInt z).value = s.value+z := by
  rw [SignedTotals.addInt,SignedTotals.push_value]
  cases z <;> simp <;> omega

theorem SignedTotals.push_mass (s : SignedTotals) (neg : Bool) (m : Nat) :
    (s.push neg m).positive+(s.push neg m).negative = s.positive+s.negative+m := by
  cases neg <;> simp [SignedTotals.push] <;> omega

/-- Shared representation-level signed coefficient fold, independent of the machine. -/
def accumulateCells (a : SignedTotals) (xs : List Int) : SignedTotals :=
  xs.foldl SignedTotals.addInt a

theorem accumulateCells_value (a : SignedTotals) (xs : List Int) :
    (accumulateCells a xs).value = a.value+xs.sum := by
  induction xs generalizing a with
  | nil => simp [accumulateCells]
  | cons x xs ih =>
    change (accumulateCells (a.addInt x) xs).value = a.value + (x+xs.sum)
    rw [ih,SignedTotals.addInt_value]
    omega

def ownedTotals (cap axis : Nat) (p : Poly) (s : SignedTotals) : SignedTotals :=
  p.foldl (fun acc t => if owner cap t.1 == some axis then acc.addInt t.2 else acc) s

theorem ownedTotals_cons (cap axis : Nat) (t : Exponent × Int) (ts : Poly) (s : SignedTotals) :
    ownedTotals cap axis (t::ts) s = ownedTotals cap axis ts
      (if owner cap t.1 == some axis then s.addInt t.2 else s) := rfl

theorem ownedTotals_value (cap axis : Nat) (p : Poly) (s : SignedTotals) :
    (ownedTotals cap axis p s).value = s.value + ((p.filter fun t => owner cap t.1 == some axis).map Prod.snd).sum := by
  induction p generalizing s with
  | nil => simp [ownedTotals]
  | cons t ts ih =>
    rw [ownedTotals_cons]
    cases h : (owner cap t.1 == some axis) <;>
      simp only [h, Bool.false_eq_true, ite_false, ite_true, List.filter_cons, List.map_cons, List.sum_cons] <;>
      rw [ih] <;> simp [SignedTotals.addInt_value] <;> omega

theorem ownedTotals_mass (cap axis : Nat) (p : Poly) (s : SignedTotals) :
    (ownedTotals cap axis p s).positive+(ownedTotals cap axis p s).negative ≤
      s.positive+s.negative+(p.map (fun t => t.2.natAbs)).sum := by
  induction p generalizing s with
  | nil => simp [ownedTotals]
  | cons t ts ih =>
    simp only [ownedTotals_cons,List.map_cons,List.sum_cons]
    cases h : (owner cap t.1 == some axis) with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      have := ih s
      omega
    | true =>
      simp only [ite_true]
      have hh := ih (s.addInt t.2)
      have hm := SignedTotals.push_mass s (decide (t.2 < 0)) t.2.natAbs
      change (s.addInt t.2).positive+(s.addInt t.2).negative = _ at hm
      omega

example : ownedTotals 0 0 [([0,1],-7),([1,0],99),([0,0],3)] ⟨0,0⟩ = ⟨3,7⟩ := by decide
example : (ownedTotals 0 0 [([0],-5),([0],5)] ⟨0,0⟩).value = 0 := by decide

#print axioms SignedTotals.push_value
#print axioms SignedTotals.addInt_value
#print axioms SignedTotals.push_mass
#print axioms accumulateCells_value
#print axioms ownedTotals_value
#print axioms ownedTotals_mass
end GIR.Complexity
