import GIR.Complexity.Representation.SmallDivisor
import GIR.Complexity.Machine.SignedRefinement

/-! Word-level consecutive binomial evaluation. The metered loop consumes
unary fuel and factor counters; arithmetic uses the recovered binary
adder/multiplier and bounded unary remainder division. Charges are source
bit events and visits, not finite-machine transitions. -/
namespace GIR.Complexity.BinomialWord
open GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

private theorem decode_eq (xs : List Bool) : decodeCoord xs = toNat xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [decodeCoord,bitVal,ih]

/-- Convert a small unary counter by the existing binary carry operation. -/
def unaryRun : List Unit → List Bool × Nat
  | [] => ([],0)
  | _::us =>
    let prev := unaryRun us
    let out := addRun true [] prev.1
    (out.1,prev.2+out.2.length+1)

theorem unaryRun_spec (us : List Unit) :
    toNat (unaryRun us).1 = us.length ∧
    (unaryRun us).1.length ≤ us.length ∧
    (unaryRun us).2 ≤ 13*us.length*(us.length+1) := by
  induction us with
  | nil => simp [unaryRun]
  | cons a us ih =>
    have ha := addRun_correct_and_cost true [] (unaryRun us).1
    have hl : (addRun true [] (unaryRun us).1).1.length ≤ us.length+1 := by
      rw [addRun_eq]
      exact Nat.le_trans (length_addCarry _ _ _) (by simp; omega)
    have hc : (addRun true [] (unaryRun us).1).2.length ≤ 12*(us.length+1) := by
      exact Nat.le_trans ha.2 (by simp; omega)
    simp only [unaryRun,List.length_cons]
    refine ⟨by rw [ha.1,ih.1]; simp,hl,?_⟩
    have hh : 13*us.length*(us.length+1)+12*(us.length+1)+1 ≤
        13*(us.length+1)*(us.length+1+1) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
      omega
    omega

structure Words where
  coefficient : List Bool
  total : List Bool
  deriving DecidableEq, Repr

def initial : Words := ⟨[true],[true]⟩

def valid (n j : Nat) (s : Words) : Prop :=
  toNat s.coefficient = (statsRun n j).1 ∧ toNat s.total = (statsRun n j).2 ∧
  s.coefficient.length ≤ n+1 ∧ s.total.length ≤ n+1

private theorem statsRun_next (n j : Nat) :
    (statsRun n (j+1)).2 = (statsRun n j).2+(statsRun n (j+1)).1 := by
  simp only [statsRun_correct]
  rfl

/-- Meter the actual intermediate words, including normalization scans.
The divisor is positive under the loop invariant. -/
def step (factor den : List Unit) (s : Words) : Words × Nat :=
  let f := unaryRun factor
  let m := mulRun f.1 s.coefficient
  let q := SmallDivisor.divide den m.1
  let c := trimBits q.quotient
  let a := addRun false s.total c
  (⟨c,trimBits a.1⟩,f.2+m.2.length+q.visits+q.quotient.length+a.2.length+a.1.length+1)

def stepBudget (W : Nat) : Nat :=
  13*W*(W+1) + 40*(W+1)*(2*W+1) + 3*W*(2*W+1) + 3*W + 13*(W+1)+1

theorem stepBudget_quadratic (W : Nat) : stepBudget W ≤ 100*(W+1)*(W+1) := by
  unfold stepBudget
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc, show W*(2*W) = 2*(W*W) by ac_rfl]
  omega

theorem step_spec (n j : Nat) (factor den : List Unit) (s : Words)
    (hj : j < n) (hf : factor.length = n-j) (hd : den.length = j+1)
    (hs : valid n j s) :
    valid n (j+1) (step factor den s).1 ∧ (step factor den s).2 ≤ stepBudget (n+1) := by
  let W := n+1
  let f := unaryRun factor
  let m := mulRun f.1 s.coefficient
  let q := SmallDivisor.divide den m.1
  let c := trimBits q.quotient
  let a := addRun false s.total c
  obtain ⟨hsc,hst,hwc,hwt⟩ := hs
  have hu := unaryRun_spec factor
  have hfw : f.1.length ≤ W := Nat.le_trans hu.2.1 (by omega)
  have hfc : f.2 ≤ 13*W*(W+1) := Nat.le_trans hu.2.2
    (Nat.mul_le_mul (Nat.mul_le_mul_left 13 (by omega)) (by omega))
  have hm := mulRun_correct_and_cost f.1 s.coefficient
  have hmv : decodeCoord m.1 = (statsRun n j).1*(n-j) := by
    rw [decode_eq,hm.1,hu.1,hsc,hf,Nat.mul_comm]
  have hmw : m.1.length ≤ 3*W := by
    change (mulRun f.1 s.coefficient).1.length ≤ _
    rw [mulRun_eq]
    change (mul f.1 s.coefficient).length ≤ _
    have h := length_mul f.1 s.coefficient
    omega
  have hmc : m.2.length ≤ 40*(W+1)*(2*W+1) := by
    exact Nat.le_trans hm.2 (Nat.mul_le_mul (Nat.mul_le_mul_left 40 (by omega)) (by omega))
  have hdp : 0 < den.length := by omega
  have hq := SmallDivisor.divide_spec den m.1 hdp
  dsimp only at hq
  have hqv := SmallDivisor.binomial_division n j den m.1 hd hmv
  rw [← SmallDivisor.divide_projection] at hqv
  have hcv : toNat c = (statsRun n (j+1)).1 := by
    have h := (trimBits_spec q.quotient).1
    rw [← decode_eq q.quotient] at h
    exact h.trans hqv.1
  have hcw : c.length ≤ W := by
    apply trimmed_width_of_bound
    rw [← decode_eq]
    rw [hqv.1]
    have h := (statsRun_bounds n (j+1)).1
    rw [show W = n+1 by rfl, Nat.pow_succ]
    have hp := Nat.two_pow_pos n
    omega
  have hqc : q.visits ≤ 3*W*(2*W+1) :=
    Nat.le_trans hq.2.2.2 (Nat.mul_le_mul hmw (by omega))
  have hqw : q.quotient.length ≤ 3*W := by rw [hq.2.2.1]; exact hmw
  have ha := addRun_correct_and_cost false s.total c
  have hav : toNat a.1 = (statsRun n (j+1)).2 := by
    rw [ha.1,hst,hcv,statsRun_next]
    simp
  have haw : a.1.length ≤ W+1 := by
    change (addRun false s.total c).1.length ≤ _
    rw [addRun_eq]
    exact Nat.le_trans (length_addCarry _ _ _) (by omega)
  have hac : a.2.length ≤ 12*(W+1) := Nat.le_trans ha.2 (by omega)
  have htw : (trimBits a.1).length ≤ W := by
    apply trimmed_width_of_bound
    rw [hav,show W = n+1 by rfl,Nat.pow_succ]
    have h := (statsRun_bounds n (j+1)).2
    have hp := Nat.two_pow_pos n
    omega
  refine ⟨⟨hcv,(trimBits_spec a.1).1.trans hav,hcw,htw⟩,?_⟩
  change f.2+m.2.length+q.visits+q.quotient.length+a.2.length+a.1.length+1 ≤ stepBudget W
  unfold stepBudget
  omega

/-- Fuel and decreasing factor are separate unary lists. The loop never
uses natural division or multiplies decoded numerical values. -/
def run : List Unit → List Unit → List Unit → Words → Words × Nat
  | [], _, _, s => (s,0)
  | _::fuel, factor, den, s =>
    let out := step factor den s
    let rest := run fuel factor.tail (()::den) out.1
    (rest.1,out.2+rest.2)

theorem run_spec (n j : Nat) (fuel factor den : List Unit) (s : Words)
    (hj : j+fuel.length ≤ n) (hf : factor.length = n-j) (hd : den.length = j+1)
    (hs : valid n j s) :
    valid n (j+fuel.length) (run fuel factor den s).1 ∧
    (run fuel factor den s).2 ≤ fuel.length*stepBudget (n+1) := by
  induction fuel generalizing j factor den s with
  | nil => simpa [run] using hs
  | cons u fuel ih =>
    have hstep := step_spec n j factor den s (by simp at hj; omega) hf hd hs
    have ht : factor.tail.length = n-(j+1) := by simp; omega
    have hr := ih (j+1) factor.tail (()::den) (step factor den s).1
      (by simp at hj; omega) ht (by simp [hd]) hstep.1
    have he : j+1+fuel.length = j+(u::fuel).length := by simp; omega
    rw [he] at hr
    refine ⟨hr.1,?_⟩
    simp only [run,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- End-to-end word-level coefficient and inclusive sum, on the exact
in-range domain used by retrieval. Unary input construction is separate. -/
theorem run_from_initial (n d : Nat) (h : d ≤ n) :
    let out := run (List.replicate d ()) (List.replicate n ()) [()] initial
    toNat out.1.coefficient = (statsRun n d).1 ∧
    toNat out.1.total = (statsRun n d).2 ∧
    out.1.coefficient.length ≤ n+1 ∧ out.1.total.length ≤ n+1 ∧
    out.2 ≤ d*stepBudget (n+1) := by
  have hi : valid n 0 initial := by simp [valid,initial,statsRun,statsLoop,bitVal]
  have hh := run_spec n 0 (List.replicate d ()) (List.replicate n ()) [()] initial
    (by simpa) (by simp) (by simp) hi
  simp only [List.length_replicate,Nat.zero_add] at hh
  exact ⟨hh.1.1,hh.1.2.1,hh.1.2.2.1,hh.1.2.2.2,hh.2⟩

/-- A simple polynomial bound for the complete metered arithmetic loop. -/
theorem run_charge (n d : Nat) (h : d ≤ n) :
    (run (List.replicate d ()) (List.replicate n ()) [()] initial).2 ≤
      d*(100*(n+2)*(n+2)) :=
  Nat.le_trans (run_from_initial n d h).2.2.2.2
    (Nat.mul_le_mul_left d (stepBudget_quadratic (n+1)))

example : ((run [(),()] [(),(),(),(),()] [()] initial).1.coefficient) = [false,true,false,true] := by decide
example : toNat (run [(),()] [(),(),(),(),()] [()] initial).1.total = 16 := by decide
example : run [] [] [()] initial = (initial,0) := by decide

#print axioms unaryRun_spec
#print axioms stepBudget_quadratic
#print axioms step_spec
#print axioms run_spec
#print axioms run_from_initial
#print axioms run_charge
end GIR.Complexity.BinomialWord
