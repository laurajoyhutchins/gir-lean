import GIR.Geography.PreparedRetrieval
import GIR.Complexity.Machine.RetrievalCandidateMachine

/-! Exact ordered linear-factor specification for the producer.
Keep the raw selected records in original occupied-slot order, including
every duplicate exponent. Only the measured sparse accumulation stage
may coalesce equal keys. -/
namespace GIR.Complexity.RetrievalFactorFold
open GIR.Algebra GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding


def active (axis : Nat) (remote : Bool) (x : Nat → Bool) (t : GIR.Scheme.LinearTerm) : Bool :=
  ((t.degree[axis]! != 0) == remote) && x t.varId

def selectedTerms (axis : Nat) (remote : Bool) (x : Nat → Bool)
    (ts : List GIR.Scheme.LinearTerm) : Poly :=
  ts.filterMap fun t => if active axis remote x t then some (t.degree,t.coefficient) else none

theorem fold_selected (axis : Nat) (remote : Bool) (x : Nat → Bool)
    (ts : List GIR.Scheme.LinearTerm) (a : Poly) :
    ts.foldl (fun p t => if active axis remote x t then
      insertTerm t.degree t.coefficient p else p) a =
      add a (selectedTerms axis remote x ts) := by
  unfold add selectedTerms
  rw [List.foldl_filterMap]
  congr 1
  funext p t
  split <;> rfl

/-- Sparse collision merging with the scalar advice constant as initial
accumulator is exactly the original prepared linear factor, not merely
a coefficientwise equivalent polynomial. -/
theorem linearPart_exact (p : Prepared) (eta : Hints) (axis : Nat)
    (remote : Bool) (i : Incidence) (x : Nat → Bool) :
    let c := if remote then 0 else GIR.Linear.constant i.mask p.d
      (fun s => lookup p.keys eta[i.copy]! s)
    linearPart p eta axis remote i x =
      add (scalar (2*p.placement.k) c) (selectedTerms axis remote x i.terms) := by
  unfold linearPart
  exact fold_selected axis remote x i.terms _

def payload (t : Exponent × Int) : List Bool := (termWords binaryNat t).payload
def records (q : Poly) : List (List Bool) := q.map payload

/-- Duplicate keys and signed cancellation are genuine obligations.
A reverse record order must not be silently identified with exact add. -/
example : add [] [([0],3),([1],5),([0],-3)] = [([1],5)] := by decide
example : add [] [([0],1),([1],2)] ≠ add [] [([1],2),([0],1)] := by decide
example : add (scalar 1 3) [([0],-3),([1],2),([1],4)] = [([1],6)] := by decide

#print axioms fold_selected
#print axioms linearPart_exact
end GIR.Complexity.RetrievalFactorFold
