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
open SubexpNormalizeProgram (filterState reverseRecordsCmd reverseRecords_eval reverseRecords_budget)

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
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    cases h : active axis remote x t with
    | false =>
      simpa [selectedTerms,add,h] using ih a
    | true =>
      simpa [selectedTerms,add,h] using ih (insertTerm t.degree t.coefficient a)

def rawTerms (p : Placement) (d : Nat) (s : Slot) (b : List Slot)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) : Poly :=
  b.filterMap fun t =>
    let c := GIR.Linear.coefficient s.mask t.mask d
    let e := mismatches p.predicates[s.edge.1]! p.variables[t.edge.2]!
    if c == 0 then none
    else if ((e[axis]! != 0) == remote) && x t.edge.2 then some (e,c) else none

/-- The original occupied-slot visits are retained exactly. In particular,
multiple distinct slots with equal exponent keys are not deduplicated. -/
theorem rawTerms_selected (p : Placement) (d : Nat) (s : Slot) (b : List Slot)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) :
    rawTerms p d s b axis remote x =
      selectedTerms axis remote x (occupiedTerms p d b s) := by
  induction b with
  | nil => rfl
  | cons t b ih =>
    let c := GIR.Linear.coefficient s.mask t.mask d
    let e := mismatches p.predicates[s.edge.1]! p.variables[t.edge.2]!
    by_cases hc : c = 0
    · simpa [rawTerms,occupiedTerms,selectedTerms,c,hc] using ih
    · have hraw : rawTerms p d s (t::b) axis remote x =
          (if ((e[axis]! != 0) == remote) && x t.edge.2 then (e,c)::rawTerms p d s b axis remote x
           else rawTerms p d s b axis remote x) := by
        by_cases hs : (((e[axis]! != 0) == remote) && x t.edge.2) = true <;>
          simp [rawTerms,c,e,hc,hs]
      have hocc : occupiedTerms p d (t::b) s =
          ⟨t.edge.2,c,e⟩ :: occupiedTerms p d b s := by
        simp [occupiedTerms,c,e,hc]
      rw [hraw,hocc]
      by_cases hs : (((e[axis]! != 0) == remote) && x t.edge.2) = true <;>
        simp [selectedTerms,active,hs,← selectedTerms,← ih]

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

theorem occupied_linearPart_exact (p : Prepared) (eta : Hints) (axis : Nat)
    (remote : Bool) (i : Incidence) (x : Nat → Bool) (s : Slot) (b : List Slot)
    (hi : i.terms = occupiedTerms p.placement p.d b s) :
    let c := if remote then 0 else GIR.Linear.constant i.mask p.d
      (fun s => lookup p.keys eta[i.copy]! s)
    linearPart p eta axis remote i x =
      add (scalar (2*p.placement.k) c) (rawTerms p.placement p.d s b axis remote x) := by
  rw [linearPart_exact,hi,rawTerms_selected]

def payload (t : Exponent × Int) : List Bool := (termWords binaryNat t).payload
def records (q : Poly) : List (List Bool) := q.map payload

/-- Runtime restoration of original visit order from the reverse-cons
producer. The actual writer/reader reversal is charged, and the same
canonical records are handed to the sparse insertion fold. -/
theorem restoreOrder_eval (q : Poly) (suffix work : List Bool) (v p f : Bool) :
    ∃ n ≤ 10*(encodeRecords (records q)).length,
      Eval reverseRecordsCmd n
        (filterState v p f (encodeRecords (records q).reverse ++ suffix) work
          (encodeRecords []) [])
        (filterState false true false suffix work (encodeRecords (records q)) []) := by
  obtain ⟨n,hn,he⟩ := reverseRecords_eval (records q).reverse [] suffix work v p f
  refine ⟨n,?_,?_⟩
  · rw [reverseRecords_budget] at hn
    have hl := encodeRecords_length (records q)
    simp only [List.map_reverse,List.sum_reverse,List.length_reverse] at hn
    omega
  · simpa using he

/-- Duplicate keys and signed cancellation are genuine obligations.
A reverse record order must not be silently identified with exact add. -/
example : add [] [([0],3),([1],5),([0],-3)] = [([1],5)] := by decide
example : add [] [([0],1),([1],2)] ≠ add [] [([1],2),([0],1)] := by decide
example : add (scalar 1 3) [([0],-3),([1],2),([1],4)] = [([1],6)] := by decide

#print axioms fold_selected
#print axioms rawTerms_selected
#print axioms linearPart_exact
#print axioms occupied_linearPart_exact
#print axioms restoreOrder_eval
end GIR.Complexity.RetrievalFactorFold
