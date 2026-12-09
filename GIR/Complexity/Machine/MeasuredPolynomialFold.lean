import GIR.Complexity.Machine.TermProductRouting
import GIR.Complexity.Polynomial.PolynomialOperations
import OAI.Algorithms.SubexponentialSAT.RecordPrograms

/-! A measured, typed specialization of the existing record iterator.
Only admitted serialized terms need a callback proof; no behavior on
malformed records is presumed. The accumulator relation can carry the
actual sparse representation, support and coefficient mass bounds.
This module isolates the iterator induction from P07's callback proof. -/
namespace GIR.Complexity.MeasuredPolynomialFold
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding

abbrev State := StructuredProgram.State

/-- A contract on the actual fixed command, not on an unmetered
semantic callback. The parser's physical ports are explicitly restored
and its found bit is false: every input record is visited. -/
def StepContract {r s : Nat} {A C : Type}
    (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (encode : A → List Bool) (step : C → A → C)
    (rel : State r s → C → Prop) (cost : A → Nat) (items : List A) : Prop :=
  ∀ x ∈ items, ∀ (a : C) (base : State r s) (tail : List Bool), rel base a →
    ∃ n next, n ≤ cost x ∧ rel next (step a x) ∧
      Eval callback n (RecordPrograms.state p base false true false tail (encode x).reverse)
        (RecordPrograms.state p next false true false tail [])

def budget {A : Type} (encode : A → List Bool) (cost : A → Nat) : List A → Nat
  | [] => 0
  | x::xs => 6*(encode x).length+cost x+7+budget encode cost xs

theorem budget_le {A : Type} (encode : A → List Bool) (cost : A → Nat)
    (items : List A) (L B : Nat)
    (hl : ∀ x ∈ items, (encode x).length ≤ L)
    (hc : ∀ x ∈ items, cost x ≤ B) :
    budget encode cost items ≤ (6*L+B+7)*items.length := by
  induction items with
  | nil => simp [budget]
  | cons x xs ih =>
    have h1 := hl x (by simp)
    have h2 := hc x (by simp)
    have ht := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (fun y hy => hc y (List.mem_cons_of_mem _ hy))
    simp only [budget,List.length_cons,Nat.mul_succ]
    omega

theorem loop_eval {r s : Nat} {A C : Type}
    (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (encode : A → List Bool) (step : C → A → C)
    (rel : State r s → C → Prop) (cost : A → Nat) (items : List A)
    (h : StepContract p callback encode step rel cost items)
    (suffix : List Bool) (base : State r s) (a : C) (ha : rel base a) :
    ∃ n next, n ≤ 1+budget encode cost items ∧ rel next (items.foldl step a) ∧
      Eval (RecordPrograms.loop p callback) n
        (RecordPrograms.afterTag p base (items.map encode) suffix)
        (RecordPrograms.state p next false true false suffix []) := by
  induction items generalizing base a with
  | nil =>
    refine ⟨1,base,by simp [budget],ha,?_⟩
    apply Eval.while_false
    simp [RecordPrograms.afterTag]
  | cons x xs ih =>
    let tail := encodeRecords (xs.map encode) ++ suffix
    obtain ⟨n,middle,hn,hm,hcb⟩ := h x (by simp) a base tail ha
    have hread : Eval (RecordPrograms.reader p) (6*(encode x).length+4)
        (RecordPrograms.afterTag p base ((x::xs).map encode) suffix)
        (RecordPrograms.state p base false true false tail (encode x).reverse) := by
      simpa [RecordPrograms.afterTag,tail] using
        RecordPrograms.reader_eval p base (encode x) tail [] true true false
    have hbranch : Eval
        (.ite p.found (RecordPrograms.atom (.set p.tag false))
          (RecordPrograms.atom (.pop p.source p.tag p.present))) 2
        (RecordPrograms.state p middle false true false tail [])
        (RecordPrograms.afterTag p middle (xs.map encode) suffix) := by
      apply Eval.ite_false (by simp)
      exact RecordPrograms.pop_list_eval p middle (xs.map encode) suffix false true
    have hrest : StepContract p callback encode step rel cost xs := by
      intro y hy
      exact h y (List.mem_cons_of_mem _ hy)
    obtain ⟨m,next,hmb,hnext,hloop⟩ := ih hrest middle (step a x) hm
    have hguard : (RecordPrograms.afterTag p base ((x::xs).map encode) suffix).regs p.tag = true := by
      simp [RecordPrograms.afterTag]
    refine ⟨(6*(encode x).length+4+(n+2))+m+1,next,?_,hnext,?_⟩
    · simp only [budget]
      omega
    · exact Eval.while_true hguard (hread.seq (hcb.seq hbranch)) hloop

/-- The actual input list, parser, callback, guard and accumulator
invariant are connected in one trace. The output has the exact fold
order, including cancellation and every duplicate-key visit. -/
theorem iterate_eval {r s : Nat} {A C : Type}
    (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (encode : A → List Bool) (step : C → A → C)
    (rel : State r s → C → Prop) (cost : A → Nat) (items : List A)
    (h : StepContract p callback encode step rel cost items)
    (suffix : List Bool) (base : State r s) (a : C) (ha : rel base a)
    (v pr f : Bool) :
    ∃ n next, n ≤ 3+budget encode cost items ∧ rel next (items.foldl step a) ∧
      Eval (RecordPrograms.iterate p callback) n
        (RecordPrograms.state p base v pr f (encodeRecords (items.map encode) ++ suffix) [])
        (RecordPrograms.state p next false true false suffix []) := by
  obtain ⟨n,next,hn,hnext,hloop⟩ :=
    loop_eval p callback encode step rel cost items h suffix base a ha
  refine ⟨1+(1+n),next,by omega,hnext,?_⟩
  exact Eval.seq (RecordPrograms.set_found_eval p base v pr f false _ [])
    (Eval.seq (RecordPrograms.pop_list_eval p base (items.map encode) suffix v pr) hloop)

abbrev Term := Exponent × Int

def encodeTerm (t : Term) : List Bool := (termWords binaryNat t).payload

def pairStep (t : Term) (acc : Poly) (u : Term) : Poly :=
  insertTerm (List.zipWith (·+·) t.1 u.1) (t.2*u.2) acc

def rowStep (q : Poly) (acc : Poly) (t : Term) : Poly :=
  q.foldl (pairStep t) acc

/-- One actual row. A later caller must discharge the concrete callback
contract by term-pair parsing, multiplication, routing and P07 insertion.
The theorem does not posit an atomic polynomial operation. -/
theorem row_eval {r s : Nat}
    (ports : RecordPrograms.Ports r s) (pair : Cmd r s)
    (rel : State r s → Poly → Prop) (cost : Term → Nat)
    (t : Term) (q acc : Poly)
    (h : StepContract ports pair encodeTerm (pairStep t) rel cost q)
    (suffix : List Bool) (base : State r s) (ha : rel base acc)
    (v pr f : Bool) :
    ∃ n next, n ≤ 3+budget encodeTerm cost q ∧ rel next (rowStep q acc t) ∧
      Eval (RecordPrograms.iterate ports pair) n
        (RecordPrograms.state ports base v pr f (encodeRecords (q.map encodeTerm) ++ suffix) [])
        (RecordPrograms.state ports next false true false suffix []) :=
  iterate_eval ports pair encodeTerm (pairStep t) rel cost q h suffix base acc ha v pr f

/-- Every intermediate sparse accumulator stays in the same finite
universe, including a cancellation that removes a key. -/
theorem pairStep_within (K : Finset Exponent) (t u : Term) (a : Poly)
    (ha : PhysicalWithin K a) (hk : List.zipWith (·+·) t.1 u.1 ∈ K) :
    PhysicalWithin K (pairStep t a u) := by
  have h := (insertReceipt_invariant_cost K a (List.zipWith (·+·) t.1 u.1) (t.2*u.2) ha hk).1
  rw [insertReceipt_value] at h
  exact h

theorem rowStep_within (K : Finset Exponent) (t : Term) (q a : Poly)
    (ha : PhysicalWithin K a)
    (hk : ∀ u ∈ q, List.zipWith (·+·) t.1 u.1 ∈ K) :
    PhysicalWithin K (rowStep q a t) := by
  induction q generalizing a with
  | nil => exact ha
  | cons u q ih =>
    exact ih (pairStep t a u) (pairStep_within K t u a ha (hk u (by simp)))
      (fun v hv => hk v (List.mem_cons_of_mem _ hv))

/-- Conditional outer loop, with a fixed row command. The row contract
must account for actual replay of the right source and its cleanup.
This is a composition rule, not a claim that the row contract exists. -/
theorem product_eval {r s : Nat}
    (ports : RecordPrograms.Ports r s) (row : Cmd r s)
    (rel : State r s → Poly → Prop) (cost : Term → Nat)
    (p q : Poly)
    (h : StepContract ports row encodeTerm (rowStep q) rel cost p)
    (suffix : List Bool) (base : State r s) (ha : rel base [])
    (v pr f : Bool) :
    ∃ n next, n ≤ 3+budget encodeTerm cost p ∧ rel next (mul p q) ∧
      Eval (RecordPrograms.iterate ports row) n
        (RecordPrograms.state ports base v pr f (encodeRecords (p.map encodeTerm) ++ suffix) [])
        (RecordPrograms.state ports next false true false suffix []) := by
  obtain ⟨n,next,hn,hrel,he⟩ :=
    iterate_eval ports row encodeTerm (rowStep q) rel cost p h suffix base [] ha v pr f
  refine ⟨n,next,hn,?_,he⟩
  change rel next (p.foldl (rowStep q) [])
  exact hrel

#print axioms budget_le
#print axioms loop_eval
#print axioms iterate_eval
#print axioms row_eval
#print axioms pairStep_within
#print axioms rowStep_within
#print axioms product_eval
end GIR.Complexity.MeasuredPolynomialFold
