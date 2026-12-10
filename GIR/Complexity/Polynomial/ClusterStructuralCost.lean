import GIR.Complexity.Polynomial.ProductStructuralCost
import GIR.Complexity.Polynomial.ConcreteMagnitude
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

/-! Value-preserving structural receipts for materialized assignment
words, cluster polynomial accumulation, and the outer contraction.
Factor construction and local-check internals remain unmetered here. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval

/-- Match the two recursive calls in the actual words definition.
The charge includes both prefix-map traversals and the left append scan.
It deliberately does not rely on sharing the recursive result. -/
def wordsReceipt : Nat → List Mask × Nat
  | 0 => ([[]],1)
  | n+1 =>
    let l := wordsReceipt n
    let r := wordsReceipt n
    (l.1.map (false :: ·) ++ r.1.map (true :: ·),
      l.2+r.2+2*l.1.length+r.1.length+1)

theorem wordsReceipt_value (n : Nat) : (wordsReceipt n).1 = words n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordsReceipt,words,ih]

theorem wordsReceipt_cost (n : Nat) :
    (wordsReceipt n).2 ≤ (2*n+1)*2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [wordsReceipt,wordsReceipt_value,words_length]
    rw [show n+1+1 = (n+1)+1 by rfl,Nat.pow_succ]
    have h : 2^(n+1) = 2*2^n := by rw [Nat.pow_succ,Nat.mul_comm]
    rw [h] at ih ⊢
    have hp : 0 < 2^n := Nat.two_pow_pos n
    nlinarith only [ih,hp]

/-- The exact factor list produced for one cluster assignment. -/
def clusterFactors (s : Scheme I H) (eta : H) (axis color : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) : List Poly :=
  let rows := (List.range s.predicates.length).filter fun i =>
    (s.predicates[i]!)[axis]! == color
  let remotes := selected.filter fun (i,b) => b &&
    (s.variables[(s.edge i).2]!)[axis]! == color
  rows.map (fun i => schemeClausePart s eta axis i selected x) ++
    remotes.map (fun (i,_) => schemeLinearPart s eta axis true i x)

def clusterAssignment (s : Scheme I H) (axis color : Nat)
    (bits : Mask) (j : Nat) : Bool :=
  let vars := (List.range s.variables.length).filter fun v =>
    (s.variables[v]!)[axis]! == color
  (vars.zip bits).any (fun (v,b) => v == j && b)

def clusterStepReceipt (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) (acc : Poly) (bits : Mask) : Poly × Nat :=
  let x := clusterAssignment s axis color bits
  if s.localChecks eta gamma axis color x then
    let p := physicalProductReceipt s.width (clusterFactors s eta axis color selected x)
    let a := addReceipt acc p.1
    (a.1,p.2+a.2+1)
  else (acc,1)

def clusterPolynomialReceipt (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) : Poly × Nat :=
  let w := wordsReceipt (clusterVariableCount s axis color)
  let a := foldReceipt (clusterStepReceipt s eta gamma axis color selected) [] w.1
  (a.1,w.2+a.2)

theorem clusterStepReceipt_value (s : Scheme I H) (eta gamma : H)
    (axis color : Nat) (selected : List (I × Bool)) (acc : Poly) (bits : Mask) :
    (clusterStepReceipt s eta gamma axis color selected acc bits).1 =
      (if s.localChecks eta gamma axis color (clusterAssignment s axis color bits) then
        add acc (product s.width
          (clusterFactors s eta axis color selected (clusterAssignment s axis color bits)))
      else acc) := by
  by_cases h : s.localChecks eta gamma axis color (clusterAssignment s axis color bits) = true <;>
    simp [clusterStepReceipt,h,physicalProductReceipt_value,addReceipt_value]

theorem clusterPolynomialReceipt_value (s : Scheme I H) (eta gamma : H)
    (axis color : Nat) (selected : List (I × Bool)) :
    (clusterPolynomialReceipt s eta gamma axis color selected).1 =
      schemeClusterSum s eta gamma axis color selected := by
  simp only [clusterPolynomialReceipt,wordsReceipt_value]
  rw [foldReceipt_value _ _ (clusterStepReceipt_value s eta gamma axis color selected)]
  rfl

/-- For one fixed universe of keys, bound addition by the square of
its cardinality, preserving the physical invariant on the accumulator. -/
theorem addReceipt_bounded_cost (u D : Nat) (p q : Poly)
    (hp : KeysWithin (BoundedKey u D) p) (hn : (keys p).Nodup)
    (hq : KeysWithin (BoundedKey u D) q) (hqn : (keys q).Nodup) :
    (keys (addReceipt p q).1).Nodup ∧
    KeysWithin (BoundedKey u D) (addReceipt p q).1 ∧
    (addReceipt p q).2 ≤ ((D+1)^u+2)*(D+1)^u := by
  have h := addReceipt_cost_le (boundedUniverse u D) p q
    ⟨hn,fun e he => boundedKey_mem_universe u D e (hp e he)⟩
    (fun e he => boundedKey_mem_universe u D e (hq e he))
  refine ⟨?_,?_,?_⟩
  · rw [addReceipt_value]
    exact keys_add_nodup p q hn
  · rw [addReceipt_value]
    exact keysWithin_add _ p q hp hq
  · exact h.2.trans (Nat.mul_le_mul
      (Nat.add_le_add_right (boundedUniverse_card_le u D) 2)
      (bounded_support_length_le u D q hqn hq))

/-- Charge all assignment visits, including local-check refusals.
The factor support and factor-count premises are explicit interfaces
for the separate geographic degree accounting. -/
theorem clusterPolynomialReceipt_cost (s : Scheme I H) (eta gamma : H)
    (axis color : Nat) (selected : List (I × Bool)) (D F : Nat)
    (hf : ∀ x, (clusterFactors s eta axis color selected x).length ≤ F)
    (hs : ∀ x p, p ∈ clusterFactors s eta axis color selected x →
      KeysWithin (BoundedKey s.width D) p ∧ (keys p).Nodup) :
    let K := (F*D+1)^s.width
    let B := clusterVariableCount s axis color
    (clusterPolynomialReceipt s eta gamma axis color selected).2 ≤
      (2*B+1)*2^(B+1) +
        (((((K+2)*K+1)*K+1)*F)+((K+2)*K)+2)*2^B := by
  let K := (F*D+1)^s.width
  let B := clusterVariableCount s axis color
  let P := (((K+2)*K+1)*K+1)*F
  let Q := (K+2)*K
  let Inv := fun p : Poly => (keys p).Nodup ∧ KeysWithin (BoundedKey s.width (F*D)) p
  have hstep : ∀ bits ∈ words B, ∀ acc, Inv acc →
      Inv (clusterStepReceipt s eta gamma axis color selected acc bits).1 ∧
      (clusterStepReceipt s eta gamma axis color selected acc bits).2 ≤ P+Q+1 := by
    intro bits hb acc ha
    let x := clusterAssignment s axis color bits
    let fs := clusterFactors s eta axis color selected x
    have hlen : fs.length*D ≤ F*D := Nat.mul_le_mul_right D (hf x)
    have hprod := physicalProductFold_cost s.width D 0 (F*D) fs (scalar s.width 1)
      (scalar_support s.width 0 1) (scalar_keys_nodup s.width 1) (hs x) (by simpa using hlen)
    have hpc : (physicalProductReceipt s.width fs).2 ≤ P :=
      hprod.trans (Nat.mul_le_mul_left _ (hf x))
    have hps : KeysWithin (BoundedKey s.width (F*D)) (physicalProductReceipt s.width fs).1 := by
      rw [physicalProductReceipt_value]
      intro e he
      have h := product_support s.width D fs (fun p hp => (hs x p hp).1) e he
      exact ⟨h.1,fun i hi => (h.2 i hi).trans hlen⟩
    have hpn : (keys (physicalProductReceipt s.width fs).1).Nodup := by
      rw [physicalProductReceipt_value]
      exact product_keys_nodup _ _
    have hadd := addReceipt_bounded_cost s.width (F*D) acc
      (physicalProductReceipt s.width fs).1 ha.2 ha.1 hps hpn
    by_cases hc : s.localChecks eta gamma axis color x = true
    · have hh : clusterStepReceipt s eta gamma axis color selected acc bits =
          ((addReceipt acc (physicalProductReceipt s.width fs).1).1,
          (physicalProductReceipt s.width fs).2+(addReceipt acc (physicalProductReceipt s.width fs).1).2+1) := by
        simp [clusterStepReceipt,← show x = clusterAssignment s axis color bits from rfl,hc,fs]
      rw [hh]
      refine ⟨⟨hadd.1,hadd.2.1⟩,?_⟩
      have h := hadd.2.2
      change (addReceipt acc (physicalProductReceipt s.width fs).1).2 ≤ Q at h
      change (physicalProductReceipt s.width fs).2+(addReceipt acc (physicalProductReceipt s.width fs).1).2+1 ≤ P+Q+1
      omega
    · have hh : clusterStepReceipt s eta gamma axis color selected acc bits = (acc,1) := by
        simp [clusterStepReceipt,← show x = clusterAssignment s axis color bits from rfl,hc]
      rw [hh]
      exact ⟨ha,by simp⟩
  have ht := foldReceipt_invariant_cost
    (clusterStepReceipt s eta gamma axis color selected) Inv (P+Q+1)
    [] (words B) (by simp [Inv,keys,KeysWithin]) hstep
  have hw := wordsReceipt_cost B
  simp only [clusterPolynomialReceipt,wordsReceipt_value]
  have h := ht.2
  rw [words_length] at h
  change (wordsReceipt B).2 + (foldReceipt _ [] (words B)).2 ≤
    (2*B+1)*2^(B+1)+(P+Q+1+1)*2^B
  omega

/-- Reuse the cluster receipts in the actual outer product and owner
filter. The receipt charges product folds and the final support scan. -/
def contractionPolynomialReceipt (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (selection : Mask) : Int × Nat :=
  let out := (List.range s.colors).map fun color =>
    clusterPolynomialReceipt s eta gamma axis color (s.incidences.zip selection)
  let p := physicalProductReceipt s.width (out.map Prod.fst)
  (((p.1.filter fun (e,_) => owner cap e == some axis).map Prod.snd).sum,
    (out.map Prod.snd).sum+p.2+p.1.length)

theorem contractionPolynomialReceipt_value (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (selection : Mask) :
    (contractionPolynomialReceipt s eta gamma axis cap selection).1 =
      schemeContract s eta gamma axis cap selection := by
  simp [contractionPolynomialReceipt,schemeContract_unfold,physicalProductReceipt_value,
    List.map_map,Function.comp_def,clusterPolynomialReceipt_value]

#print axioms wordsReceipt_value
#print axioms wordsReceipt_cost
#print axioms clusterStepReceipt_value
#print axioms clusterPolynomialReceipt_value
#print axioms addReceipt_bounded_cost
#print axioms clusterPolynomialReceipt_cost
#print axioms contractionPolynomialReceipt_value
end GIR.Complexity
