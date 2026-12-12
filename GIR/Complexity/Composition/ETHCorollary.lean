import GIR.Complexity.Composition.PolyTFinalTheorem
import ThreeSatStatement

/-! Decision consequence of the same concrete counting computation.
The output is a single Boolean, not an uncharged external interpretation
of the count. This file uses the frozen contract encoding; Sat3.enc and
Sat3.ETH_TM have a separate input/real-rate interface. -/
namespace GIR.Complexity.ETHCorollary

open Groundwork Stepped GIR.Contract.V1
open PolyTContractCounter PolyTFrozenLowering PolyTUniformHost

/-- The finite model count is positive exactly for satisfiable formulas,
with the independently vendored propositional 3-SAT semantics. -/
theorem count_pos_iff_satisfiable (F : CNF) :
    0 < cnfCount F ↔ Sat3.Satisfiable F.clauses := by
  classical
  constructor
  · intro h
    cases hx : (assignments F.n).filter (satisfies F) with
    | nil => simp [cnfCount, hx] at h
    | cons w ws =>
      have hw : w ∈ (assignments F.n).filter (satisfies F) := by rw [hx]; simp
      have hs := (List.mem_filter.mp hw).2
      refine ⟨fun i => w[i.val]?.getD false, ?_⟩
      intro C hC
      change F.clauses.all (fun C => C.any fun l => w[l.1.val]?.getD false == l.2) = true at hs
      have hc := List.all_eq_true.mp hs C hC
      obtain ⟨l, hl, he⟩ := List.any_eq_true.mp hc
      exact ⟨l, hl, beq_iff_eq.mp he⟩
  · rintro ⟨a, ha⟩
    let w : Word := List.ofFn a
    have hm : w ∈ assignments F.n :=
      (ContractGIRBridge.assignments_mem F.n w).2 (by simp [w])
    have hs : satisfies F w = true := by
      unfold satisfies
      apply List.all_eq_true.mpr
      intro C hC
      obtain ⟨l, hl, he⟩ := ha C hC
      apply List.any_eq_true.mpr
      refine ⟨l, hl, beq_iff_eq.mpr ?_⟩
      have hi : l.1.val < w.length := by simpa [w] using l.1.isLt
      rw [List.getElem?_eq_getElem hi]
      simpa [w] using he
    have hw := List.mem_filter.mpr ⟨hm, hs⟩
    unfold cnfCount
    cases hx : (assignments F.n).filter (satisfies F) with
    | nil => simp [hx] at hw
    | cons x xs => simp

/-- A result in {0,1}; the existing canonical output encoder then writes
exactly one Boolean. -/
def decisionValue (n : Nat) : Nat := if 0 < n then 1 else 0

theorem decision_answer (n : Nat) :
    encodeAnswer (decisionValue n) = [decide (0 < n)] := by
  by_cases h : 0 < n <;> simp [decisionValue, h, encodeAnswer, binaryAux, signBit]

theorem decisionValue_poly : PolyT decisionValue := by
  unfold decisionValue
  fun_prop

def decisionCounter : Stepped Word Nat := wordCounter.mapOut decisionValue

@[instance_reducible] noncomputable def decisionCompiler : IsPolyT decisionCounter := by
  letI : IsPolyT wordCounter := wordCounterCompiler
  have h : PolyT (fun b : Option Nat => b.elim none (fun n => some (decisionValue n))) :=
    PolyT.optionElim PolyT.id' (PolyT.const none)
      (PolyT.some' (PolyT.comp decisionValue_poly PolyT.id'.snd))
  refine {
    enc := IsPolyT.enc (M := wordCounter)
    carried := IsPolyT.carried (M := wordCounter)
    init := IsPolyT.init (M := wordCounter)
    step := IsPolyT.step (M := wordCounter)
    out := ?_ }
  change PolyT (fun s : wordCounter.σ => (wordCounter.out s).map decisionValue)
  exact PolyT.comp (h.congr fun b => by cases b <;> rfl) (IsPolyT.out (M := wordCounter))

/-- The decision program really halts with a singleton Boolean output. -/
def DecidesWithin (P : Program) (F : CNF) (t : Nat) : Prop :=
  ∃ b : Bool, (b = true ↔ Sat3.Satisfiable F.clauses) ∧
    HaltsWithin P (encodeCNF F) [b] t

theorem decidesWithin_mono {P : Program} {F : CNF} {t u : Nat}
    (h : DecidesWithin P F t) (htu : t ≤ u) : DecidesWithin P F u := by
  obtain ⟨b, hb, ⟨r⟩⟩ := h
  exact ⟨b, hb, ⟨⟨r.toEvalsTo, r.steps_le_m.trans htu⟩⟩⟩

/-- A single fixed decision machine, with its own actual compiled runs,
has a uniform integer sublinear exponent. -/
theorem exists_decider_sublinear :
    ∃ (P : Program) (K d : Nat) (H : Nat → Nat), SublinearExponent H ∧
      ∀ F : CNF, width3 F →
        DecidesWithin P F (K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n)) := by
  letI : IsPolyT decisionCounter := decisionCompiler
  obtain ⟨P,a,c,hlower⟩ := exists_compiled_program_with_polynomial_overhead decisionCounter
  obtain ⟨K,d,H,G,hH,hG,hwidth⟩ := wordCounter_exact_subexponential_on_width3
  refine ⟨P,a*(K+1)^(c+1),(d+1)*(c+1),fun n => H n+c*G n,
    sublinearExponent_add hH (sublinearExponent_mul c hG),?_⟩
  intro F hw
  obtain ⟨T,S,hr,hT,hS⟩ := hwidth F hw
  have hd : decisionCounter.Runs (encodeCNF F) T S (decisionValue (cnfCount F)) :=
    mapOut_runs hr
  have hrun := hlower (encodeCNF F) T S (decisionValue (cnfCount F)) hd
  rw [decision_answer] at hrun
  have hdec : DecidesWithin P F (a*(T+1)*((encodeCNF F).length+S+1)^c) :=
    ⟨decide (0 < cnfCount F), by rw [decide_eq_true_iff, count_pos_iff_satisfiable], hrun⟩
  exact decidesWithin_mono hdec (host_cost_le K d a c F.n (encodeCNF F).length T S
    (H F.n) (G F.n) hT hS)

private theorem ambient_le_input (F : CNF) : F.n ≤ (encodeCNF F).length := by
  simp only [encodeCNF, unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

/-- Uniform subexponential deterministic decision on the frozen encoding.
The fixed program is chosen before the requested rational rate. -/
theorem exists_subexponential_decideSAT :
    ∃ P : Program, ∀ p q : Nat, 0 < p → 0 < q →
      ∃ C d : Nat, 0 < C ∧ ∀ F : CNF, width3 F →
        DecidesWithin P F (C*((encodeCNF F).length+1)^d*2^((p*F.n+q-1)/q)) := by
  obtain ⟨P,K,d,H,hH,hr⟩ := exists_decider_sublinear
  refine ⟨P,?_⟩
  intro p q hp hq
  obtain ⟨C,hC,hbound⟩ := sublinearEnvelope_rational K d hH p q hp hq
  exact ⟨C,d,hC,fun F hw => decidesWithin_mono (hr F hw)
    (hbound F.n (encodeCNF F).length (ambient_le_input F))⟩

/-- ETH formulated with a positive rational forbidden exponential rate,
a polynomial input-length factor, and the frozen finite Boolean-stack model.
This is not a redefinition of the vendored Sat3.ETH_TM. -/
def ETH : Prop :=
  ∃ p q : Nat, 0 < p ∧ 0 < q ∧
    ¬ ∃ (P : Program) (C d : Nat), 0 < C ∧ ∀ F : CNF, width3 F →
      DecidesWithin P F (C*((encodeCNF F).length+1)^d*2^((p*F.n+q-1)/q))

theorem not_ETH : ¬ ETH := by
  rintro ⟨p,q,hp,hq,hno⟩
  obtain ⟨P,hP⟩ := exists_subexponential_decideSAT
  obtain ⟨C,d,hC,h⟩ := hP p q hp hq
  exact hno ⟨P,C,d,hC,h⟩

#print axioms count_pos_iff_satisfiable
#print axioms exists_subexponential_decideSAT
#print axioms not_ETH
end GIR.Complexity.ETHCorollary
