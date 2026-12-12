import GIR.Complexity.Composition.ETHCorollary
import GIR.Complexity.Composition.ETHInput
import GIR.Complexity.Asymptotics.ETHRate

/-! Same geographic counter, independently specified conventional SAT encoding.
The decoder is part of the certified initialization, and the output is one bit. -/
namespace GIR.Complexity.ConventionalETH
open Groundwork Stepped GIR.Contract.V1
open PolyTDFS PolyTContractCounter PolyTFrozenLowering PolyTUniformHost
open ETHCorollary
open scoped NNReal
open Turing

def standardEntry (w : Word) : PolyTDFS.Input := (ambient w,(Decode.dec w).2)
theorem standardEntry_poly : PolyT standardEntry :=
  PolyT.prodMk ambient_poly Decode.dec_polyT.snd

def standardCounter : Stepped Word Nat :=
  (concreteCounter.mapIn standardEntry).mapOut decisionValue

@[instance_reducible] noncomputable def standardCompiler : IsPolyT standardCounter := by
  letI : IsPolyT concreteCounter := concreteCounterCompiler
  have h : PolyT (fun b : Option Nat => b.elim none (fun n => some (decisionValue n))) :=
    PolyT.optionElim PolyT.id' (PolyT.const none)
      (PolyT.some' (PolyT.comp decisionValue_poly PolyT.id'.snd))
  refine {
    enc := IsPolyT.enc (M := concreteCounter)
    carried := IsPolyT.carried (M := concreteCounter)
    init := PolyT.comp (IsPolyT.init (M := concreteCounter)) standardEntry_poly
    step := IsPolyT.step (M := concreteCounter)
    out := ?_ }
  change PolyT (fun s : concreteCounter.σ => (concreteCounter.out s).map decisionValue)
  exact PolyT.comp (h.congr fun b => by cases b <;> rfl) (IsPolyT.out (M := concreteCounter))

private theorem transport_body (K d : Nat) (H : Nat → Nat)
    (hr : ∀ (a : List Unit) (F : OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.RawCNF a.length),
      (∀ C ∈ F, C.length ≤ 3) →
        concreteCounter.Runs (a,GIR.SAT.Sparsification.toGIR F)
          (K*(a.length+2)^d*2^(H a.length)) (K*(a.length+2)^d*2^(H a.length))
          (OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.rawCount F))
    (a : List Unit) (F : CNF) (ha : a.length = F.n) (hw : width3 F) :
    concreteCounter.Runs (a,(ContractInput.raw F).2)
      (K*(F.n+2)^d*2^(H F.n)) (K*(F.n+2)^d*2^(H F.n)) (cnfCount F) := by
  rcases F with ⟨n,cs⟩
  change a.length = n at ha
  subst n
  rw [← ContractGIRBridge.input_eq, ← ContractGIRBridge.count_eq]
  exact hr a (ContractGIRBridge.girInput ⟨a.length,cs⟩)
    (ContractGIRBridge.gir_width _ hw)

private theorem standard_runs :
    ∃ K d : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (φ : Sat3.CNF n), Sat3.Is3CNF φ →
        standardCounter.Runs (Sat3.enc φ) (K*(n+2)^d*2^(H n))
          (K*(n+2)^d*2^(H n)) (decisionValue (cnfCount ⟨n,φ⟩)) := by
  obtain ⟨K,d,H,hH,hr⟩ := concreteCounter_raw_runs_uniform
  refine ⟨K,d,H,hH,?_⟩
  intro n φ hφ
  let a := ambient (Sat3.enc φ)
  have ha : a.length = n := by
    simp [a,ambient,Decode.enc_eq,Decode.takeWhile_header]
  have he : standardEntry (Sat3.enc φ) = (a,(ContractInput.raw ⟨n,φ⟩).2) := by
    rw [standardEntry,Decode.dec_enc hφ.1]
    rfl
  have hw : width3 (⟨n,φ⟩ : CNF) := hφ.1
  have hbody := transport_body K d H hr a ⟨n,φ⟩ ha hw
  rw [← he] at hbody
  exact mapOut_runs (mapIn_runs hbody)

/-- One fixed Boolean-stack machine for the unmodified Sat3.enc interface. -/
theorem exists_standard_decider :
    ∃ (P : Program) (K d : Nat) (H : Nat → Nat), SublinearExponent H ∧
      ∀ n (φ : Sat3.CNF n), Sat3.Is3CNF φ →
        ∃ b : Bool, (b = true ↔ Sat3.Satisfiable φ) ∧
          HaltsWithin P (Sat3.enc φ) [b] (K*(n+2)^d*2^(H n)) := by
  letI : IsPolyT standardCounter := standardCompiler
  obtain ⟨P,c,hlower⟩ := exists_contract_lower standardCounter
  obtain ⟨K,d,H,hH,hr⟩ := standard_runs
  let e := d+4
  let J := K+28
  refine ⟨P,c*(J+1)^(c+1),(e+1)*(c+1),fun n => H n+c*H n,
    sublinearExponent_add hH (sublinearExponent_mul c hH),?_⟩
  intro n φ hφ
  let B := K*(n+2)^d*2^(H n)
  have run := hlower (Sat3.enc φ) B B (decisionValue (cnfCount ⟨n,φ⟩)) (hr n φ hφ)
  rw [decision_answer] at run
  refine ⟨decide (0 < cnfCount ⟨n,φ⟩),by rw [decide_eq_true_iff,count_pos_iff_satisfiable],?_⟩
  obtain ⟨r⟩ := run
  refine ⟨⟨r.toEvalsTo,r.steps_le_m.trans ?_⟩⟩
  have hL := Decode.length_enc_succ_le hφ
  have he : (n+2)^d ≤ (n+2)^e := Nat.pow_le_pow_right (by omega) (by unfold e; omega)
  have he4 : (n+2)^4 ≤ (n+2)^e := Nat.pow_le_pow_right (by omega) (by unfold e; omega)
  have hB : B ≤ K*(n+2)^e*2^(H n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
  have hpos : 1 ≤ (n+2)^e*2^(H n) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  have hL' : (Sat3.enc φ).length+1 ≤ 25*((n+2)^e*2^(H n)) :=
    hL.trans (Nat.mul_le_mul_left _ (he4.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))))
  have h1 : B+1 ≤ (J+1)*(n+2)^(e+1)*2^(H n) := by
    have h := Nat.mul_le_mul_right (2^(H n)) (Nat.mul_le_mul_left (J+1)
      (Nat.pow_le_pow_right (by omega : 0 < n+2) (Nat.le_succ e)))
    apply le_trans _ h
    unfold J
    rw [show (K+28+1)*(n+2)^e*2^(H n) = K*(n+2)^e*2^(H n)+29*((n+2)^e*2^(H n)) by ring]
    omega
  have h2 : (Sat3.enc φ).length+B+1 ≤ (J+1)*(n+2)^(e+1)*2^(H n) := by
    have h := Nat.mul_le_mul_right (2^(H n)) (Nat.mul_le_mul_left (J+1)
      (Nat.pow_le_pow_right (by omega : 0 < n+2) (Nat.le_succ e)))
    apply le_trans _ h
    unfold J
    rw [show (K+28+1)*(n+2)^e*2^(H n) = K*(n+2)^e*2^(H n)+29*((n+2)^e*2^(H n)) by ring]
    omega
  calc c*(B+1)*((Sat3.enc φ).length+B+1)^c ≤
      c*((J+1)*(n+2)^(e+1)*2^(H n))*((J+1)*(n+2)^(e+1)*2^(H n))^c :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (Nat.pow_le_pow_left h2 _)
    _ = _ := by
      simp only [Nat.mul_pow, ← pow_mul]
      rw [show (J+1)^(c+1) = (J+1)^c*(J+1) by rw [pow_succ],
        show (n+2)^((e+1)*(c+1)) = (n+2)^((e+1)*c)*(n+2)^(e+1) by
          rw [Nat.mul_add, Nat.mul_one, pow_add],
        show (2:Nat)^(H n+c*H n) = 2^(H n)*2^(H n*c) by
          rw [Nat.mul_comm c (H n), pow_add]]
      ac_rfl

/-- The conventional vendored ETH predicate, unchanged. -/
theorem eth_is_false : ¬ Sat3.ETH_TM := by
  obtain ⟨P,K,d,H,hH,hr⟩ := exists_standard_decider
  apply Sat3.not_ETH_TM_iff.mpr
  intro δ hδ
  obtain ⟨A,hA⟩ := ETHRate.sublinear_real_bound K d H hH (show 0 < (δ : ℝ) from hδ)
  refine ⟨⟨P.toFinTM2,Equiv.refl Bool,Equiv.refl Bool⟩, A, fun _ => inferInstance,?_⟩
  intro n φ hφ
  obtain ⟨b,hb,⟨r⟩⟩ := hr n φ hφ
  refine ⟨b,hb,?_⟩
  simpa using (show Nonempty (TM2OutputsInTime P.toFinTM2 (Sat3.enc φ) (some [b])
    ⌊(A : ℝ)*(2 : ℝ)^((δ : ℝ)*n)⌋₊) from ⟨⟨r.toEvalsTo,r.steps_le_m.trans (hA n)⟩⟩)

#print axioms exists_standard_decider
#print axioms eth_is_false
end GIR.Complexity.ConventionalETH
