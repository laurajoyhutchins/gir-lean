import GIR.Complexity.Composition.ETHCorollary
import GIR.Complexity.Composition.ETHInput
import GIR.Complexity.Asymptotics.ETHRate

/-! Same geographic counter, independently specified conventional SAT encoding.
The decoder is part of the certified initialization, and the output is one bit. -/
namespace GIR.Complexity.ConventionalETH
open Groundwork Stepped GIR.Contract.V1
open PolyTDFS PolyTContractCounter PolyTUniformHost ConstructiveHost
open ETHCorollary
open scoped NNReal
open Turing

def standardEntry (w : Word) : PolyTDFS.Input := (ambient w,(Decode.dec w).2)
section NumberedDecoder
open NumberedPolyTWitness

private theorem dropWhile_id_eq_drop (w : Word) :
    w.dropWhile id = w.drop (w.takeWhile id).length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [List.takeWhile, List.dropWhile, ih]

private theorem ofWord_eq_bval (w : Word) : Groundwork.ofWord w = PolyT.bval w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [Groundwork.ofWord, PolyT.bval_cons, ih, Nat.add_comm]

private def width_numbered : NumberedPolyTWitness Decode.width := by
  unfold Decode.width
  exact ite' (decide_eq id' (const 0)) (const 1) (size' (mul (const 2) id'))

private def slot_numbered : NumberedPolyTWitness Decode.slotDec := by
  unfold Decode.slotDec
  exact ite' (decide_eq id' (const 0)) (const none)
    (some' (prodMk (div (pred id') (const 2))
      (decide_eq (mod (pred id') (const 2)) (const 1))))

private def block_numbered :
    NumberedPolyTWitness (fun p : Nat × Nat × Word => Groundwork.block p.1 p.2.1 p.2.2) := by
  unfold Groundwork.block
  exact take (fst id') (drop (mul (fst (snd id')) (fst id')) (snd (snd id')))

private def ofWord_numbered : NumberedPolyTWitness Groundwork.ofWord :=
  (bval' (id' : NumberedPolyTWitness (fun w : Word => w))).congr
    (fun w => (ofWord_eq_bval w).symm)

private def clause_numbered :
    NumberedPolyTWitness (fun p : Nat × Word => Decode.clauseDec p.1 p.2) := by
  unfold Decode.clauseDec
  exact filterMap (comp slot_numbered (comp ofWord_numbered
    (comp block_numbered (prodMk (fst (fst id')) (prodMk (snd id') (snd (fst id')))))))
    (const ([0,1,2] : List Nat))

private def body_numbered :
    NumberedPolyTWitness (fun w : Word => (w.dropWhile id).tail) := by
  have h : ∀ w : Word, (w.drop (w.takeWhile id).length).tail = (w.dropWhile id).tail :=
    fun w => congrArg List.tail (dropWhile_id_eq_drop w).symm
  exact (tail (drop (length (takeWhile (snd id') id')) id')).congr h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def standardEntry_numbered : NumberedPolyTWitness standardEntry := by
  let n : NumberedPolyTWitness (fun w : Word => (w.takeWhile id).length) :=
    length (takeWhile (snd id') id')
  let width := comp width_numbered n
  let blockWidth := mul (const 3) width
  let count := div (length body_numbered) blockWidth
  let indices := take count (range (unary_of_length body_numbered))
  let clause : NumberedPolyTWitness (fun p : Word × Nat =>
      Decode.clauseDec (Decode.width (p.1.takeWhile id).length)
        (Groundwork.block (3 * Decode.width (p.1.takeWhile id).length) p.2 (p.1.dropWhile id).tail)) :=
    comp clause_numbered (prodMk (comp width (fst id'))
      (comp block_numbered (prodMk (comp blockWidth (fst id'))
        (prodMk (snd id') (comp body_numbered (fst id'))))))
  exact prodMk ambient_numbered (map clause indices)

end NumberedDecoder

def standardCounter : Stepped Word Nat :=
  (sparsifiedCounter.mapIn standardEntry).mapOut decisionValue

def standardNumbered : NumberedStepped standardCounter :=
  ((PolyTDFS.concreteCounter_numbered concreteLeafNumbered).mapIn standardEntry_numbered).mapOut
    decisionValue_numbered

private theorem transport_body (K d : Nat) (H G : Nat → Nat)
    (hr : ∀ (a : List Unit) (F : OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.RawCNF a.length),
      (∀ C ∈ F, C.length ≤ 3) →
        sparsifiedCounter.Runs (a,GIR.SAT.Sparsification.toGIR F)
          (K*(a.length+2)^d*2^(H a.length)) (K*(a.length+2)^d*2^(G a.length))
          (OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.rawCount F))
    (a : List Unit) (F : CNF) (ha : a.length = F.n) (hw : width3 F) :
    sparsifiedCounter.Runs (a,(ContractInput.raw F).2)
      (K*(F.n+2)^d*2^(H F.n)) (K*(F.n+2)^d*2^(G F.n)) (cnfCount F) := by
  rcases F with ⟨n,cs⟩
  change a.length = n at ha
  subst n
  rw [← ContractGIRBridge.input_eq, ← ContractGIRBridge.count_eq]
  exact hr a (ContractGIRBridge.girInput ⟨a.length,cs⟩)
    (ContractGIRBridge.gir_width _ hw)

private theorem standard_runs :
    ∃ K d : Nat, ∃ H G : Nat → Nat, SublinearExponent H ∧ SublinearExponent G ∧
      ∀ n (φ : Sat3.CNF n), Sat3.Is3CNF φ →
        standardCounter.Runs (Sat3.enc φ) (K*(n+2)^d*2^(H n))
          (K*(n+2)^d*2^(G n)) (decisionValue (cnfCount ⟨n,φ⟩)) := by
  obtain ⟨K,d,H,G,hH,hG,hr⟩ := sparsifiedCounter_exact_subexponential_on_rawCNF
  refine ⟨K,d,H,G,hH,hG,?_⟩
  intro n φ hφ
  let a := ambient (Sat3.enc φ)
  have ha : a.length = n := by
    simp [a,ambient,Decode.enc_eq]
  have he : standardEntry (Sat3.enc φ) = (a,(ContractInput.raw ⟨n,φ⟩).2) := by
    rw [standardEntry,Decode.dec_enc hφ.1]
    rfl
  have hw : width3 (⟨n,φ⟩ : CNF) := hφ.1
  have hbody := transport_body K d H G hr a ⟨n,φ⟩ ha hw
  rw [← he] at hbody
  exact mapOut_runs (mapIn_runs hbody)

/-- Reorient the input before the certified decoder. In particular, the
single-tape simulator can consume a raw word in its ordinary left-to-right
order although its input stack is stored bottom-first. -/
def orientedCounter (f : Word → Word) : Stepped Word Nat := standardCounter.mapIn f

/-- The same standard counter with a certified, length-preserving input
involution. Its decoding cost is included in the compiler bound. -/
theorem exists_standard_decider_oriented (f : Word → Word) (hf : NumberedPolyTWitness f)
    (hinv : ∀ w, f (f w) = w) (hlen : ∀ w, (f w).length = w.length) :
    ∃ (P : Program) (K d : Nat) (H : Nat → Nat), SublinearExponent H ∧
      ∀ n (φ : Sat3.CNF n), Sat3.Is3CNF φ →
        ∃ b : Bool, (b = true ↔ Sat3.Satisfiable φ) ∧
          HaltsWithin P (f (Sat3.enc φ)) [b] (K*(n+2)^d*2^(H n)) := by
  obtain ⟨P,A,c,hlower⟩ := exists_compiled_program_with_polynomial_overhead (standardNumbered.mapIn hf)
  obtain ⟨K,d,H,G,hH,hG,hr⟩ := standard_runs
  let D := (d+1)*(c+1)
  refine ⟨P,A*(K+1)^(c+1)*27^D,4*D,fun n => H n+c*G n,
    sublinearExponent_add hH (sublinearExponent_mul c hG),?_⟩
  intro n φ hφ
  let L := (Sat3.enc φ).length
  let B := K*(n+2)^d*2^(H n)
  let S := K*(n+2)^d*2^(G n)
  have hr' : standardCounter.Runs (f (f (Sat3.enc φ))) B S
      (decisionValue (cnfCount ⟨n,φ⟩)) := by
    rw [hinv]
    exact hr n φ hφ
  have hrun : (orientedCounter f).Runs (f (Sat3.enc φ)) B S
      (decisionValue (cnfCount ⟨n,φ⟩)) := mapIn_runs hr'
  have run := hlower (f (Sat3.enc φ)) B S (decisionValue (cnfCount ⟨n,φ⟩)) hrun
  rw [decision_answer, hlen] at run
  refine ⟨decide (0 < cnfCount ⟨n,φ⟩),by rw [decide_eq_true_iff,count_pos_iff_satisfiable],?_⟩
  obtain ⟨r⟩ := run
  refine ⟨⟨r.toEvalsTo,r.steps_le_m.trans ?_⟩⟩
  have hB : B ≤ K*(n+L+3)^d*2^(H n) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hS : S ≤ K*(n+L+3)^d*2^(G n) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hb := host_cost_le K d A c n L B S (H n) (G n) hB hS
  have hL : L+1 ≤ 25*(n+2)^4 := Decode.length_enc_succ_le hφ
  have hn : n+2 ≤ (n+2)^4 := Nat.le_self_pow (by decide) _
  have hX : n+L+3 ≤ 27*(n+2)^4 := by omega
  have hpow : (n+L+3)^D ≤ 27^D*(n+2)^(4*D) := by
    calc
      _ ≤ (27*(n+2)^4)^D := Nat.pow_le_pow_left hX _
      _ = _ := by rw [Nat.mul_pow, ← pow_mul]
  refine hb.trans ?_
  change A*(K+1)^(c+1)*(n+L+3)^D*2^(H n+c*G n) ≤
    A*(K+1)^(c+1)*27^D*(n+2)^(4*D)*2^(H n+c*G n)
  calc
    _ ≤ A*(K+1)^(c+1)*(27^D*(n+2)^(4*D))*2^(H n+c*G n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = _ := by ring

/-- One fixed Boolean-stack machine for the unmodified Sat3.enc interface. -/
theorem exists_standard_decider :
    ∃ (P : Program) (K d : Nat) (H : Nat → Nat), SublinearExponent H ∧
      ∀ n (φ : Sat3.CNF n), Sat3.Is3CNF φ →
        ∃ b : Bool, (b = true ↔ Sat3.Satisfiable φ) ∧
          HaltsWithin P (Sat3.enc φ) [b] (K*(n+2)^d*2^(H n)) :=
  exists_standard_decider_oriented id NumberedPolyTWitness.id' (fun _ => rfl) (fun _ => rfl)

/-- The orientation needed by the physical single-tape encoding. -/
theorem exists_reversed_standard_decider :
    ∃ (P : Program) (K d : Nat) (H : Nat → Nat), SublinearExponent H ∧
      ∀ n (φ : Sat3.CNF n), Sat3.Is3CNF φ →
        ∃ b : Bool, (b = true ↔ Sat3.Satisfiable φ) ∧
          HaltsWithin P (Sat3.enc φ).reverse [b] (K*(n+2)^d*2^(H n)) :=
  exists_standard_decider_oriented List.reverse (NumberedPolyTWitness.reverse NumberedPolyTWitness.id')
    List.reverse_reverse (fun _ => List.length_reverse)

#print axioms exists_standard_decider_oriented
#print axioms exists_reversed_standard_decider

/-- The conventional vendored ETH predicate, unchanged. -/
theorem eth_is_false : ¬ Sat3.ETH_TM := by
  obtain ⟨P,K,d,H,hH,hr⟩ := exists_standard_decider
  apply Sat3.not_ETH_TM_iff.mpr
  intro δ hδ
  obtain ⟨A,hA⟩ := ETHRate.sublinear_real_bound K d H hH (show 0 < (δ : ℝ) from hδ)
  refine ⟨⟨P.toFinTM2,Equiv.refl Bool,Equiv.refl Bool⟩, A, fun _ => inferInstanceAs (Finite Bool),?_⟩
  intro n φ hφ
  obtain ⟨b,hb,⟨r⟩⟩ := hr n φ hφ
  refine ⟨b,hb,?_⟩
  change Nonempty (TM2OutputsInTime P.toFinTM2 ((Sat3.enc φ).map id) (some ([b].map id))
    ⌊(A : ℝ)*(2 : ℝ)^((δ : ℝ)*n)⌋₊)
  let Q (i o : List Bool) : Prop :=
    Nonempty (TM2OutputsInTime P.toFinTM2 i (some o) ⌊(A : ℝ)*(2 : ℝ)^((δ : ℝ)*n)⌋₊)
  have h : Q (Sat3.enc φ) [b] := ⟨⟨r.toEvalsTo,r.steps_le_m.trans (hA n)⟩⟩
  have hi : (Sat3.enc φ).map (id : Bool → Bool) = Sat3.enc φ := List.map_id _
  have ho : ([b] : List Bool).map (id : Bool → Bool) = [b] := List.map_id _
  exact (congrArg₂ Q hi ho).mpr h

#print axioms exists_standard_decider
#print axioms eth_is_false
end GIR.Complexity.ConventionalETH
