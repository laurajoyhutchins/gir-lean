import GIR.Complexity.Machine.FactorListFold
import GIR.Complexity.Machine.CoarseFactorPrefix
import GIR.Complexity.Composition.CoarseStreamEnvelope
import GIR.Complexity.Polynomial.PrefixPolynomialStorage

/-! Discharge the actual ordered factor iterator's resource contract.
The only input premises are per-factor algebraic admission and the
common producer envelope, supplied by the scheduled mathematical
producer proof. Serialized widths are derived rather than assumed. -/
namespace GIR.Complexity.FactorListFold
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open ProgramEncoding BatchVolumeArithmetic PrefixPolynomialStorage
open CoarseSimulation

def archiveAllowance (M : Nat) : Nat :=
  1+(2*termPayload (M+2) (M+2) (M+2)+2)*(M+2)

theorem archiveAllowance_polynomial (M : Nat) :
    archiveAllowance M ≤ 1000*(M+3)^5 := by
  let X := M+2
  have h : archiveAllowance M ≤ streamBits X X X X 1 := by
    change 1+(2*termPayload X X X+2)*X ≤ _
    unfold streamBits batchPayload
    omega
  exact h.trans (CoarseStreamEnvelope.volume_le X X X X 1 X
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by dsimp [X]; omega))

theorem encode_eq (p : Poly) : encode p = encodedPoly p := by
  unfold encode encodedPoly
  rw [← ProductFactorStep.records_eq]
  rfl

/-- For every polynomial in the reserved rectangle, bound its actual
serialized length from the same independent resource dimension. -/
theorem archive_le (W D B G M : Nat) (p : Poly)
    (hk : KeysWithin (BoundedKey W D) p) (hn : (keys p).Nodup)
    (hm : coefficientMass p ≤ 2^B)
    (hd : D ≤ G) (hw : W ≤ M) (hh : upperExponent G ≤ M)
    (hb : B ≤ M) (hs : (G+1)^W ≤ M) :
    (encode p).length ≤ archiveAllowance M := by
  rw [encode_eq]
  apply (encodedPoly_length_le W D B p hk hn hm).trans
  have hlog : upperExponent D ≤ M+1 :=
    (upperExponent_le_of_le_pow D (upperExponent G)
      (hd.trans (le_two_pow_upperExponent G))).trans (by omega)
  have hsupport : (D+1)^W ≤ M :=
    (Nat.pow_le_pow_left (by omega) W).trans hs
  have hpayload : termPayload W (upperExponent D+1) (B+1) ≤
      termPayload (M+2) (M+2) (M+2) := by
    unfold termPayload coordinateFrame
    have hcoord : 2*W*(upperExponent D+1+1) ≤ 2*(M+2)*(M+2+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  unfold archiveAllowance
  exact Nat.add_le_add_left
    (Nat.mul_le_mul (by omega) (hsupport.trans (by omega))) 1

theorem fold_first_mem (fs : List Poly) (initial : Pair) :
    (fs.foldl step initial).1 = initial.1 ∨
      (fs.foldl step initial).1 ∈ fs := by
  induction fs generalizing initial with
  | nil => exact Or.inl rfl
  | cons q qs ih =>
    rcases ih (step initial q) with h | h
    · exact Or.inr (List.mem_cons.mpr (Or.inl h))
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The initial right archive is empty; the initial accumulator is the
multiplicative unit. All subsequent archives are actual earlier factors.
The separate input loading of the unit is not provided by this lemma. -/
theorem admitted_prefixes (W D b F G M : Nat) (fs : List Poly)
    (hF : fs.length ≤ F)
    (hf : ∀ p ∈ fs, KeysWithin (BoundedKey W D) p ∧
      (keys p).Nodup ∧ coefficientMass p ≤ 2^b)
    (hd : F*D ≤ G) (hm : b*F ≤ M)
    (hw : W ≤ M) (hh : upperExponent G ≤ M)
    (hs : (G+1)^W ≤ M) :
    PrefixResources W (M+1) (archiveAllowance M) fs ([],scalar W 1) := by
  intro pre q rest hsplit
  have hF' : (pre++q::rest).length ≤ F := hsplit ▸ hF
  have hf' : ∀ p ∈ pre++q::rest, KeysWithin (BoundedKey W D) p ∧
      (keys p).Nodup ∧ coefficientMass p ≤ 2^b := hsplit ▸ hf
  obtain ⟨hp,hnp,hq,hnq,hmp,hmq,hprod⟩ :=
    factor_prefix_admission W D b F pre rest q hF' hf'
  have he : (pre.foldl step ([],scalar W 1)).2 = product W pre :=
    fold_second pre ([],scalar W 1)
  have hn : pre.length+1 ≤ F := by
    simp only [List.length_append,List.length_cons] at hF'
    omega
  have hd' : pre.length*D+D ≤ G := by
    have h := (Nat.mul_le_mul_right D hn).trans hd
    simpa only [Nat.add_mul,Nat.one_mul] using h
  have hD : D ≤ G := by omega
  have hpD : pre.length*D ≤ G := by omega
  have hlog : upperExponent (pre.length*D+D) ≤ M+1 :=
    (upperExponent_le_of_le_pow _ (upperExponent G)
      (hd'.trans (le_two_pow_upperExponent G))).trans (by omega)
  have hS : (pre.length*D+D+1)^W ≤ M+1 :=
    ((Nat.pow_le_pow_left (by omega : pre.length*D+D+1 ≤ G+1) W).trans hs).trans (by omega)
  have hb : b ≤ b*F := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1 ≤ F by omega)
  have hpre : ∀ p ∈ pre, (encode p).length ≤ archiveAllowance M := by
    intro p hmem
    have h := hf' p (List.mem_append.mpr (Or.inl hmem))
    exact archive_le W D b G M p h.1 h.2.1 h.2.2 hD hw hh (hb.trans hm) hs
  have hold : (encode (pre.foldl step ([],scalar W 1)).1).length ≤ archiveAllowance M := by
    rcases fold_first_mem pre ([],scalar W 1) with h | h
    · rw [h]
      change 1 ≤ archiveAllowance M
      unfold archiveAllowance
      omega
    · exact hpre _ h
  refine ⟨pre.length*D,D,b*F,?_,?_,hq,hnq,?_,hmq,?_,by omega,hlog,by omega,hS,hold,?_,?_⟩
  · rw [he]; exact hp
  · rw [he]; exact hnp
  · rw [he]; exact hmp
  · rw [he]; exact hprod
  · rw [he]
    exact archive_le W (pre.length*D) (b*F) G M _ hp hnp hmp hpD hw hh hm hs
  · exact archive_le W D (b*F) G M q hq hnq hmq hD hw hh hm hs

/-- Entire fixed factor iteration with no arbitrary per-prefix cost
premise. Starts from the actual serialized factor list and unit state. -/
theorem admitted_command_eval (W D b F G M : Nat) (fs : List Poly)
    (base : Data) (hbase : relation base ([],scalar W 1))
    (hF : fs.length ≤ F)
    (hf : ∀ p ∈ fs, KeysWithin (BoundedKey W D) p ∧
      (keys p).Nodup ∧ coefficientMass p ≤ 2^b)
    (hd : F*D ≤ G) (hm : b*F ≤ M)
    (hw : W ≤ M) (hh : upperExponent G ≤ M)
    (hs : (G+1)^W ≤ M) (v pr f : Bool) :
    ∃ t next, t ≤ 3+(6*archiveAllowance M+allowance (archiveAllowance M) (M+1)+7)*F ∧
      relation next (fs.foldl step ([],scalar W 1)) ∧
      StructuredCalls.Eval command t
        (RecordPrograms.state ports base v pr f (encodeRecords (fs.map encode)) [])
        (RecordPrograms.state ports next false true false [] []) ∧
      next.stacks 0 = encode (product W fs) := by
  have hpre := admitted_prefixes W D b F G M fs hF hf hd hm hw hh hs
  have hwidth : ∀ q ∈ fs, (encode q).length ≤ archiveAllowance M := by
    intro q hq
    have hlen : 1 ≤ F := by
      have hpos : 0 < fs.length := List.length_pos_of_mem hq
      omega
    have hD : D ≤ G := by
      have h := (Nat.mul_le_mul_right D hlen).trans hd
      simpa only [Nat.one_mul] using h
    have hb : b ≤ M := by
      have h := (Nat.mul_le_mul_left b hlen).trans hm
      simpa only [Nat.mul_one] using h
    have h := hf q hq
    exact archive_le W D b G M q h.1 h.2.1 h.2.2 hD hw hh hb hs
  obtain ⟨t,next,ht,hn,he,hout⟩ :=
    command_eval W (M+1) (archiveAllowance M) fs ([],scalar W 1) base hbase hpre hwidth v pr f
  exact ⟨t,next,ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hF) 3),hn,he,hout⟩

#print axioms archiveAllowance_polynomial
#print axioms archive_le
#print axioms admitted_prefixes
#print axioms admitted_command_eval
end GIR.Complexity.FactorListFold
