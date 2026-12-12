import GIRCSLib.Input
import GIR.Complexity.Asymptotics.ETHRate
import CslibFrontier.Computability.Machines.Turing.TM2.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-! Independent interoperability theorem. Only the general TM2 simulation
and definitions of complexity classes are imported; no existing CSLib
ETH refutation, native counting endpoint, or counting algorithm is used. -/
namespace GIR.CSLibBridge

open Cslib.Logic.PL Cslib.Complexity Turing Turing.MultiTapeTM
open GIR.Complexity GIR.Complexity.ETHCorollary
open ComputableInPolyTime
open scoped NNReal

noncomputable def answer (φ : Formula) : Bool := @decide (φ ∈ ThreeSAT) (Classical.propDecidable _)

theorem answer_spec (φ : Formula) : φ ∈ ThreeSAT ↔ answer φ = true := by
  simp [answer]

/-- Charge the polynomial front end and the polynomial-time TM2 simulator
before absorbing the exponent. Time and space witnesses are selected
once, before the positive real rate is chosen. -/
theorem exists_native_decider :
    ∃ (t : Formula → Nat) (K e : Nat) (H : Nat → Nat),
      SublinearExponent H ∧
      ComputableInTimeAndSpace answer encCNF encBool t t ∧
      ∀ φ, t φ ≤ K*((encCNF φ).length+1)^e*2^(H φ.numVars) := by
  classical
  obtain ⟨P,K,d,H,hH,hr⟩ := exists_decider_sublinear
  let tm := P.toFinTM2
  letI : ∀ k, Finite (tm.Γ k) := fun _ => inferInstanceAs (Finite Bool)
  let T (φ : Formula) := K*(φ.numVars+(wire φ).length+3)^d*2^(H φ.numVars)
  have hin : ComputableInPolyTime wire encCNF (encList (encFinite Bool)) :=
    reencodeList wire_poly (of_finite id)
  have hout : ComputableInPolyTime (fun w : List Bool => w.map id)
      (encList (encFinite Bool)) encBits := by
    have hi : ComputableInPolyTime (id : Bool → Bool) (encFinite Bool) encBool := of_finite id
    polytime
  obtain ⟨c,j,hc⟩ := TM2.computableInTimeAndSpace_of_outputsInTime tm
    (inp := wire) (read := fun w : List Bool => w.map id)
    (f := answer) hin hout T (fun φ => by
      obtain ⟨b,hb,hrun⟩ := hr (frozen φ) (frozen_width φ)
      have hb' : b = answer φ := by
        have h : b = true ↔ answer φ = true :=
          hb.trans ((satisfiable_frozen φ).trans (answer_spec φ))
        cases b <;> cases ha : answer φ <;> simp_all
      subst b
      refine ⟨[answer φ],by simp,?_⟩
      simpa only [T,frozen_n,wire_exact] using hrun)
  obtain ⟨A,a,hA⟩ := (polyBounded_length wire_poly).exists_le
  let t (φ : Formula) := c*(T φ+(encCNF φ).length+1)^j
  let C := A+4
  let E := (a+1)*d+1
  refine ⟨t,c*(K*C^d+1)^j,E*j,fun n => j*H n,
    sublinearExponent_mul j hH,hc,?_⟩
  intro φ
  let L := (encCNF φ).length
  let n := φ.numVars
  have hn : n ≤ L := φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
  have hw : (wire φ).length ≤ A*(L+1)^a :=
    (length_le_length_encList encBool (wire φ)).trans (hA φ)
  have hL : 1 ≤ L+1 := by omega
  have hp : (L+1)^a ≤ (L+1)^(a+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hL' : L+1 ≤ (L+1)^(a+1) := Nat.le_self_pow (by omega) _
  have hsum : n+(wire φ).length+3 ≤ C*(L+1)^(a+1) := by
    have h₁ := Nat.mul_le_mul_left A hp
    have h₂ := Nat.mul_le_mul_left 4 hL'
    dsimp [C]
    rw [Nat.add_mul]
    omega
  let X := (L+1)^E*2^(H n)
  have hT : T φ ≤ K*C^d*X := by
    change K*(n+(wire φ).length+3)^d*2^(H n) ≤ _
    calc
      _ ≤ K*(C*(L+1)^(a+1))^d*2^(H n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum _))
      _ = K*C^d*((L+1)^((a+1)*d)*2^(H n)) := by
        rw [Nat.mul_pow,← pow_mul]; ac_rfl
      _ ≤ K*C^d*X := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega)
  have hLX : L+1 ≤ X := by
    exact (Nat.le_self_pow (by dsimp [E]; omega) _).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have ht : T φ+L+1 ≤ (K*C^d+1)*X := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  change c*(T φ+L+1)^j ≤ c*(K*C^d+1)^j*(L+1)^(E*j)*2^(j*H n)
  calc
    _ ≤ c*((K*C^d+1)*X)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ = _ := by
      dsimp [X]
      rw [Nat.mul_pow,Nat.mul_pow,← pow_mul,← pow_mul,Nat.mul_comm (H n) j]
      ac_rfl

/-- CSLib's subexponential class, on its own encoded instances and
distinct-variable parameter. No redefinition of ETH. -/
theorem threeSAT_subexponential :
    DecidableInSubexpTime ThreeSAT encCNF CNF.numVars := by
  obtain ⟨t,K,e,H,hH,hcomp,ht⟩ := exists_native_decider
  intro δ hδ
  obtain ⟨A,hA⟩ := ETHRate.sublinear_real_bound 1 0 H hH hδ
  refine ⟨e,K*A,t,t,fun φ => ?_,decidableInTimeAndSpace_iff.mpr ⟨answer,hcomp,answer_spec⟩⟩
  have he : (2 : ℝ)^(H φ.numVars) ≤ (A : ℝ)*(2 : ℝ)^(δ*φ.numVars) := by
    have hn : 2^(H φ.numVars) ≤ ⌊(A : ℝ)*(2 : ℝ)^(δ*φ.numVars)⌋₊ := by
      simpa using hA φ.numVars
    exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
  have ht' : (t φ : ℝ) ≤ (K : ℝ)*((encCNF φ).length+1)^e*(2 : ℝ)^(H φ.numVars) := by
    exact_mod_cast ht φ
  calc
    _ ≤ (K : ℝ)*((encCNF φ).length+1)^e*(2 : ℝ)^(H φ.numVars) := ht'
    _ ≤ (K : ℝ)*((encCNF φ).length+1)^e*((A : ℝ)*(2 : ℝ)^(δ*φ.numVars)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ ((K*A : Nat) : ℝ)*((2 : ℝ)^(δ*φ.numVars)*((encCNF φ).length+1)^e)+(K*A : Nat) := by
      push_cast
      nlinarith [show 0 ≤ (K : ℝ)*A by positivity]

end GIR.CSLibBridge

namespace GIR

theorem eth_is_false_cslib : ¬ Cslib.Complexity.ETH :=
  fun h => h CSLibBridge.threeSAT_subexponential

#print axioms CSLibBridge.exists_native_decider
#print axioms eth_is_false_cslib
end GIR
