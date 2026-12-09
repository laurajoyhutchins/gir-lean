import GIR.Complexity.Mathematical.ParameterizedCost
namespace GIR.Complexity.Mathematical.ParameterizedCost

/-- A row preserves its actual archive length and the number of right records. -/
def rowCharge (M A R T : Nat) : Nat :=
  8+7*(1+(2*M+2)*R)+(6*M+(7*A+8+T)+7)*R

theorem row_polynomial (M A R T C d : Nat)
    (ha : A ≤ M) (hr : R ≤ M) (hd : 1 ≤ d)
    (ht : T ≤ C*(M+1)^d) :
    rowCharge M A R T ≤ (C+64)*(M+1)^(d+1) := by
  let Z := M+1
  have hz : 0 < Z := by dsimp [Z]; omega
  have hM : M ≤ Z := by dsimp [Z]; omega
  have hR := Nat.le_trans hr hM
  have hA := Nat.le_trans ha hM
  have hZ : Z ≤ Z^d := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hz hd
  have hMd := Nat.le_trans hM hZ
  have hAd := Nat.le_trans hA hZ
  have h1 : 1 ≤ Z^d := Nat.one_le_pow _ _ hz
  have hp : 6*M+(7*A+8+T)+7 ≤ (C+28)*Z^d := by
    rw [Nat.add_mul C 28]
    change T ≤ C*Z^d at ht
    omega
  have hloop : (6*M+(7*A+8+T)+7)*R ≤ (C+28)*Z^(d+1) := by
    calc
      _ ≤ ((C+28)*Z^d)*Z := Nat.mul_le_mul hp hR
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]
  have htwo : Z^2 ≤ Z^(d+1) := Nat.pow_le_pow_right hz (by omega)
  have harc : (2*M+2)*R ≤ 2*Z^2 := by
    calc
      _ ≤ (2*Z)*Z := Nat.mul_le_mul (by dsimp [Z]; omega) hR
      _ = _ := by rw [Nat.pow_two,Nat.mul_assoc]
  have harc' := Nat.le_trans harc (Nat.mul_le_mul_left 2 htwo)
  have h1' : 1 ≤ Z^(d+1) := Nat.one_le_pow _ _ hz
  unfold rowCharge
  change _ ≤ (C+64)*Z^(d+1)
  rw [Nat.add_mul C 28] at hloop
  rw [Nat.add_mul C 64]
  omega

/-- Signed accumulation separates archive length from live term resources. -/
def signedCharge (A W L Q T : Nat) : Nat :=
  8*A+9+(29*W+36+(15+(20*L+(7*L+8+T)+21)*Q+2*L+3))

theorem signed_polynomial (X A W L Q T C d : Nat)
    (hw : W ≤ X) (hl : L ≤ X) (hq : Q ≤ X)
    (hd : 1 ≤ d) (ht : T ≤ C*(X+1)^d) :
    signedCharge A W L Q T ≤ 8*A+(C+150)*(X+1)^(d+1) := by
  let Z := X+1
  have hz : 0 < Z := by dsimp [Z]; omega
  have hX : X ≤ Z := by dsimp [Z]; omega
  have hQ := Nat.le_trans hq hX
  have hZ : Z ≤ Z^d := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hz hd
  have hL := Nat.le_trans (Nat.le_trans hl hX) hZ
  have hW := Nat.le_trans (Nat.le_trans hw hX) hZ
  have h1 : 1 ≤ Z^d := Nat.one_le_pow _ _ hz
  have hp : 20*L+(7*L+8+T)+21 ≤ (C+56)*Z^d := by
    rw [Nat.add_mul C 56]
    change T ≤ C*Z^d at ht
    omega
  have hloop : (20*L+(7*L+8+T)+21)*Q ≤ (C+56)*Z^(d+1) := by
    calc
      _ ≤ ((C+56)*Z^d)*Z := Nat.mul_le_mul hp hQ
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]
  have hm : Z^d ≤ Z^(d+1) := Nat.pow_le_pow_right hz (by omega)
  have hL' := Nat.le_trans hL hm
  have hW' := Nat.le_trans hW hm
  have h1' := Nat.le_trans h1 hm
  unfold signedCharge
  change _ ≤ 8*A+(C+150)*Z^(d+1)
  rw [Nat.add_mul C 56] at hloop
  rw [Nat.add_mul C 150]
  omega

/-- Exact equality to the former numerical reserve; not a measured count. -/
theorem reserve_eq (R : Nat) :
    serviceTotal (charges reserveCounts (reserveCosts R)) =
      PhysicalServiceArithmetic.allowance R := by
  rw [reserve_charge_sum]
  simp only [reserveCosts, PhysicalServiceArithmetic.allowance]
  ac_rfl

#print axioms row_polynomial
#print axioms signed_polynomial
#print axioms reserve_eq
end GIR.Complexity.Mathematical.ParameterizedCost
