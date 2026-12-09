import Lean

/-! A common polynomial for the currently exposed physical service
allowances. This is scalar arithmetic over the published component
bounds, not a claim that every remaining service has been implemented.
In particular A bounds live word lengths, not final output size alone. -/
namespace GIR.Complexity.Mathematical.PhysicalServiceArithmetic

def foldCoefficient : Nat := 17025+30000*31^5
def signedCoefficient : Nat := 8000+11000*31^4

/-- Separate invocation multiplicity from the maximum cost per invocation. -/
structure ServiceCharge where
  calls : Nat
  unitCost : Nat

def ServiceCharge.cost (s : ServiceCharge) : Nat := s.calls*s.unitCost

def serviceTotal (ss : List ServiceCharge) : Nat := (ss.map ServiceCharge.cost).sum

theorem serviceTotal_le (ss : List ServiceCharge) (R : Nat)
    (h : ∀ s ∈ ss, s.unitCost ≤ R) :
    serviceTotal ss ≤ (ss.map ServiceCharge.calls).sum*R := by
  induction ss with
  | nil => simp [serviceTotal]
  | cons s ss ih =>
    have hs := Nat.mul_le_mul_left s.calls (h s (by simp))
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [serviceTotal, List.map_cons, List.sum_cons, Nat.add_mul] at ht ⊢
    exact Nat.add_le_add hs ht

/-- Preserve each service's own bound. The three lifecycle counts need
not be equal, and framing and other local work have independent costs. -/
structure ServiceCounts where
  folds : Nat
  handoffs : Nat
  signedAdds : Nat
  resets : Nat
  units : Nat
  reloads : Nat
  appends : Nat
  restorations : Nat
  retrievals : Nat
  frames : Nat

structure ServiceCosts where
  fold : Nat
  handoff : Nat
  signedAdd : Nat
  reset : Nat
  unit : Nat
  reload : Nat
  append : Nat
  restoration : Nat
  retrieval : Nat
  frame : Nat

def charges (c : ServiceCounts) (u : ServiceCosts) : List ServiceCharge :=
  [⟨c.folds,u.fold⟩,⟨c.handoffs,u.handoff⟩,⟨c.signedAdds,u.signedAdd⟩,
   ⟨c.resets,u.reset⟩,⟨c.units,u.unit⟩,⟨c.reloads,u.reload⟩,
   ⟨c.appends,u.append⟩,⟨c.restorations,u.restoration⟩,
   ⟨c.retrievals,u.retrieval⟩,⟨c.frames,u.frame⟩]

def reserveCounts : ServiceCounts := ⟨1,1,1,1,1,16,16,16,1,1⟩

/-- Complete escaped factor-list archive: at most R records of at most A
bits each, plus the terminator. This is not a bound on a whole batch stream. -/
def factorArchiveVolume (A R : Nat) : Nat := 1+(2*A+2)*R

/-- The numerical reserve uses a full factor-list restoration charge.
reserveCounts is not a measured count. -/
def reserveCosts (R : Nat) : ServiceCosts :=
  let A := 1000*(R+3)^5
  ⟨PhysicalServiceArithmetic.foldCoefficient*(R+3)^11,6*A+8,
    PhysicalServiceArithmetic.signedCoefficient*(R+3)^8,104*A+165,
    49*R+70,9*A+8,8*A+11,10*factorArchiveVolume A R+3,
    2700*(R+2)^3+9*R+8*A+24,20*A+10*(R+1)+16⟩

/-- A mixed-radix readmission clears three old cursor words, then copies
one new archive. It uses two reload reserves, not one; invocation counts
remain an obligation of the actual enclosing stage. -/
theorem choiceReadmission_le (R oldRemaining oldBudget oldPath radixLength : Nat)
    (hr : oldRemaining ≤ 1000*(R+3)^5) (hb : oldBudget ≤ 1000*(R+3)^5)
    (hp : oldPath ≤ 1000*(R+3)^5) (hn : radixLength ≤ 1000*(R+3)^5) :
    2*(oldRemaining+oldBudget+oldPath)+9+(7*radixLength+5) ≤
      2*(reserveCosts R).reload := by
  change _ ≤ 2*(9*(1000*(R+3)^5)+8)
  omega

#print axioms choiceReadmission_le

theorem reserve_charge_sum (u : ServiceCosts) :
    serviceTotal (charges reserveCounts u) =
      u.fold+u.handoff+u.signedAdd+u.reset+u.unit+
      16*u.reload+16*u.append+16*u.restoration+u.retrieval+u.frame := by
  simp only [serviceTotal, charges, reserveCounts, ServiceCharge.cost,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.one_mul,
    Nat.add_zero]
  omega

/-- Conservative numerical specialization; reserve counts are not measured. -/
def allowance (R : Nat) : Nat :=
  serviceTotal (charges reserveCounts (reserveCosts R))

def coefficient : Nat :=
  (foldCoefficient+signedCoefficient+1000000)*4^11

theorem allowance_le (R : Nat) (hR : 1 ≤ R) :
    allowance R ≤ coefficient*R^11 := by
  let X := R+3
  let A := 1000*X^5
  have hx : 0 < X := by dsimp [X]; omega
  have h1 : 1 ≤ X^11 := Nat.one_le_pow _ _ hx
  have h5 : X^5 ≤ X^11 := Nat.pow_le_pow_right hx (by decide)
  have h8 : X^8 ≤ X^11 := Nat.pow_le_pow_right hx (by decide)
  have h3 : (R+2)^3 ≤ X^11 :=
    Nat.le_trans (Nat.pow_le_pow_left (show R+2 ≤ X by dsimp [X]; omega) 3)
      (Nat.pow_le_pow_right hx (by decide))
  have hR' : R ≤ X^11 := by
    have h : X ≤ X^11 := by
      simpa only [Nat.pow_one] using
        (Nat.pow_le_pow_right hx (show 1 ≤ 11 by decide))
    exact Nat.le_trans (show R ≤ X by dsimp [X]; omega) h
  have ha : A ≤ 1000*X^11 := Nat.mul_le_mul_left 1000 h5
  have hAR : A*R ≤ 1000*X^11 := by
    calc
      _ ≤ A*X := Nat.mul_le_mul_left A (by dsimp [X]; omega)
      _ = 1000*X^6 := by dsimp only [A]; rw [Nat.pow_succ X 5, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide))
  have hvol : (2*A+2)*R ≤ 2002*X^11 := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hs := Nat.mul_le_mul_left signedCoefficient h8
  have hm : allowance R ≤
      (foldCoefficient+signedCoefficient+1000000)*X^11 := by
    rw [allowance, reserve_charge_sum]
    simp only [reserveCosts,factorArchiveVolume]
    change foldCoefficient*X^11+(6*A+8)+signedCoefficient*X^8+
      (104*A+165)+(49*R+70)+16*(9*A+8)+16*(8*A+11)+
      16*(10*(1+(2*A+2)*R)+3)+(2700*(R+2)^3+9*R+8*A+24)+
      (20*A+10*(R+1)+16) ≤ _
    rw [Nat.add_mul (foldCoefficient+signedCoefficient) 1000000, Nat.add_mul foldCoefficient signedCoefficient]
    omega
  have hX : X ≤ 4*R := by dsimp [X]; omega
  calc
    _ ≤ (foldCoefficient+signedCoefficient+1000000)*X^11 := hm
    _ ≤ (foldCoefficient+signedCoefficient+1000000)*(4*R)^11 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX 11)
    _ = coefficient*R^11 := by
      rw [Nat.mul_pow,← Nat.mul_assoc]
      rfl

theorem coefficient_pos : 1 ≤ coefficient := by decide

#print axioms serviceTotal_le
#print axioms reserve_charge_sum
#print axioms allowance_le
#print axioms coefficient_pos
end GIR.Complexity.Mathematical.PhysicalServiceArithmetic
