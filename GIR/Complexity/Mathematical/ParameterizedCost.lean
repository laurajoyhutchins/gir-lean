import GIR.Complexity.Mathematical.NestedExecutionArithmetic
import GIR.Complexity.Mathematical.PhysicalServiceArithmetic

/-! Numerical cost algebra. Counts and allowances must be established by
actual execution contracts; none of these theorems constructs an Eval. -/
namespace GIR.Complexity.Mathematical.ParameterizedCost
open GIR.Complexity.NestedExecutionArithmetic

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

/-- Numeric compatibility only: reserveCounts is not a measured count. -/
def reserveCosts (R : Nat) : ServiceCosts :=
  let A := 1000*(R+3)^5
  ⟨PhysicalServiceArithmetic.foldCoefficient*(R+3)^11,6*A+8,
    PhysicalServiceArithmetic.signedCoefficient*(R+3)^8,104*A+165,
    49*R+70,9*A+8,8*A+11,10*A+3,
    2700*(R+2)^3+9*R+8*A+24,20*A+10*(R+1)+16⟩

theorem reserve_charge_sum (u : ServiceCosts) :
    serviceTotal (charges reserveCounts u) =
      u.fold+u.handoff+u.signedAdd+u.reset+u.unit+
      16*u.reload+16*u.append+16*u.restoration+u.retrieval+u.frame := by
  simp only [serviceTotal, charges, reserveCounts, ServiceCharge.cost,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.one_mul,
    Nat.add_zero]
  omega

/-- The existing stage type already supports distinct node and work bounds. -/
def StagesLE : List Stage → List Stage → Prop
  | [], [] => True
  | a::as, b::bs => (a.nodes ≤ b.nodes ∧ a.surcharge ≤ b.surcharge ∧
      a.localWork ≤ b.localWork) ∧ StagesLE as bs
  | _, _ => False

theorem nested_mono (xs ys : List Stage) (leaf leaf' : Nat)
    (hl : leaf ≤ leaf') (h : StagesLE xs ys) :
    nested xs leaf ≤ nested ys leaf' := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact hl
    | cons b bs => exact False.elim h
  | cons a as ih =>
    cases ys with
    | nil => exact False.elim h
    | cons b bs =>
      rcases h with ⟨⟨hn,hs,hw⟩,ht⟩
      simp only [nested, Stage.charge]
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) (Nat.add_le_add (ih bs ht) hs))
        (Nat.le_refl 3)) hw

/-- D must be fixed independently of input size for a fixed-degree lift. -/
theorem fixed_depth_polynomial (R K p D leaf : Nat) (ss : List Stage)
    (hR : 1 ≤ R) (hK : 1 ≤ K) (hl : leaf ≤ K*R^p)
    (h : ∀ s ∈ ss, Admitted R (K*R^p) s) (hlen : ss.length ≤ D) :
    nested ss leaf ≤ (K*8^D)*R^(p+D) := by
  have hS : 1 ≤ K*R^p := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  calc
    _ ≤ (K*R^p)*(8*R)^ss.length := nested_le R (K*R^p) leaf ss hR hS hl h
    _ ≤ (K*R^p)*(8*R)^D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hlen)
    _ = (K*8^D)*R^(p+D) := by rw [Nat.mul_pow,Nat.pow_add]; ac_rfl

/-- Pair width, two operand supports and arithmetic cost remain distinct. -/
def productCharge (A P Q T : Nat) : Nat :=
  3+(6*A+(15+(20*A+(7*A+8+T)+21)*Q+2*A+3)+7)*P

theorem product_polynomial (M A P Q T C d : Nat)
    (ha : A ≤ M) (hp : P ≤ M) (hq : Q ≤ M)
    (hd : 1 ≤ d) (ht : T ≤ C*(M+1)^d) :
    productCharge A P Q T ≤ (C+92)*(M+1)^(d+2) := by
  let Z := M+1
  have hz : 0 < Z := by dsimp [Z]; omega
  have hZ : Z ≤ Z^d := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hz hd
  have hA : A ≤ Z^d := Nat.le_trans (show A ≤ Z by dsimp [Z]; omega) hZ
  have h1 : 1 ≤ Z^d := Nat.one_le_pow _ _ hz
  have hpair : 20*A+(7*A+8+T)+21 ≤ (C+56)*Z^d := by
    rw [Nat.add_mul C 56]
    change T ≤ C*Z^d at ht
    omega
  have hrow : (20*A+(7*A+8+T)+21)*Q ≤ (C+56)*Z^(d+1) := by
    calc
      _ ≤ ((C+56)*Z^d)*Z := Nat.mul_le_mul hpair (by dsimp [Z]; omega)
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]
  have hmono : Z^d ≤ Z^(d+1) := Nat.pow_le_pow_right hz (by omega)
  have hA' := Nat.le_trans hA hmono
  have h1' := Nat.le_trans h1 hmono
  have houter : 6*A+(15+(20*A+(7*A+8+T)+21)*Q+2*A+3)+7 ≤
      (C+89)*Z^(d+1) := by
    rw [Nat.add_mul C 56] at hrow
    rw [Nat.add_mul C 89]
    omega
  have hprod : (6*A+(15+(20*A+(7*A+8+T)+21)*Q+2*A+3)+7)*P ≤
      (C+89)*Z^(d+2) := by
    calc
      _ ≤ ((C+89)*Z^(d+1))*Z := Nat.mul_le_mul houter (by dsimp [Z]; omega)
      _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_succ]
  have hfinal : 1 ≤ Z^(d+2) := Nat.one_le_pow _ _ hz
  unfold productCharge
  change _ ≤ (C+92)*Z^(d+2)
  rw [Nat.add_mul C 89] at hprod
  rw [Nat.add_mul C 92]
  omega

#print axioms reserve_charge_sum
#print axioms serviceTotal_le
#print axioms nested_mono
#print axioms fixed_depth_polynomial
#print axioms product_polynomial
end GIR.Complexity.Mathematical.ParameterizedCost
