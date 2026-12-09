import Lean

/-! A tiny arithmetic language for deriving a power majorant from a
finite positive expression. The syntax is proof-only: the actual GIR
algorithm does not evaluate this expression tree. -/
namespace GIR.Complexity.Mathematical

inductive BudgetExpr where
  | atom (value : Nat)
  | add (left right : BudgetExpr)
  | mul (left right : BudgetExpr)
  | pow (base : BudgetExpr) (exponent : Nat)

namespace BudgetExpr

def eval : BudgetExpr → Nat
  | atom a => a
  | add a b => eval a + eval b
  | mul a b => eval a * eval b
  | pow a k => eval a ^ k

def degree : BudgetExpr → Nat
  | atom _ => 1
  | add a b => degree a + degree b + 1
  | mul a b => degree a + degree b
  | pow a k => degree a * k

def Bounded (Z : Nat) : BudgetExpr → Prop
  | atom a => a ≤ Z
  | add a b | mul a b => Bounded Z a ∧ Bounded Z b
  | pow a _ => Bounded Z a

/-- No cost assumptions: only a finite arithmetic inequality. -/
theorem eval_le_power (Z : Nat) (hZ : 2 ≤ Z) (e : BudgetExpr)
    (h : Bounded Z e) : eval e ≤ Z^degree e := by
  have hz : 0 < Z := by omega
  induction e with
  | atom a => simpa [eval,degree,Bounded] using h
  | add a b ia ib =>
    have ha := ia h.1
    have hb := ib h.2
    have ha' := Nat.le_trans ha (Nat.pow_le_pow_right hz (show degree a ≤ degree a+degree b by omega))
    have hb' := Nat.le_trans hb (Nat.pow_le_pow_right hz (show degree b ≤ degree a+degree b by omega))
    change eval a+eval b ≤ Z^(degree a+degree b+1)
    rw [Nat.pow_succ]
    calc
      _ ≤ Z^(degree a+degree b)+Z^(degree a+degree b) := Nat.add_le_add ha' hb'
      _ = Z^(degree a+degree b)*2 := by rw [Nat.mul_two]
      _ ≤ _ := Nat.mul_le_mul_left _ hZ
  | mul a b ia ib =>
    change eval a*eval b ≤ Z^(degree a+degree b)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (ia h.1) (ib h.2)
  | pow a k ia =>
    change eval a ^ k ≤ Z^(degree a*k)
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (ia h) k

/-- The exact polynomial expression for the non-assignment overhead in
Section 4.6. Parameter-only powers are treated as atoms; the variable
support powers have explicitly recorded degree. -/
def overheadExpr (r u S Q T X : Nat) : BudgetExpr :=
  let a := atom
  let B := add (a X) (a S)
  let F := mul (a 4) (a X)
  let E := mul (a 3) (a X)
  let D := mul F (mul (a u) E)
  let K := pow (add D (a 1)) u
  let O := pow (add (mul (a r) D) (a 1)) u
  let U := pow (add E (a 1)) u
  let l := add (add (mul (add (a Q) (a 2)) (a Q)) (a 1))
    (mul (add (a Q) (a 2)) (a T))
  let v := add (add (add l (a Q)) (mul (add (a Q) (a 2)) (a Q))) (a 1)
  let cubic := fun k => add (mul (add (mul (add k (a 2)) k) (a 1)) k) (a 1)
  let square := fun k => mul (add k (a 2)) k
  let c := add (add (add (add (add (add E (mul v E)) (mul (cubic U) E)) U) E) (square U)) (a 1)
  let extra := add (add (mul (mul (a 2) (a Q)) E) (add E (a 1)))
    (add (mul (a X) c) (mul E l))
  let inner := add (add (add (add (mul (a 2) (add (mul (a 2) B) (a 1)))
    (mul (cubic K) F)) (square K)) (a 2)) extra
  add (add (add (add (mul (a r) inner) (mul (cubic O) (a r))) (a r)) O) (a 1)

/-- The dependence on width is explicit, not hidden in an existential
fixed-parameter polynomial degree. -/
theorem overheadExpr_degree (r u S Q T X : Nat) :
    degree (overheadExpr r u S Q T X) ≤ 1000*(u+1) := by
  simp only [overheadExpr,degree]
  omega

theorem overheadExpr_bounded (r u S Q T X Z : Nat)
    (hZ : 4 ≤ Z) (hr : r ≤ Z) (hu : u ≤ Z) (hS : S ≤ Z)
    (hQ : Q ≤ Z) (hT : T ≤ Z) (hX : X ≤ Z) :
    Bounded Z (overheadExpr r u S Q T X) := by
  have h1 : 1 ≤ Z := by omega
  have h2 : 2 ≤ Z := by omega
  have h3 : 3 ≤ Z := by omega
  simp only [overheadExpr,Bounded,hr,hu,hS,hQ,hT,hX,hZ,h1,h2,h3,and_true]

theorem overheadExpr_le (r u S Q T X Z : Nat)
    (hZ : 4 ≤ Z) (hr : r ≤ Z) (hu : u ≤ Z) (hS : S ≤ Z)
    (hQ : Q ≤ Z) (hT : T ≤ Z) (hX : X ≤ Z) :
    eval (overheadExpr r u S Q T X) ≤ Z^(1000*(u+1)) :=
  Nat.le_trans (eval_le_power Z (by omega) _ (overheadExpr_bounded r u S Q T X Z hZ hr hu hS hQ hT hX))
    (Nat.pow_le_pow_right (by omega) (overheadExpr_degree r u S Q T X))

/-- The preparation scan budget, represented by the same language. -/
def preparationExpr (u Q X : Nat) : BudgetExpr :=
  let a := atom
  let E := mul (a 3) (a X)
  let c := add (mul (a Q) (add (mul (a 4) (add (a u) (a 1))) (a 1))) (a 1)
  let p := add (add (add (mul E E) (mul E c)) E) (a Q)
  add (add (add (add (mul (a X) (a X)) (pow E 2)) p) (mul (a 5) (a X))) (a 1)

/-- The polynomial factor of the complete preparation and contraction
visit budget. This includes the mask rounding factor and the axis count. -/
def totalExpr (r u S Q T X : Nat) : BudgetExpr :=
  let a := atom
  let prefactor := mul (add (mul (a 3) (a X)) (a 1)) (a u)
  add (preparationExpr u Q X) (mul prefactor (overheadExpr r u S Q T X))

theorem totalExpr_degree (r u S Q T X : Nat) :
    degree (totalExpr r u S Q T X) ≤ 1000*(u+1) := by
  simp only [totalExpr,preparationExpr,overheadExpr,degree]
  omega

theorem totalExpr_bounded (r u S Q T X Z : Nat)
    (hZ : 5 ≤ Z) (hr : r ≤ Z) (hu : u ≤ Z) (hS : S ≤ Z)
    (hQ : Q ≤ Z) (hT : T ≤ Z) (hX : X ≤ Z) :
    Bounded Z (totalExpr r u S Q T X) := by
  have h1 : 1 ≤ Z := by omega
  have h2 : 2 ≤ Z := by omega
  have h3 : 3 ≤ Z := by omega
  have h4 : 4 ≤ Z := by omega
  simp only [totalExpr,preparationExpr,overheadExpr,Bounded,hr,hu,hS,hQ,hT,hX,hZ,h1,h2,h3,h4,and_true]

theorem totalExpr_le (r u S Q T X Z : Nat)
    (hZ : 5 ≤ Z) (hr : r ≤ Z) (hu : u ≤ Z) (hS : S ≤ Z)
    (hQ : Q ≤ Z) (hT : T ≤ Z) (hX : X ≤ Z) :
    eval (totalExpr r u S Q T X) ≤ Z^(1000*(u+1)) :=
  Nat.le_trans (eval_le_power Z (by omega) _ (totalExpr_bounded r u S Q T X Z hZ hr hu hS hQ hT hX))
    (Nat.pow_le_pow_right (by omega) (totalExpr_degree r u S Q T X))

/-- This is the explicit double-log-scale exponent envelope. The input
hypotheses are finite inequalities, supplied by the existing schedule,
terminal density, and padding theorems. No growth theorem is assumed. -/
def uniformCoefficient (C : Nat) : Nat := (60010+(3*C+2)+5)*1000*10241

theorem totalExpr_uniform (n s r k S T C N m P : Nat)
    (hs3 : 3 ≤ s) (hP : 1 ≤ P) (hn : n ≤ 2^P) (hs : s ≤ 2^P)
    (hr : r = s^5) (hk : k ≤ 5120*s^15)
    (hS : S ≤ 2^(5+51200*s^20)) (hT : T ≤ 2^(2*k))
    (hN : N ≤ C*s^4*n) (hm : m ≤ 2*N+1) :
    eval (totalExpr r (2*k) S (2^(2*k)) T (N+m+1)) ≤
      2^(uniformCoefficient C*s^35*P) := by
  let D := 60010+(3*C+2)+5
  let z := D*s^20*P
  let Z := 2^z
  have h20 : 1 ≤ s^20 := Nat.one_le_pow _ _ (by omega)
  have h15 : 1 ≤ s^15 := Nat.one_le_pow _ _ (by omega)
  have hpow : 1 ≤ (2^P)^5 := Nat.one_le_pow _ _ (Nat.two_pow_pos P)
  have hNp : N ≤ C*(2^P)^5 := by
    calc
      _ ≤ C*s^4*n := hN
      _ ≤ C*(2^P)^4*2^P := Nat.mul_le_mul
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hs 4)) hn
      _ = C*(2^P)^5 := by rw [show (2^P : Nat)^5 = (2^P)^4*2^P by rfl, Nat.mul_assoc]
  have hX : N+m+1 ≤ (3*C+2)*(2^P)^5 := by
    have h1 := Nat.mul_le_mul_left 3 hNp
    have h2 := Nat.mul_le_mul_left 2 hpow
    simp only [Nat.mul_one] at h2
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have hXp : N+m+1 ≤ 2^(3*C+2+P*5) := by
    calc
      _ ≤ (3*C+2)*(2^P)^5 := hX
      _ ≤ 2^(3*C+2)*(2^P)^5 := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
      _ = _ := by rw [show (2:Nat)^(3*C+2+P*5) = 2^(3*C+2)*(2^P)^5 by rw [Nat.pow_add]; congr 1; rw [Nat.pow_mul]]
  have hbase : 60010*s^20+(3*C+2)+5*P ≤ z := by
    have h1 : 60010*s^20 ≤ 60010*s^20*P := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (60010*s^20) hP
    have h2 : 3*C+2 ≤ (3*C+2)*s^20*P := by
      have h := Nat.mul_le_mul h20 hP
      simp only [Nat.one_mul] at h
      simpa only [Nat.mul_one,Nat.mul_assoc] using Nat.mul_le_mul_left (3*C+2) h
    have h3 : 5*P ≤ 5*s^20*P := by
      have h := Nat.mul_le_mul_left 5 h20
      simp only [Nat.mul_one] at h
      exact Nat.mul_le_mul_right P h
    have he : z = 60010*s^20*P+(3*C+2)*s^20*P+5*s^20*P := by
      unfold z D
      simp only [Nat.add_mul]
    omega
  have hwidth : 2*k ≤ 10240*s^15 := by omega
  have hpow15 : s^15 ≤ s^20 := Nat.pow_le_pow_right (by omega) (by decide)
  have huz : 2*k ≤ z := by
    have hh := Nat.le_trans hwidth (Nat.mul_le_mul_left 10240 hpow15)
    omega
  have hrz : r ≤ z := by
    have hh : r ≤ s^20 := by rw [hr]; exact Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hz3 : 3 ≤ z := by omega
  have hZ : 5 ≤ Z := Nat.le_trans (by decide : 5 ≤ 2^3) (Nat.pow_le_pow_right (by decide) hz3)
  have hZr : r ≤ Z := Nat.le_trans hrz (Nat.le_of_lt Nat.lt_two_pow_self)
  have hZu : 2*k ≤ Z := Nat.le_trans huz (Nat.le_of_lt Nat.lt_two_pow_self)
  have hZQ : 2^(2*k) ≤ Z := Nat.pow_le_pow_right (by decide) huz
  have hZS : S ≤ Z := Nat.le_trans hS (Nat.pow_le_pow_right (by decide) (by omega))
  have hZX : N+m+1 ≤ Z := Nat.le_trans hXp (Nat.pow_le_pow_right (by decide) (by omega))
  have h := totalExpr_le r (2*k) S (2^(2*k)) T (N+m+1) Z hZ hZr hZu hZS hZQ (Nat.le_trans hT hZQ) hZX
  have hw : 1000*(2*k+1) ≤ 1000*10241*s^15 := by
    have hh : 2*k+1 ≤ 10241*s^15 := by omega
    calc
      _ ≤ 1000*(10241*s^15) := Nat.mul_le_mul_left _ hh
      _ = _ := by rw [Nat.mul_assoc]
  calc
    _ ≤ Z^(1000*(2*k+1)) := h
    _ ≤ Z^(1000*10241*s^15) := Nat.pow_le_pow_right (Nat.two_pow_pos z) hw
    _ = 2^(uniformCoefficient C*s^35*P) := by
      change (2^(D*s^20*P))^(1000*10241*s^15) = _
      rw [← Nat.pow_mul]
      congr 1
      unfold uniformCoefficient
      change D*s^20*P*(1000*10241*s^15) = D*1000*10241*s^35*P
      rw [show s^35 = s^20*s^15 by rw [← Nat.pow_add]]
      ac_rfl

#print axioms totalExpr_uniform
#print axioms totalExpr_degree
#print axioms totalExpr_bounded
#print axioms totalExpr_le
#print axioms eval_le_power
#print axioms overheadExpr_degree
#print axioms overheadExpr_bounded
#print axioms overheadExpr_le
end BudgetExpr
end GIR.Complexity.Mathematical
