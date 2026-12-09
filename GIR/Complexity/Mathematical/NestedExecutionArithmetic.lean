import Lean

/-! Arithmetic for the measured controller allowances. A stage represents
one physical enumeration command plus local measured work outside it.
These numbers are not traces; the caller must prove their domination of
actual command executions. -/
namespace GIR.Complexity.NestedExecutionArithmetic

structure Stage where
  nodes : Nat
  surcharge : Nat
  localWork : Nat

def Stage.charge (s : Stage) (child : Nat) : Nat :=
  2*s.nodes*(child+s.surcharge)+3+s.localWork

def nested : List Stage → Nat → Nat
  | [], leaf => leaf
  | s::ss, leaf => s.charge (nested ss leaf)

def Admitted (R S : Nat) (s : Stage) : Prop :=
  s.nodes ≤ R ∧ s.surcharge ≤ S ∧ s.localWork ≤ S

theorem stage_le (R S C child : Nat) (s : Stage)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hSC : S ≤ C)
    (h : Admitted R S s) (hc : child ≤ C) :
    s.charge child ≤ 8*R*C := by
  rcases h with ⟨hn,hs,hl⟩
  have hC : 1 ≤ C := Nat.le_trans hS hSC
  have h1 : 2*s.nodes*(child+s.surcharge) ≤ 2*R*(C+C) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) (Nat.add_le_add hc (Nat.le_trans hs hSC))
  have h2 : 3+s.localWork ≤ 4*C := by omega
  have h3 : 4*C ≤ 4*R*C := by
    have hm := Nat.mul_le_mul_right C (Nat.mul_le_mul_left 4 hR)
    simpa only [Nat.mul_one] using hm
  unfold Stage.charge
  rw [Nat.add_assoc]
  calc
    _ ≤ 2*R*(C+C)+4*R*C := Nat.add_le_add h1 (Nat.le_trans h2 h3)
    _ = 8*R*C := by
      rw [Nat.mul_add, Nat.mul_assoc 2 R C, Nat.mul_assoc 4 R C, Nat.mul_assoc 8 R C]
      omega

theorem nested_le (R S leaf : Nat) (ss : List Stage)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hl : leaf ≤ S)
    (h : ∀ s ∈ ss, Admitted R S s) :
    nested ss leaf ≤ S*(8*R)^ss.length := by
  induction ss with
  | nil => simpa [nested] using hl
  | cons s ss ih =>
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hp : 1 ≤ (8*R)^ss.length := Nat.one_le_pow _ _ (by omega)
    have hc : S ≤ S*(8*R)^ss.length := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left S hp
    have he := stage_le R S (S*(8*R)^ss.length) (nested ss leaf) s hR hS hc (h s (by simp)) ht
    calc
      _ ≤ 8*R*(S*(8*R)^ss.length) := he
      _ = S*(8*R)^(s::ss).length := by simp only [List.length_cons,Nat.pow_succ]; ac_rfl

/-- At most eight physical controller layers: eta, axis, gamma, mask,
color, assignment, factor, retrieval candidate. Any fixed common
polynomial service majorant remains polynomial after the actual nest. -/
theorem eight_le (R S leaf : Nat) (ss : List Stage)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hl : leaf ≤ S)
    (h : ∀ s ∈ ss, Admitted R S s) (hlen : ss.length ≤ 8) :
    nested ss leaf ≤ S*(8*R)^8 :=
  Nat.le_trans (nested_le R S leaf ss hR hS hl h)
    (Nat.mul_le_mul_left S (Nat.pow_le_pow_right (by omega) hlen))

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

theorem polynomial_le (R K p leaf : Nat) (ss : List Stage)
    (hR : 1 ≤ R) (hK : 1 ≤ K) (hl : leaf ≤ K*R^p)
    (h : ∀ s ∈ ss, Admitted R (K*R^p) s) (hlen : ss.length ≤ 8) :
    nested ss leaf ≤ (K*8^8)*R^(p+8) :=
  fixed_depth_polynomial R K p 8 leaf ss hR hK hl h hlen

#print axioms stage_le
#print axioms nested_le
#print axioms eight_le
#print axioms nested_mono
#print axioms fixed_depth_polynomial
#print axioms polynomial_le
end GIR.Complexity.NestedExecutionArithmetic
