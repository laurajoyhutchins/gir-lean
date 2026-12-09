import GIR.Algebra.DegreeBounds
import GIR.Algebra.Interpretation

/-! A sound degree abstract domain for the shared marked construction.
`empty` asserts no stored terms; `unknown` admits malformed widths.
The analysis does not assume cancellation or a normalized sparse list. -/
namespace GIR.Algebra

inductive DegreeSummary where
  | empty
  | window (upper lower : Nat)
  | unknown
  deriving DecidableEq, Repr

namespace DegreeSummary

def join : DegreeSummary → DegreeSummary → DegreeSummary
  | .empty, q => q
  | p, .empty => p
  | .window u l, .window v k => .window (max u v) (min l k)
  | _, _ => .unknown

def times : DegreeSummary → DegreeSummary → DegreeSummary
  | .empty, _ => .empty
  | _, .empty => .empty
  | .window u l, .window v k => .window (u+v) (l+k)
  | _, _ => .unknown

def monomial (w a : Nat) (e : Exponent) : DegreeSummary :=
  if e.length = w then .window e.sum e[a]! else .unknown

def constant (w u : Nat) (z : Int) : DegreeSummary :=
  if z = 0 then .empty else if u = w then .window 0 0 else .unknown

def sound (w a : Nat) (p : Poly) : DegreeSummary → Prop
  | .empty => p = []
  | .window hi lo => DegreeBounds w a hi lo p
  | .unknown => True

theorem empty_sound (w a : Nat) : sound w a [] .empty := rfl

theorem constant_sound (w a u : Nat) (z : Int) :
    sound w a (scalar u z) (constant w u z) := by
  by_cases hz : z = 0
  · subst z; simp [constant,sound,scalar,insertTerm]
  · by_cases hu : u = w
    · subst u; simpa [constant,hz,sound] using degreeBounds_scalar w a z
    · simp [constant,hz,hu,sound]

theorem join_sound (w a : Nat) (p q : Poly) (d e : DegreeSummary)
    (hp : sound w a p d) (hq : sound w a q e) : sound w a (add p q) (join d e) := by
  cases d <;> cases e <;> simp only [sound,join] at hp hq ⊢
  all_goals try trivial
  · subst p; subst q; rfl
  · subst p
    exact storedExponentsSatisfy_add [] q (storedExponentsSatisfy_nil _) hq
  · subst q; exact hp
  · exact degreeBounds_add p q
      (degreeBounds_mono hp (Nat.le_max_left _ _) (Nat.min_le_left _ _))
      (degreeBounds_mono hq (Nat.le_max_right _ _) (Nat.min_le_right _ _))

theorem neg_sound (w a : Nat) (p : Poly) (d : DegreeSummary)
    (hp : sound w a p d) : sound w a (neg p) d := by
  cases d <;> simp only [sound] at hp ⊢
  · subst p; rfl
  · exact degreeBounds_neg p hp

private theorem mul_nil_right (p : Poly) : mul p [] = [] := by
  unfold mul
  induction p with
  | nil => rfl
  | cons t p ih => exact ih

theorem times_sound (w a : Nat) (p q : Poly) (d e : DegreeSummary)
    (hp : sound w a p d) (hq : sound w a q e) : sound w a (mul p q) (times d e) := by
  cases d <;> cases e <;> simp only [sound,times] at hp hq ⊢
  all_goals try trivial
  all_goals try (subst p; rfl)
  all_goals try (subst q; exact mul_nil_right p)
  exact degreeBounds_mul p q hp hq

theorem insert_sound (w a : Nat) (e : Exponent) (z : Int) (p : Poly) (d : DegreeSummary)
    (hp : sound w a p d) : sound w a (insertTerm e z p) (join (monomial w a e) d) := by
  by_cases hw : e.length = w
  · cases d with
    | empty =>
      change p = [] at hp
      subst p
      simp only [monomial,hw,ite_true,join,sound]
      exact storedExponentsSatisfy_insert e z [] ⟨hw,Nat.le_refl _,fun _ => Nat.le_refl _⟩ (storedExponentsSatisfy_nil _)
    | window hi lo =>
      simp only [monomial,hw,ite_true,join,sound]
      apply storedExponentsSatisfy_insert
      · exact ⟨hw,Nat.le_max_left _ _,fun _ => Nat.min_le_left _ _⟩
      · exact degreeBounds_mono hp (Nat.le_max_right _ _) (Nat.min_le_right _ _)
    | unknown => simp [monomial,hw,join,sound]
  · cases d <;> simp [monomial,hw,join,sound]

end DegreeSummary

/-- Fixed width and selected axis; malformed input is mapped to unknown,
not silently accepted as well formed. -/
def degreeAlgebra (w a : Nat) : MarkedAlgebra DegreeSummary :=
  ⟨.empty, DegreeSummary.constant w,
    fun e _ d => DegreeSummary.join (DegreeSummary.monomial w a e) d,
    DegreeSummary.join, id, DegreeSummary.times⟩

theorem sparse_degree_interpretation (w a : Nat) :
    Interpretation sparseAlgebra (degreeAlgebra w a) (DegreeSummary.sound w a) := by
  constructor
  · exact DegreeSummary.empty_sound w a
  · exact DegreeSummary.constant_sound w a
  · exact DegreeSummary.insert_sound w a
  · intro p q p' q' hp hq; exact DegreeSummary.join_sound w a p p' q q' hp hq
  · exact DegreeSummary.neg_sound w a
  · intro p q p' q' hp hq; exact DegreeSummary.times_sound w a p p' q q' hp hq

#print axioms sparse_degree_interpretation
end GIR.Algebra
