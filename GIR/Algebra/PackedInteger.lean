import GIR.Algebra.CoefficientAlgebra
import GIR.Algebra.DegreeBounds
import Mathlib.Tactic

/-! Experimental arithmetic interpretation. Exact coefficient decoding and
the resource-certified contraction integration are separate obligations. -/
namespace GIR.Algebra.PackedInteger

/-- Low-to-high exponent ranking of a fixed prefix. The active coordinate
is the most significant retained coordinate; later coordinates evaluate at one. -/
def rank (R : Nat) : Nat → Exponent → Nat
  | 0, _ => 0
  | _+1, [] => 0
  | k+1, e::es => e + R * rank R k es

theorem rank_zeroVector (R k w : Nat) :
    rank R k (List.replicate w 0) = 0 := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    cases w with
    | zero => rfl
    | succ w => simp [rank, ih]

/-- Fixed width, not coefficient magnitude, is the premise needed for
multiplicativity of the evaluation. No no-carry hypothesis is needed yet. -/
theorem rank_zipAdd (R k : Nat) (e f : Exponent) (h : e.length = f.length) :
    rank R k (List.zipWith (·+·) e f) = rank R k e + rank R k f := by
  induction k generalizing e f with
  | zero => rfl
  | succ k ih =>
    cases e with
    | nil => cases f <;> simp_all [rank]
    | cons d es =>
      cases f with
      | nil => simp at h
      | cons b fs =>
        have hh : es.length = fs.length := by simpa using h
        simp [rank, ih es fs hh, Nat.mul_add] <;> omega

def encode (B : Int) (R k : Nat) (p : Poly) : Int :=
  observe (fun e => B ^ rank R k e) p

theorem encode_insert (B : Int) (R k : Nat) (e : Exponent) (c : Int) (p : Poly) :
    encode B R k (insertTerm e c p) = c * B ^ rank R k e + encode B R k p :=
  observe_insert _ _ _ _

theorem encode_add (B : Int) (R k : Nat) (p q : Poly) :
    encode B R k (add p q) = encode B R k p + encode B R k q :=
  observe_add _ _ _

theorem encode_neg (B : Int) (R k : Nat) (p : Poly) :
    encode B R k (neg p) = -encode B R k p :=
  observe_neg _ _

theorem encode_scalar (B : Int) (R k w : Nat) (c : Int) :
    encode B R k (scalar w c) = c := by
  unfold encode
  rw [observe_scalar, rank_zeroVector]
  simp

private theorem observe_congr_on (p : Poly) (f g : Exponent → Int)
    (h : ∀ t ∈ p, f t.1 = g t.1) : observe f p = observe g p := by
  unfold observe
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [h t ht]

/-- Ordinary signed integer multiplication is the polynomial interpretation
on fixed-width inputs. This identity precedes the decoding/admission proof. -/
theorem encode_mul (B : Int) (R k w : Nat) (p q : Poly)
    (hp : WidthOK w p) (hq : WidthOK w q) :
    encode B R k (mul p q) = encode B R k p * encode B R k q := by
  unfold encode
  rw [observe_mul]
  calc
    _ = observe (fun e => B ^ rank R k e *
          observe (fun f => B ^ rank R k f) q) p := by
      apply observe_congr_on
      intro t ht
      calc
        _ = observe (fun f => B ^ rank R k t.1 * B ^ rank R k f) q := by
          apply observe_congr_on
          intro u hu
          rw [rank_zipAdd R k t.1 u.1 ((hp t ht).trans (hq u hu).symm), pow_add]
        _ = _ := observe_weight_mul q _ _
    _ = observe (fun e => observe (fun f => B ^ rank R k f) q *
          B ^ rank R k e) p := by
      apply observe_congr
      intro e
      exact Int.mul_comm _ _
    _ = _ := by rw [observe_weight_mul, Int.mul_comm]

/-- Number of integer digits for the active coordinate truncated at cap. -/
def cells (R axis cap : Nat) : Nat := R^axis * (cap+1)

/-- Computable reduction discards high active-coordinate ranks. A full
correctness theorem must establish the prefix-radix and signed-mass bounds. -/
def reduce (B : Int) (R axis cap : Nat) (z : Int) : Int :=
  z % (B ^ cells R axis cap)

end GIR.Algebra.PackedInteger
