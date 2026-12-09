import Lean

/-! Fixed-width little-endian binary words, shared by coordinate and signed
coefficient storage. Preserve the existing declaration names so clients do
not need compatibility aliases. -/
namespace GIR.Complexity

def encodeCoord : Nat → Nat → List Bool
  | 0, _ => []
  | b+1, n => (n % 2 == 1) :: encodeCoord b (n/2)

def decodeCoord : List Bool → Nat
  | [] => 0
  | a::as => (if a then 1 else 0) + 2*decodeCoord as

theorem encodeCoord_length (b n : Nat) : (encodeCoord b n).length = b := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih => simp [encodeCoord, ih]

theorem decode_encodeCoord (b n : Nat) (h : n < 2^b) :
    decodeCoord (encodeCoord b n) = n := by
  induction b generalizing n with
  | zero => simp [encodeCoord,decodeCoord] at *; omega
  | succ b ih =>
    have hd : n/2 < 2^b := by rw [Nat.pow_succ] at h; omega
    simp only [encodeCoord, decodeCoord, ih _ hd]
    split <;> simp_all <;> omega

#print axioms encodeCoord_length
#print axioms decode_encodeCoord
end GIR.Complexity
