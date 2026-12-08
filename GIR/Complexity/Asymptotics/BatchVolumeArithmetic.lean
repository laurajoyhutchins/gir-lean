import Lean

/-! Framing and consumption allowances for the nested contraction stream.
The parameters are bounds on actual word widths, key width, axis index,
and physical support, not the coefficient mass as a term count. The
adapter to the concrete record format is separate. -/
namespace GIR.Complexity.Asymptotics.BatchVolumeArithmetic

def coordinateFrame (W H : Nat) : Nat := 2*W*(H+1)+1

def termPayload (W H L : Nat) : Nat := 2*L+coordinateFrame W H+2

def batchPayload (W H L S : Nat) : Nat :=
  2*W+2+(2*termPayload W H L+2)*S

def streamBits (W H L S J : Nat) : Nat := 1+(2*batchPayload W H L S+2)*J

/-- Generic finite list sum bound, including the empty list. -/
theorem sum_le_count_mul (xs : List α) (f : α → Nat) (C : Nat)
    (h : ∀ x ∈ xs, f x ≤ C) : (xs.map f).sum ≤ xs.length*C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The actual term payload identity has one sign, an escaped magnitude,
then a terminated list of escaped coordinates. -/
theorem term_payload_le (W H L m n sumWidth : Nat)
    (hm : m ≤ L) (hn : n ≤ W) (hs : sumWidth ≤ n*H) :
    2*m+2*sumWidth+2*n+3 ≤ termPayload W H L := by
  have hmul := Nat.mul_le_mul_right H hn
  unfold termPayload coordinateFrame
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  omega

/-- Axis is encoded in unary with length axis+1, so the bound must charge
that width even if no terms survive the contraction. -/
theorem batch_payload_le (W H L S axis : Nat) (sizes : List Nat)
    (ha : axis < W) (ht : sizes.length ≤ S)
    (hs : ∀ z ∈ sizes, z ≤ termPayload W H L) :
    2*(axis+1)+2+2*sizes.sum+2*sizes.length ≤ batchPayload W H L S := by
  have hsum := sum_le_count_mul sizes id (termPayload W H L) hs
  rw [List.map_id] at hsum
  have hmul := Nat.mul_le_mul_right (termPayload W H L) ht
  unfold batchPayload
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (termPayload W H L) S]
  omega

/-- A batch stream introduces a second record-list framing layer. -/
theorem stream_bits_le (W H L S J : Nat) (sizes : List Nat)
    (hn : sizes.length ≤ J) (hs : ∀ z ∈ sizes, z ≤ batchPayload W H L S) :
    2*sizes.sum+2*sizes.length+1 ≤ streamBits W H L S J := by
  have hsum := sum_le_count_mul sizes id (batchPayload W H L S) hs
  rw [List.map_id] at hsum
  have hmul := Nat.mul_le_mul_right (batchPayload W H L S) hn
  unfold streamBits
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (batchPayload W H L S) J]
  omega

/-- Exact expression used by the existing TermMachine.cost plus the
outer record reader and branch. L is a bound on all three magnitude words. -/
def termAllowance (C W H L : Nat) : Nat :=
  9*termPayload W H L+9*L+18+
  (17*C+52)*(coordinateFrame W H+1)+9*W+12+
  (33*(L+1)+34)

theorem term_allowance_le (C W H L capLen axis payload magnitude coordLen : Nat)
    (hc : capLen ≤ C) (ha : axis < W) (hp : payload ≤ termPayload W H L)
    (hm : magnitude ≤ L) (hcoord : coordLen ≤ coordinateFrame W H) :
    6*payload+(3*payload+9*magnitude+11+
      ((17*capLen+52)*(coordLen+1)+9*(axis+1)+12)+
      (33*(max L magnitude+1)+34))+7 ≤ termAllowance C W H L := by
  have hprod := Nat.mul_le_mul (show 17*capLen+52 ≤ 17*C+52 by omega)
    (show coordLen+1 ≤ coordinateFrame W H+1 by omega)
  have hmax : max L magnitude = L := Nat.max_eq_left hm
  rw [hmax]
  unfold termAllowance
  omega

def batchAllowance (C W H L S : Nat) : Nat :=
  9*batchPayload W H L S+11+8*W+10+S*termAllowance C W H L

def streamAllowance (C W H L S J : Nat) : Nat := 4+J*batchAllowance C W H L S

/-- Includes batch framing, transfer, axis reader/cleanup and all term
callbacks, with no charge for generating the input stream. -/
theorem batch_allowance_le (C W H L S axis payload : Nat) (costs : List Nat)
    (ha : axis < W) (hp : payload ≤ batchPayload W H L S)
    (hn : costs.length ≤ S) (hc : ∀ z ∈ costs, z ≤ termAllowance C W H L) :
    9*payload+11+8*(axis+1)+10+costs.sum ≤ batchAllowance C W H L S := by
  have hsum := sum_le_count_mul costs id (termAllowance C W H L) hc
  rw [List.map_id] at hsum
  have hmul := Nat.mul_le_mul_right (termAllowance C W H L) hn
  unfold batchAllowance
  omega

theorem stream_allowance_le (C W H L S J : Nat) (costs : List Nat)
    (hn : costs.length ≤ J) (hc : ∀ z ∈ costs, z ≤ batchAllowance C W H L S) :
    4+costs.sum ≤ streamAllowance C W H L S J := by
  have hsum := sum_le_count_mul costs id (batchAllowance C W H L S) hc
  rw [List.map_id] at hsum
  have hmul := Nat.mul_le_mul_right (batchAllowance C W H L S) hn
  unfold streamAllowance
  omega

example : termPayload 0 0 1 = 5 := by decide
example : batchPayload 1 1 1 0 = 4 := by decide
example : streamBits 1 1 1 0 0 = 1 := by decide

#print axioms sum_le_count_mul
#print axioms term_payload_le
#print axioms batch_payload_le
#print axioms stream_bits_le
#print axioms term_allowance_le
#print axioms batch_allowance_le
#print axioms stream_allowance_le
end GIR.Complexity.Asymptotics.BatchVolumeArithmetic
