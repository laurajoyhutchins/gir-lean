import ToTuring.Lib.List1
import GIR.Complexity.Composition.PolyTWitness

/-! Representation facts for the fixed compiler encodings. The forward
bound is the vendor's Carried contract; the reverse bound is proved for
the concrete types used in the prepared counter. -/
namespace GIR.Complexity.EncodedSize
open Groundwork

class SizeLELen (α : Type) [HasSize α] [Enc α] : Prop where
  le : ∀ x : α, size x ≤ len x

instance : SizeLELen Nat := ⟨fun x => by rw [size_nat,len_nat]; omega⟩
instance : SizeLELen Int := ⟨fun x => by rw [size_int,len_int]; omega⟩
instance : SizeLELen Bool := ⟨fun x => by rw [size_bool,len_bool]⟩
instance : SizeLELen Unit := ⟨fun x => by rw [size_unit,len_unit]; decide⟩
instance {α β : Type} [HasSize α] [HasSize β] [Enc α] [Enc β]
    [SizeLELen α] [SizeLELen β] : SizeLELen (α × β) := ⟨fun x => by
  have h₁ := SizeLELen.le x.1
  have h₂ := SizeLELen.le x.2
  rw [size_prod,len_pair]; omega⟩
instance {α : Type} [HasSize α] [Enc α] [SizeLELen α] : SizeLELen (List α) := ⟨fun xs => by
  induction xs with
  | nil => simp [size_list,len_list]
  | cons a xs ih =>
    have h := SizeLELen.le a
    rw [size_list,len_list] at ih
    rw [size_list,len_cons,List.map_cons,List.sum_cons]
    rw [len_list]
    omega⟩

/-- Read the proved reverse comparison for any supported representation. -/
theorem size_le_len {α : Type} [HasSize α] [Enc α] [SizeLELen α]
    (a : α) : size a ≤ len a := SizeLELen.le a

/-- A polynomial-time producer's encoded output length is bounded by a
monotone polynomial of the physical input size, using Carried.le. -/
theorem poly_len_bound {α β : Type} [HasSize α] [Enc α] [Enc β]
    [Carried α] {f : α → β} (h : PolyT f) :
    ∃ B : Nat → Nat, PB B ∧ Monotone B ∧ ∀ a, len (f a) ≤ B (size a) := by
  obtain ⟨t,ht,hm,hb⟩ := PolyT.len_bound h
  refine ⟨fun n => t (7*n), ht.comp ((PB.const 7).mul PB.id'),
    fun a b hab => hm (Nat.mul_le_mul_left _ hab),?_⟩
  intro a
  have hc := Carried.le a
  exact (hb a).trans (hm (by omega))

/-- For supported output types, the same polynomial bounds state size. -/
theorem poly_size_bound {α β : Type} [HasSize α] [HasSize β] [Enc α] [Enc β]
    [Carried α] [SizeLELen β] {f : α → β} (h : PolyT f) :
    ∃ B : Nat → Nat, PB B ∧ Monotone B ∧ ∀ a, size (f a) ≤ B (size a) := by
  obtain ⟨B,hB,hm,hb⟩ := poly_len_bound h
  exact ⟨B,hB,hm,fun a => (size_le_len (f a)).trans (hb a)⟩

/-- Retain the compiler's independent encoded-output certificate in the
physical input-size convention used by the resource proofs. -/
def witnessSizeBound {α β : Type} [HasSize α] [Enc α] [Enc β]
    {f : α → β} (w : PolyTWitness f) (n : Nat) : Nat :=
  w.outputBound (7*n)

def witnessSizePolynomial {α β : Type} [HasSize α] [Enc α] [Enc β]
    {f : α → β} (w : PolyTWitness f) : PBWitness (witnessSizeBound w) :=
  w.outputPolynomial.comp ((PBWitness.const 7).mul PBWitness.id')

theorem witnessSize_monotone {α β : Type} [HasSize α] [Enc α] [Enc β]
    {f : α → β} (w : PolyTWitness f) : Monotone (witnessSizeBound w) :=
  fun _ _ h => resourceMonomial_mono w.outputParameters (Nat.mul_le_mul_left _ h)

theorem witnessSize_sound {α β : Type} [HasSize α] [HasSize β] [Enc α] [Enc β]
    [Carried α] [SizeLELen β] {f : α → β} (w : PolyTWitness f) (x : α) :
    size (f x) ≤ witnessSizeBound w (size x) := by
  have h := Carried.le x
  exact (size_le_len (f x)).trans ((w.lengthSeparate x).trans
    (resourceMonomial_mono w.outputParameters (by omega)))

theorem size_nat_value (n : Nat) : size n ≤ n+1 := by
  rw [size_nat]
  exact Nat.add_le_add_right (Nat.size_le.2 Nat.lt_two_pow_self) _

/-- A homogeneous list pays its entry sizes, one constructor per entry,
and the final nil constructor. -/
theorem size_list_constant {α : Type} [HasSize α] (xs : List α) (B : Nat)
    (h : ∀ x ∈ xs, size x = B) : size xs = xs.length*(B+1)+1 := by
  rw [size_list]
  have hm : xs.map (fun x => size x+1) = xs.map (fun _ => B+1) :=
    List.map_congr_left (fun x hx => by rw [h x hx])
  rw [hm,List.map_const',List.sum_replicate_nat]

theorem list_size_bound {α : Type} [HasSize α] (l : List α) (B : Nat)
    (h : ∀ x ∈ l, size x ≤ B) : size l ≤ l.length*(B+1)+1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [size_list,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem size_mask (s : List Bool) : size s = 2*s.length+1 := by
  rw [size_list_constant s 1 (fun b _ => size_bool b)]
  omega

theorem size_units (s : List Unit) : size s = 2*s.length+1 := by
  rw [size_list_constant s 1 (fun u _ => size_unit u)]
  omega

theorem size_zero_ints (n : Nat) : size (List.replicate n (0:Int)) = 2*n+1 := by
  have h : ∀ x ∈ List.replicate n (0:Int), size x = 1 := by
    intro x hx
    have he : x = 0 := (List.mem_replicate.mp hx).2
    subst x
    rfl
  rw [size_list_constant (List.replicate n (0:Int)) 1 h]
  simp [Nat.mul_comm]

#print axioms poly_len_bound
#print axioms poly_size_bound
#print axioms size_list_constant
#print axioms list_size_bound
end GIR.Complexity.EncodedSize
