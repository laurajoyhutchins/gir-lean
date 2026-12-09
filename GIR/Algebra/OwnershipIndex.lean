import GIR.Algebra.OwnershipSupport

namespace GIR.Algebra

/-- Little-endian mixed-radix index; the last digit has radix c+1. -/
def ownerIndex (c : Nat) : Exponent → Nat
  | [] => 0
  | d :: ds => d + (c+2) * ownerIndex c ds

/-- Decode exactly a+1 digits. The last coordinate has no modulo wrap. -/
def ownerDecode (c : Nat) : Nat → Nat → Exponent
  | 0, n => [n]
  | a+1, n => n % (c+2) :: ownerDecode c a (n / (c+2))

theorem ownerIndex_lt (c a : Nat) (k : Exponent) (h : k ∈ ownerKeys c a) :
    ownerIndex c k < (c+1)*(c+2)^a := by
  induction a generalizing k with
  | zero =>
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    simpa [ownerIndex] using List.mem_range.mp hd
  | succ a ih =>
    obtain ⟨d,hd,hk⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
    have hd' := List.mem_range.mp hd
    have hi := ih t ht
    have hm := Nat.mul_le_mul_left (c+2) (show ownerIndex c t + 1 ≤ (c+1)*(c+2)^a by omega)
    rw [Nat.mul_add,Nat.mul_one] at hm
    simp only [ownerIndex,Nat.pow_succ]
    rw [show (c+1)*((c+2)^a*(c+2)) = (c+2)*((c+1)*(c+2)^a) by ac_rfl]
    omega

theorem ownerDecode_index (c a : Nat) (k : Exponent) (h : k ∈ ownerKeys c a) :
    ownerDecode c a (ownerIndex c k) = k := by
  induction a generalizing k with
  | zero =>
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    simp [ownerDecode,ownerIndex]
  | succ a ih =>
    obtain ⟨d,hd,hk⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
    have hd' := List.mem_range.mp hd
    simp only [ownerIndex,ownerDecode,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd',
      Nat.add_mul_div_left _ _ (by omega : 0 < c+2),Nat.div_eq_of_lt hd',Nat.zero_add,ih t ht]

theorem ownerDecode_mem (c a n : Nat) (h : n < (c+1)*(c+2)^a) :
    ownerDecode c a n ∈ ownerKeys c a := by
  induction a generalizing n with
  | zero =>
    exact List.mem_map.mpr ⟨n,List.mem_range.mpr (by simpa using h),rfl⟩
  | succ a ih =>
    have hpos : 0 < c+2 := by omega
    have hd := Nat.mod_lt n hpos
    have hn : n / (c+2) < (c+1)*(c+2)^a := by
      apply (Nat.div_lt_iff_lt_mul hpos).2
      simpa [Nat.pow_succ,Nat.mul_assoc] using h
    exact List.mem_flatMap.mpr ⟨n % (c+2),List.mem_range.mpr hd,
      List.mem_map.mpr ⟨ownerDecode c a (n/(c+2)),ih _ hn,rfl⟩⟩

theorem ownerIndex_decode (c a n : Nat) (h : n < (c+1)*(c+2)^a) :
    ownerIndex c (ownerDecode c a n) = n := by
  induction a generalizing n with
  | zero => simp [ownerIndex,ownerDecode]
  | succ a ih =>
    have hpos : 0 < c+2 := by omega
    have hn : n / (c+2) < (c+1)*(c+2)^a := by
      apply (Nat.div_lt_iff_lt_mul hpos).2
      simpa [Nat.pow_succ,Nat.mul_assoc] using h
    simp only [ownerDecode,ownerIndex,ih _ hn,Nat.mod_add_div]

theorem ownerIndex_injective (c a : Nat) (p q : Exponent)
    (hp : p ∈ ownerKeys c a) (hq : q ∈ ownerKeys c a)
    (h : ownerIndex c p = ownerIndex c q) : p = q := by
  rw [← ownerDecode_index c a p hp, ← ownerDecode_index c a q hq,h]

#print axioms ownerIndex_lt
#print axioms ownerDecode_index
#print axioms ownerIndex_decode
#print axioms ownerDecode_mem
end GIR.Algebra
