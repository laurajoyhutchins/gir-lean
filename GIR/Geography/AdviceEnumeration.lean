import GIR.Geography.PreparedView
import GIR.Scheme.AdviceDomain

open GIR.Scheme

/-! The fixed-width advice decoder cannot alias two enumerated vectors.
This is a necessary component of the concrete advice-fibre proof. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

theorem flatten_unpack_exact (width count : Nat) (xs : List Int)
    (h : xs.length = count * width) :
    (unpack width count xs).flatten = xs := by
  induction count generalizing xs with
  | zero =>
    have he : xs = [] := by simpa using h
    simp [unpack, he]
  | succ count ih =>
    have hd : (xs.drop width).length = count * width := by
      rw [List.length_drop, h, Nat.succ_mul]
      omega
    simp only [unpack, List.flatten_cons, ih _ hd]
    exact List.take_append_drop width xs

theorem unpack_injective_exact (width count : Nat) (xs ys : List Int)
    (hx : xs.length = count * width) (hy : ys.length = count * width)
    (he : unpack width count xs = unpack width count ys) :
    xs = ys := by
  have hf := congrArg List.flatten he
  rw [flatten_unpack_exact width count xs hx, flatten_unpack_exact width count ys hy] at hf
  exact hf

theorem hintDomains_width (p : Prepared) :
    (hintDomains p).length = p.blocks.length * p.keys.length := by
  unfold hintDomains
  generalize p.blocks = bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp [List.flatMap_cons, List.length_map, ih, Nat.succ_mul, Nat.add_comm]

/-- Every legal flattened advice input is decoded injectively, including
zero-width hints and empty blocks. -/
theorem prepared_unpack_injective (p : Prepared) (eta gamma : List Int)
    (he : eta ∈ adviceVectors (hintDomains p))
    (hg : gamma ∈ adviceVectors (hintDomains p))
    (h : (preparedView p).unpack eta = (preparedView p).unpack gamma) :
    eta = gamma := by
  apply unpack_injective_exact p.keys.length p.blocks.length eta gamma
  · rw [adviceVectors_width _ _ he, hintDomains_width]
  · rw [adviceVectors_width _ _ hg, hintDomains_width]
  · exact h

#print axioms flatten_unpack_exact
#print axioms unpack_injective_exact
#print axioms hintDomains_width
#print axioms prepared_unpack_injective

end GIR.Counting
