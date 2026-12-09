import GIR.Foundations.ResourceFold

/-! Sparse signed polynomial operations and first-low-coordinate ownership, independent of retrieval. -/
namespace GIR.Algebra

abbrev Exponent := List Nat
abbrev Poly := List (Exponent × Int)

def insertTerm (e : Exponent) (c : Int) : Poly → Poly
  | [] => if c == 0 then [] else [(e,c)]
  | (f,v)::rest =>
    if e == f then if c+v == 0 then rest else (e,c+v)::rest
    else (f,v)::insertTerm e c rest

def add (p q : Poly) : Poly := q.foldl (fun acc (e,c) => insertTerm e c acc) p
def neg (p : Poly) : Poly := p.map fun (e,c) => (e,-c)
def scalar (u : Nat) (z : Int) : Poly := insertTerm (List.replicate u 0) z []
/-- The exact pair contribution, shared by unmetered and metered multiplication. -/
def productStep (ins : Exponent → Int → A → B)
    (e : Exponent) (c : Int) (acc : A) (t : Exponent × Int) : B :=
  ins (List.zipWith (·+·) e t.1) (c*t.2) acc

/-- Row and outer traversal preserve the original occurrence order. -/
abbrev productRow (ins : Exponent → Int → A → A)
    (e : Exponent) (c : Int) (q : Poly) (acc : A) : A :=
  q.foldl (productStep ins e c) acc

abbrev productRows (ins : Exponent → Int → A → A)
    (p q : Poly) (acc : A) : A :=
  p.foldl (fun b (e,c) => productRow ins e c q b) acc

/-- Preserve any accumulator invariant over the actual pair traversal.
Only insertion on pairs that occur in the two input lists is required. -/
theorem productRows_preserves (ins : Exponent → Int → A → A)
    (Q : A → Prop) (p q : Poly) (acc : A) (ha : Q acc)
    (h : ∀ t ∈ p, ∀ u ∈ q, ∀ b, Q b →
      Q (productStep ins t.1 t.2 b u)) :
    Q (productRows ins p q acc) := by
  apply GIR.foldl_preserves Q _ p acc ha
  intro b t ht hb
  rcases t with ⟨e,c⟩
  exact GIR.foldl_preserves Q (productStep ins e c) q b hb
    (fun a u hu ha => h (e,c) ht u hu a ha)

def mul (p q : Poly) : Poly := productRows insertTerm p q []
/-- Finite signed polynomial sum; used in coefficient-level proof specifications. -/
def sumPolys (ps : List Poly) : Poly := ps.foldl add []

def product (u : Nat) (ps : List Poly) : Poly := ps.foldl mul (scalar u 1)

/-- First low-degree coordinate owns the monomial. This counts its complete
    signed coefficient once, not one copy per qualifying axis. -/
def owner (cap : Nat) (e : Exponent) : Option Nat :=
  (e.zipIdx.find? (fun (d,_) => d ≤ cap)).map Prod.snd

private theorem sum_lower_of_all_gt (cap : Nat) (e : Exponent)
    (h : ∀ d ∈ e, cap < d) : e.length * (cap + 1) ≤ e.sum := by
  induction e with
  | nil => simp
  | cons d es ih =>
    have hd := h d (by simp)
    have hs := ih (fun a ha => h a (by simp [ha]))
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The degree budget forces a low coordinate in every positive-width
    exponent vector. The cutoff is inclusive. -/
theorem owner_exists_of_totalDegree_le (cap : Nat) (e : Exponent)
    (hpos : 0 < e.length) (hdeg : e.sum ≤ e.length * cap) :
    ∃ axis, owner cap e = some axis ∧ axis < e.length ∧ e[axis]! ≤ cap := by
  unfold owner
  cases hf : e.zipIdx.find? (fun (d,_) => d ≤ cap) with
  | some p =>
    have hm := List.mem_of_find?_eq_some hf
    have hb : p.2 < e.length := by simpa using List.snd_lt_of_mem_zipIdx hm
    have he := List.mem_zipIdx_iff_getElem?.mp hm
    have hd := List.find?_some hf
    have hd : p.1 ≤ cap := by simpa using hd
    rw [List.getElem?_eq_getElem hb] at he
    have hval : e[p.2] = p.1 := Option.some.inj he
    exact ⟨p.2, rfl, hb, by simpa [getElem!_pos, hb, hval] using hd⟩
  | none =>
    have hnone := List.find?_eq_none.mp hf
    have hall : ∀ d ∈ e, cap < d := by
      intro d hd
      have hm : d ∈ e.zipIdx.map Prod.fst := by
        rw [List.zipIdx_map_fst]
        exact hd
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      have hn := hnone p hp
      simpa using hn
    have hlower := sum_lower_of_all_gt cap e hall
    rw [Nat.mul_add, Nat.mul_one] at hlower
    omega

#print axioms productRows_preserves
#print axioms owner_exists_of_totalDegree_le


end GIR.Algebra
