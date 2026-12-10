import GIR.Scheme.Definition
import GIR.Complexity.Polynomial.PolyTPolynomial
import ToTuring.Lib.List2

/-! The actual linear decoder's marked-term fold, separated from retrieval
coefficient generation and allocation of its initial scalar. The finite
assignment and term list are data, not function-valued machine oracles. -/
namespace GIR.Complexity.PolyTLinearPart
open Groundwork GIR.Algebra GIR.Scheme PolyTPolynomial

abbrev MarkedTerm := Nat × Int × Exponent
abbrev Context := Nat × Bool × List Bool
abbrev Input := Context × Poly × List MarkedTerm

def encodeTerm (t : LinearTerm) : MarkedTerm :=
  (t.varId,t.coefficient,t.degree)

def step (c : Context) (a : Poly) (t : MarkedTerm) : Poly :=
  if (t.2.2.getD c.1 0 != 0) == c.2.1 && c.2.2.getD t.1 false then
    insertTerm t.2.2 t.2.1 a else a

theorem step_poly :
    PolyT (fun p : Context × Poly × MarkedTerm => step p.1 p.2.1 p.2.2) := by
  have ht : PolyT (fun p : Context × Poly × MarkedTerm =>
      (p.2.2.2.2.getD p.1.1 0 != 0) == p.1.2.1 &&
      p.1.2.2.getD p.2.2.1 false) := by fun_prop
  have hi : PolyT (fun p : Context × Poly × MarkedTerm =>
      insertTerm p.2.2.2.2 p.2.2.2.1 p.2.1) :=
    PolyT.comp (g := fun p : Context × Poly × MarkedTerm =>
      (p.2.2.2.2,p.2.2.2.1,p.2.1)) insert_poly (by fun_prop)
  have ha : PolyT (fun p : Context × Poly × MarkedTerm => p.2.1) := by fun_prop
  exact (PolyT.cond' ht hi ha).congr (fun p => by
    unfold step
    cases (p.2.2.2.2.getD p.1.1 0 != 0) == p.1.2.1 &&
      p.1.2.2.getD p.2.2.1 false <;> rfl)

def linearFold (c : Context) (a : Poly) (ts : List MarkedTerm) : Poly :=
  ts.foldl (step c) a

theorem step_len (c : Context) (a : Poly) (t : MarkedTerm) :
    len (step c a t) ≤ len a + len t + 2 := by
  rcases t with ⟨j,z,e⟩
  have h := insert_len e z a
  have he : len (e,z) ≤ len (j,z,e) := by
    rw [len_pair e z, len_pair j (z,e), len_pair z e]
    omega
  unfold step
  split
  · exact h.trans (by omega)
  · omega

theorem linearFold_poly :
    PolyT (fun p : Input => linearFold p.1 p.2.1 p.2.2) := by
  unfold linearFold
  refine PolyT.foldl_add (g := fun (p : Input) a t => step p.1 a t)
    (by fun_prop) (by fun_prop) ?_
    ⟨fun n => n+2, PB.id'.add (PB.const 2), ?_⟩
  · exact PolyT.comp (g := fun p : Input × Poly × MarkedTerm =>
      (p.1.1,p.2.1,p.2.2)) step_poly (by fun_prop)
  · intro p a t ht
    rcases p with ⟨c,a₀,ts⟩
    have hm : len t ≤ len ts := len_le_of_mem ht
    have hsize : len ts ≤ len (c,a₀,ts) := by
      rw [len_pair c (a₀,ts), len_pair a₀ ts]
      omega
    have h := step_len c a t
    change len (step c a t) ≤ len a + (len (c,a₀,ts)+2)
    omega

/-- No new decoder semantics: the finite assignment gives the original
assignment function on every index, and the actual term list is visited
in its original order. Initial scalar construction is separate. -/
theorem linearFold_eq_scheme (s : Scheme I H) (eta : H) (axis : Nat)
    (remote : Bool) (i : I) (bits : List Bool)
    (hdegree : ∀ t ∈ s.terms i, t.degree.getD axis 0 = t.degree[axis]!) :
    linearFold (axis,remote,bits)
      (scalar s.width (if remote then 0 else s.adviceConstant eta i))
      ((s.terms i).map encodeTerm) =
    schemeLinearPart s eta axis remote i (fun j => bits.getD j false) := by
  unfold linearFold
  rw [schemeLinearPart_unfold, List.foldl_map]
  dsimp only
  generalize s.terms i = ts at hdegree ⊢
  generalize scalar s.width (if remote then 0 else s.adviceConstant eta i) = a
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons]
    have he := hdegree t List.mem_cons_self
    have ht : step (axis,remote,bits) a (encodeTerm t) =
        (if (t.degree[axis]! != 0) == remote && bits.getD t.varId false then
          insertTerm t.degree t.coefficient a else a) := by
      simp only [step,encodeTerm,he]
    rw [ht]
    exact ih (fun q hq => hdegree q (List.mem_cons_of_mem _ hq)) _

#print axioms step_poly
#print axioms step_len
#print axioms linearFold_poly
#print axioms linearFold_eq_scheme
end GIR.Complexity.PolyTLinearPart
