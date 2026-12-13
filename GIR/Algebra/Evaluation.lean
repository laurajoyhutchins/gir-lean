import GIR.Algebra.CoefficientAlgebra

/-! The physical polynomial products refine ordinary scalar contraction
    at t=(1,...,1). The full coefficient-level refinement remains separate. -/
namespace GIR.Algebra

def atOne (p : Poly) : Int := (p.map Prod.snd).sum

/-- Evaluation at all ones is the constant-weight coefficient observation. -/
theorem observe_one (p : Poly) : observe (fun _ => 1) p = atOne p := by
  simp [observe, atOne, Int.mul_one]

theorem insert_atOne (e : Exponent) (c : Int) (p : Poly) :
    atOne (insertTerm e c p) = c+atOne p := by
  simpa only [observe_one, Int.mul_one] using observe_insert (fun _ => 1) e c p

theorem add_atOne (p q : Poly) : atOne (add p q) = atOne p+atOne q := by
  simpa only [observe_one] using observe_add (fun _ => 1) p q

theorem neg_atOne (p : Poly) : atOne (neg p) = -atOne p := by
  simpa only [observe_one] using observe_neg (fun _ => 1) p

theorem scalar_atOne (u : Nat) (z : Int) : atOne (scalar u z) = z := by
  simpa only [observe_one, Int.mul_one] using observe_scalar (fun _ => 1) u z

theorem mul_atOne (p q : Poly) : atOne (mul p q) = atOne p*atOne q := by
  rw [← observe_one (mul p q), observe_mul]
  calc
    _ = atOne q * atOne p := by
      simpa only [Int.mul_one, observe_one] using
        observe_weight_mul p (fun _ => 1) (observe (fun _ => 1) q)
    _ = _ := Int.mul_comm _ _

private theorem productFold_atOne (ps : List Poly) (acc : Poly) :
    atOne (ps.foldl mul acc) = atOne acc*(ps.map atOne).prod := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons,ih,mul_atOne,List.map_cons,List.prod_cons,Int.mul_assoc]

theorem product_atOne (u : Nat) (ps : List Poly) :
    atOne (product u ps) = (ps.map atOne).prod := by
  rw [product,productFold_atOne,scalar_atOne,Int.one_mul]

#print axioms observe_one
#print axioms insert_atOne
#print axioms add_atOne
#print axioms neg_atOne
#print axioms scalar_atOne
#print axioms mul_atOne
#print axioms product_atOne
end GIR.Algebra
