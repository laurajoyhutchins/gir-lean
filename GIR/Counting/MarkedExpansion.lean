import GIR.Counting.GenericExpansion
import GIR.Foundations.FiniteSums

open GIR.Scheme

open GIR.Algebra

/-! Coefficientwise marked-clause expansion. All mask lists in this file
are proof specifications; the counting engine is unchanged. -/
namespace GIR.Counting.MarkedExpansion
open GIR.RobustRetrieval

def chosenFactors (ps : List (Poly × Poly)) (bs : Mask) : List Poly :=
  List.zipWith (fun p b => if b then p.2 else p.1) ps bs

/-- Distribute a binary choice at every occurrence, with multiplicities. -/
theorem observe_binaryExpansion (w : Exponent → Int) (ps : List (Poly × Poly)) (acc : Poly) :
    observe w ((ps.map fun p => add p.1 p.2).foldl mul acc) =
      ((words ps.length).map fun bs => observe w ((chosenFactors ps bs).foldl mul acc)).sum := by
  induction ps generalizing acc with
  | nil => simp [words,chosenFactors]
  | cons p ps ih =>
    simp only [List.map_cons,List.foldl_cons,List.length_cons,words,List.map_append,List.sum_append,List.map_map,Function.comp_def,chosenFactors,List.zipWith_cons_cons,Bool.false_eq_true,ite_false,ite_true]
    change observe w ((ps.map fun p => add p.1 p.2).foldl mul (mul acc (add p.1 p.2))) =
      ((words ps.length).map fun bs => observe w ((chosenFactors ps bs).foldl mul (mul acc p.1))).sum +
      ((words ps.length).map fun bs => observe w ((chosenFactors ps bs).foldl mul (mul acc p.2))).sum
    rw [← ih (mul acc p.1), ← ih (mul acc p.2)]
    simp only [observe_fold_mul]
    rw [polyEq_mul_add acc p.1 p.2 _,observe_add]

private theorem sum_map_neg (xs : List α) (f : α → Int) :
    (xs.map fun x => -f x).sum = -(xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

/-- Exactly the all-false word receives the constant term, including n=0. -/
theorem sum_emptySelectionConstant (n : Nat) (v : Int) :
    ((words n).map fun bs => if bs.any id then 0 else v).sum = v := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words,List.map_append,List.sum_append,List.map_map,Function.comp_def,List.any_cons,id_eq,Bool.false_or,Bool.true_or,ite_true]
    rw [ih,GIR.FiniteSums.sum_map_zero]
    omega

def clauseReference (u : Nat) (ps : List (Poly × Poly)) : Poly :=
  add (scalar u 1) (neg (product u (ps.map fun p => add p.1 p.2)))

def selectedClause (u : Nat) (ps : List (Poly × Poly)) (bs : Mask) : Poly :=
  let v := neg (product u (chosenFactors ps bs))
  if bs.any id then v else add (scalar u 1) v

theorem observe_selectedClause (w : Exponent → Int) (u : Nat) (ps : List (Poly × Poly)) (bs : Mask) :
    observe w (selectedClause u ps bs) =
      (if bs.any id then 0 else observe w (scalar u 1)) +
      -observe w (product u (chosenFactors ps bs)) := by
  unfold selectedClause
  dsimp only
  cases bs.any id <;> simp [observe_add,observe_neg]

theorem observe_clauseExpansion (w : Exponent → Int) (u : Nat) (ps : List (Poly × Poly)) :
    observe w (clauseReference u ps) =
      ((words ps.length).map fun bs => observe w (selectedClause u ps bs)).sum := by
  unfold clauseReference
  rw [observe_add,observe_neg]
  simp only [observe_selectedClause, GIR.FiniteSums.sum_map_add,sum_emptySelectionConstant,sum_map_neg]
  unfold product
  rw [observe_binaryExpansion]

theorem observe_product_map_congr (w : Exponent → Int) (xs : List α) (f g : α → Poly)
    (h : ∀ i ∈ xs, PolyEq (f i) (g i)) (acc : Poly) :
    observe w ((xs.map f).foldl mul acc) = observe w ((xs.map g).foldl mul acc) := by
  simp only [List.foldl_map]
  exact GIR.foldl_related PolyEq (fun p i => mul p (f i)) (fun q i => mul q (g i))
    xs acc acc (polyEq_refl acc) (fun p q i hi hp => polyEq_mul hp (h i hi)) w

/-- Full marked decoder, with its local constant and all remote terms. -/
def markedDecoder (s : Scheme I H) (eta : H) (axis : Nat) (i : I) (x : Nat → Bool) : Poly :=
  add (schemeLinearPart s eta axis false i x) (schemeLinearPart s eta axis true i x)

/-- The sign on a selected remote positive literal is negative; a negative
literal retains the positive remote decoder. The clause contributes an
additional outer minus. -/
def unsatisfiedBranches (s : Scheme I H) (eta : H) (axis : Nat) (i : I)
    (x : Nat → Bool) : Poly × Poly :=
  let l := schemeLinearPart s eta axis false i x
  let r := schemeLinearPart s eta axis true i x
  if s.positive i then (add (scalar s.width 1) (neg l), neg r) else (l,r)

def rowIncidences (s : Scheme I H) (row : Nat) : List I :=
  s.incidences.filter fun i => (s.edge i).1 == row

end GIR.Counting.MarkedExpansion

namespace GIR.Counting
open MarkedExpansion

private def termFold (ts : List LinearTerm) (x : Nat → Bool) (axis : Nat)
    (remote : Bool) (p : Poly) : Poly :=
  ts.foldl (fun acc t => if (t.degree[axis]! != 0) == remote && x t.varId then
    insertTerm t.degree t.coefficient acc else acc) p

private def fullFold (ts : List LinearTerm) (x : Nat → Bool) (p : Poly) : Poly :=
  ts.foldl (fun acc t => if x t.varId then insertTerm t.degree t.coefficient acc else acc) p

private theorem observe_split_fold (w : Exponent → Int) (ts : List LinearTerm)
    (x : Nat → Bool) (axis : Nat) (l r p : Poly)
    (h : observe w l + observe w r = observe w p) :
    observe w (termFold ts x axis false l) + observe w (termFold ts x axis true r) =
      observe w (fullFold ts x p) := by
  induction ts generalizing l r p with
  | nil => exact h
  | cons t ts ih =>
    simp only [termFold,fullFold,List.foldl_cons]
    change observe w (termFold ts x axis false _) + observe w (termFold ts x axis true _) =
      observe w (fullFold ts x _)
    apply ih
    by_cases hd : t.degree[axis]?.getD 0 = 0 <;> cases hx : x t.varId <;>
      simp [List.getElem!_eq_getElem?_getD,hd,observe_insert] <;> omega

/-- The common decoder is independent of geographic splitting. -/
def commonMarkedDecoder (s : Scheme I H) (eta : H) (i : I) (x : Nat → Bool) : Poly :=
  (s.terms i).foldl (fun acc t => if x t.varId then insertTerm t.degree t.coefficient acc else acc)
    (scalar s.width (s.adviceConstant eta i))

def commonMarkedUnsatisfied (s : Scheme I H) (eta : H) (i : I) (x : Nat → Bool) : Poly :=
  if s.positive i then add (scalar s.width 1) (neg (commonMarkedDecoder s eta i x))
  else commonMarkedDecoder s eta i x

def commonMarkedClause (s : Scheme I H) (eta : H) (row : Nat) (x : Nat → Bool) : Poly :=
  add (scalar s.width 1) (neg (product s.width
    ((rowIncidences s row).map fun i => commonMarkedUnsatisfied s eta i x)))

/-- The mathematical reference uses every signed incidence, without choosing
a coordinate or a local/remote representation. -/
def commonMarkedReference (s : Scheme I H) (eta : H) (x : Nat → Bool) : Poly :=
  product s.width ((List.range s.predicates.length).map fun row =>
    commonMarkedClause s eta row x)

theorem markedDecoder_equiv_common (s : Scheme I H) (eta : H) (axis : Nat)
    (i : I) (x : Nat → Bool) :
    PolyEq (markedDecoder s eta axis i x) (commonMarkedDecoder s eta i x) := by
  intro w
  unfold markedDecoder commonMarkedDecoder
  rw [observe_add]
  exact observe_split_fold w (s.terms i) x axis
    (scalar s.width (s.adviceConstant eta i)) (scalar s.width 0)
    (scalar s.width (s.adviceConstant eta i)) (by simp [observe_scalar])

#print axioms markedDecoder_equiv_common
end GIR.Counting

namespace GIR.Counting.MarkedExpansion
open GIR.RobustRetrieval

/-- Split the common unsatisfied literal into its two signed selection branches. -/
theorem commonMarkedUnsatisfied_equiv_add_branches (s : Scheme I H) (eta : H) (axis : Nat) (i : I)
    (x : Nat → Bool) :
    PolyEq (commonMarkedUnsatisfied s eta i x)
      (add (unsatisfiedBranches s eta axis i x).1 (unsatisfiedBranches s eta axis i x).2) := by
  intro w
  have he := markedDecoder_equiv_common s eta axis i x w
  cases hp : s.positive i <;>
    simp [commonMarkedUnsatisfied,← he,markedDecoder,unsatisfiedBranches,hp,observe_add,observe_neg] <;> omega

/-- Row-local expansion of the full marked decoder. This is an exact
coefficient equality, not merely a check at the all-ones evaluation.
Downstream RemoteFactorRegrouping and GlobalMarkedExpansion relate
these terms to the runtime's separate clause and remote-variable factors. -/
theorem commonMarkedClause_equiv_sum_selectedClauses (s : Scheme I H) (eta : H) (axis row : Nat)
    (x : Nat → Bool) :
    let ps := (rowIncidences s row).map fun i => unsatisfiedBranches s eta axis i x
    PolyEq (commonMarkedClause s eta row x)
      (sumPolys ((words ps.length).map (selectedClause s.width ps))) := by
  let ps := (rowIncidences s row).map fun i => unsatisfiedBranches s eta axis i x
  change PolyEq (commonMarkedClause s eta row x)
      (sumPolys ((words ps.length).map (selectedClause s.width ps)))
  intro w
  rw [observe_sumPolys,List.map_map]
  change observe w (commonMarkedClause s eta row x) =
    ((words ps.length).map fun bs => observe w (selectedClause s.width ps bs)).sum
  rw [← observe_clauseExpansion]
  unfold commonMarkedClause clauseReference
  simp only [observe_add,observe_neg,product]
  have hh := observe_product_map_congr w (rowIncidences s row)
    (fun i => commonMarkedUnsatisfied s eta i x)
    (fun i => add (unsatisfiedBranches s eta axis i x).1 (unsatisfiedBranches s eta axis i x).2)
    (fun i _ => commonMarkedUnsatisfied_equiv_add_branches s eta axis i x) (scalar s.width 1)
  unfold ps
  rw [List.map_map]
  rw [hh]
  rfl

#print axioms observe_binaryExpansion
#print axioms sum_emptySelectionConstant
#print axioms observe_clauseExpansion
#print axioms observe_product_map_congr
#print axioms commonMarkedUnsatisfied_equiv_add_branches
#print axioms commonMarkedClause_equiv_sum_selectedClauses


end GIR.Counting.MarkedExpansion
