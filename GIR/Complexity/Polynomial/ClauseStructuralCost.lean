import GIR.Complexity.Polynomial.FactorCheckStructuralCost
import Lean.Elab.Tactic.Omega

/-! Compose decoder receipts through the actual clause factor list.
Structural charges account for signed retrieval, insertions, products
and scans; the arithmetic and representation costs remain separate. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

private theorem sum_map_le (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem sum_linear (xs : List α) (f : α → Nat) (a b : Nat) :
    (xs.map fun x => a*f x+b).sum = a*(xs.map f).sum+b*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.mul_add,Nat.mul_one]
    omega

theorem localChecksReceipt_cost (p : Prepared) (eta gamma : Hints)
    (axis color : Nat) (x : Nat → Bool) :
    (localChecksReceipt p eta gamma axis color x).2 ≤
      2*p.keys.length*(p.blocks.map List.length).sum+p.blocks.length := by
  have h := sum_map_le p.blocks.zipIdx
    (fun z => (blockCheckReceipt p eta gamma axis color x z.1 z.2).2)
    (fun z => 2*p.keys.length*z.1.length+1)
    (fun z _ => blockCheckReceipt_cost p eta gamma axis color x z.1 z.2)
  rw [sum_linear] at h
  have he : (p.blocks.zipIdx.map fun z => z.1.length) = p.blocks.map List.length := by
    change p.blocks.zipIdx.map (List.length ∘ Prod.fst) = p.blocks.map List.length
    rw [← List.map_map, List.zipIdx_map_fst]
  rw [he] at h
  simpa [localChecksReceipt,List.map_map,Function.comp_def] using h

/-- The linear decoder's emitted term list is charged through the
same physical insertion invariant as the multiplication receipts. -/
theorem preparedLinearReceipt_cost (p : Prepared) (eta : Hints) (axis : Nat)
    (remote : Bool) (i : Incidence) (x : Nat → Bool) (D : Nat)
    (ht : ∀ t ∈ i.terms, BoundedKey (2*p.placement.k) D t.degree) :
    (preparedLinearReceipt p eta axis remote i x).2 ≤
      (p.keys.length+2)*2^i.mask.length+1+
        (((D+1)^(2*p.placement.k))+2)*i.terms.length := by
  let u := 2*p.placement.k
  let K := boundedUniverse u D
  let c : Int × Nat := if remote then (0,0) else constantReceipt p eta i
  let init := insertReceipt (List.replicate u 0) c.1 []
  let step := fun (a : Poly) (t : LinearTerm) =>
    if (t.degree[axis]! != 0) == remote && x t.varId then
      insertReceipt t.degree t.coefficient a else (a,0)
  have hz : BoundedKey u D (List.replicate u 0) := by
    constructor
    · simp
    · intro j hj
      have hh := (List.mem_replicate.mp hj).2
      omega
  have hi := insertReceipt_invariant_cost K [] (List.replicate u 0) c.1
    (physicalWithin_empty K) (boundedKey_mem_universe u D _ hz)
  have hstep : ∀ t ∈ i.terms, ∀ a, PhysicalWithin K a →
      PhysicalWithin K (step a t).1 ∧ (step a t).2 ≤ K.card+1 := by
    intro t ht' a ha
    unfold step
    split
    · exact insertReceipt_invariant_cost K a t.degree t.coefficient ha
        (boundedKey_mem_universe u D _ (ht t ht'))
    · exact ⟨ha,by simp⟩
  have hf := foldReceipt_invariant_cost step (PhysicalWithin K) (K.card+1)
    init.1 i.terms hi.1 hstep
  have hc : c.2 ≤ (p.keys.length+2)*2^i.mask.length := by
    have hh := constantReceipt_cost p eta i
    cases remote <;> simp [c] at * <;> omega
  have hn : init.2 ≤ 1 := by
    simpa [init] using insertReceipt_cost_le (List.replicate u 0) c.1 []
  have hb := Nat.mul_le_mul_right i.terms.length
    (Nat.add_le_add_right (boundedUniverse_card_le u D) 2)
  change (K.card+2)*i.terms.length ≤ ((D+1)^u+2)*i.terms.length at hb
  have hfold := hf.2.trans hb
  change c.2+init.2+(foldReceipt step init.1 i.terms).2 ≤ _
  change _ ≤ (p.keys.length+2)*2^i.mask.length+1+((D+1)^u+2)*i.terms.length
  omega

def literalFactorReceipt (p : Prepared) (eta : Hints) (axis : Nat)
    (x : Nat → Bool) (z : Incidence × Bool) : Poly × Nat :=
  let u := 2*p.placement.k
  if z.2 then (scalar u (if z.1.positive then -1 else 1),1)
  else
    let l := preparedLinearReceipt p eta axis false z.1 x
    if z.1.positive then
      let a := addReceipt (scalar u 1) (neg l.1)
      (a.1,l.2+l.1.length+a.2+1)
    else l

theorem literalFactorReceipt_value (p : Prepared) (eta : Hints) (axis : Nat)
    (x : Nat → Bool) (z : Incidence × Bool) :
    (literalFactorReceipt p eta axis x z).1 =
      (if z.2 then scalar (2*p.placement.k) (if z.1.positive then -1 else 1)
       else let l := schemeLinearPart (preparedView p) eta axis false z.1 x
            if z.1.positive then add (scalar (2*p.placement.k) 1) (neg l) else l) := by
  rcases z with ⟨i,b⟩
  cases b <;> cases h : i.positive <;>
    simp [literalFactorReceipt,h,preparedLinearReceipt_value,addReceipt_value]

def preparedClauseReceipt (p : Prepared) (eta : Hints) (axis row : Nat)
    (selected : List (Incidence × Bool)) (x : Nat → Bool) : Poly × Nat :=
  let ins := filterReceipt (fun z => z.1.edge.1 == row) selected
  let fs := ins.1.map (literalFactorReceipt p eta axis x)
  let prod := physicalProductReceipt (2*p.placement.k) (fs.map Prod.fst)
  let v := neg prod.1
  let base := ins.2+(fs.map Prod.snd).sum+prod.2+prod.1.length+ins.1.length
  if ins.1.any Prod.snd then (v,base)
  else let a := addReceipt (scalar (2*p.placement.k) 1) v
       (a.1,base+a.2+1)

theorem preparedClauseReceipt_value (p : Prepared) (eta : Hints) (axis row : Nat)
    (selected : List (Incidence × Bool)) (x : Nat → Bool) :
    (preparedClauseReceipt p eta axis row selected x).1 =
      schemeClausePart (preparedView p) eta axis row selected x := by
  unfold preparedClauseReceipt
  rw [schemeClausePart_unfold]
  dsimp only
  simp only [filterReceipt_exact,List.map_map,Function.comp_def,literalFactorReceipt_value,
    physicalProductReceipt_value,addReceipt_value]
  simp only [preparedView]
  by_cases h : (selected.filter (fun z => z.1.edge.1 == row)).any Prod.snd = true <;>
    simp [h] <;> rfl

#print axioms localChecksReceipt_cost
#print axioms preparedLinearReceipt_cost
#print axioms literalFactorReceipt_value
#print axioms preparedClauseReceipt_value
end GIR.Complexity
