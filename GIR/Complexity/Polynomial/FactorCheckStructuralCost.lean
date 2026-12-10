import GIR.Complexity.Polynomial.ClusterStructuralCost
import GIR.Complexity.Geography.PreparationStructuralCost
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Meter actual decoder and hint-check subroutines. Charges distinguish
retrieval nodes, key comparisons, candidate scans and sparse insertions;
the cost of individual payload operations remains a separate obligation. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

def maskLookupReceipt : List Mask → List Int → Mask → Int × Nat
  | a::as,v::vs,u =>
    if a = u then (v,1) else
      let out := maskLookupReceipt as vs u
      (out.1,out.2+1)
  | _,_,_ => (0,0)

theorem maskLookupReceipt_value (ks : List Mask) (vs : List Int) (u : Mask) :
    (maskLookupReceipt ks vs u).1 = lookup ks vs u := by
  induction ks generalizing vs with
  | nil => cases vs <;> rfl
  | cons a ks ih =>
    cases vs with
    | nil => rfl
    | cons v vs => by_cases h : a = u <;> simp [maskLookupReceipt,lookup,h,ih]

theorem maskLookupReceipt_cost (ks : List Mask) (vs : List Int) (u : Mask) :
    (maskLookupReceipt ks vs u).2 ≤ ks.length := by
  induction ks generalizing vs with
  | nil => cases vs <;> simp [maskLookupReceipt]
  | cons a ks ih =>
    cases vs with
    | nil => simp [maskLookupReceipt]
    | cons v vs =>
      by_cases h : a = u
      · simp [maskLookupReceipt,h]
      · simpa [maskLookupReceipt,h] using Nat.add_le_add_right (ih vs) 1

/-- Charge the signed recursion and the actual supplied leaf receipt. -/
def meteredSignedFold : Mask → (Mask → Int × Nat) → Int × Nat
  | [],f => let out := f []; (out.1,out.2+1)
  | false::s,f =>
    let out := meteredSignedFold s (fun u => f (false::u))
    (out.1,out.2+1)
  | true::s,f =>
    let l := meteredSignedFold s (fun u => f (false::u))
    let r := meteredSignedFold s (fun u => f (true::u))
    (l.1-r.1,l.2+r.2+1)

theorem meteredSignedFold_value (s : Mask) (f : Mask → Int × Nat) :
    (meteredSignedFold s f).1 = signedFold s (fun u => (f u).1) := by
  induction s generalizing f with
  | nil => rfl
  | cons b s ih => cases b <;> simp [meteredSignedFold,signedFold,ih]

theorem meteredSignedFold_cost (s : Mask) (f : Mask → Int × Nat) (B : Nat)
    (h : ∀ u, (f u).2 ≤ B) :
    (meteredSignedFold s f).2+1 ≤ (B+2)*2^s.length := by
  induction s generalizing f with
  | nil =>
    have hh := h []
    simp [meteredSignedFold]
    omega
  | cons b s ih =>
    have hl := ih (fun u => f (false::u)) (fun u => h _)
    have hr := ih (fun u => f (true::u)) (fun u => h _)
    cases b <;> simp only [meteredSignedFold,List.length_cons,Nat.pow_succ]
    all_goals rw [← Nat.mul_assoc,Nat.mul_two]; omega

def constantReceipt (p : Prepared) (eta : Hints) (i : Incidence) : Int × Nat :=
  meteredSignedFold i.mask fun u =>
    if weight u ≤ p.d then maskLookupReceipt p.keys eta[i.copy]! u else (0,0)

theorem constantReceipt_value (p : Prepared) (eta : Hints) (i : Incidence) :
    (constantReceipt p eta i).1 = (preparedView p).adviceConstant eta i := by
  unfold constantReceipt
  rw [meteredSignedFold_value]
  unfold preparedView GIR.Linear.constant
  congr 1
  funext u
  by_cases h : weight u ≤ p.d <;> simp [h,maskLookupReceipt_value]

theorem constantReceipt_cost (p : Prepared) (eta : Hints) (i : Incidence) :
    (constantReceipt p eta i).2+1 ≤ (p.keys.length+2)*2^i.mask.length := by
  apply meteredSignedFold_cost
  intro u
  split
  · exact maskLookupReceipt_cost _ _ _
  · simp

def preparedLinearReceipt (p : Prepared) (eta : Hints) (axis : Nat)
    (remote : Bool) (i : Incidence) (x : Nat → Bool) : Poly × Nat :=
  let c := if remote then (0,0) else constantReceipt p eta i
  let init := insertReceipt (List.replicate (2*p.placement.k) 0) c.1 []
  let out := foldReceipt (fun a t =>
    if (t.degree[axis]! != 0) == remote && x t.varId then
      insertReceipt t.degree t.coefficient a else (a,0)) init.1 i.terms
  (out.1,c.2+init.2+out.2)

theorem preparedLinearReceipt_value (p : Prepared) (eta : Hints) (axis : Nat)
    (remote : Bool) (i : Incidence) (x : Nat → Bool) :
    (preparedLinearReceipt p eta axis remote i x).1 =
      schemeLinearPart (preparedView p) eta axis remote i x := by
  unfold preparedLinearReceipt
  rw [schemeLinearPart_unfold]
  dsimp only
  have he : ∀ (a : Poly) (t : LinearTerm),
      (if (t.degree[axis]! != 0) == remote && x t.varId then
        insertReceipt t.degree t.coefficient a else (a,0)).1 =
      (if (t.degree[axis]! != 0) == remote && x t.varId then
        insertTerm t.degree t.coefficient a else a) := by
    intro a t
    split <;> simp_all only [ite_true,ite_false,insertReceipt_value]
  rw [foldReceipt_value _ _ he,insertReceipt_value]
  cases remote <;> simp [constantReceipt_value,scalar,preparedView]

/-- Charge every hint filter input, not only the surviving slots. -/
def hintVectorReceipt (ks : List Mask) (b : List Slot) (x : Nat → Bool)
    (side : Slot → Bool) : List Int × Nat :=
  let out := ks.map fun u => filterReceipt
    (fun s => side s && disjoint u s.mask && x s.edge.2) b
  (out.map (fun a => (a.1.length : Int)),(out.map Prod.snd).sum)

private theorem sum_const (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem hintVectorReceipt_exact (ks : List Mask) (b : List Slot) (x : Nat → Bool)
    (side : Slot → Bool) :
    hintVectorReceipt ks b x side = (hintVector ks b x side,ks.length*b.length) := by
  simp [hintVectorReceipt,hintVector,filterReceipt_exact,List.map_map,Function.comp_def,sum_const]

/-- Evaluate both sides for each nonempty block, a conservative replay of
the short-circuit checks. The value is unchanged and the cost can only
overcount the skipped hint computations. -/
def blockCheckReceipt (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (x : Nat → Bool) (b : List Slot) (j : Nat) : Bool × Nat :=
  match b.head? with
  | none => (true,1)
  | some s =>
    let l := s.labels.1[axis]!
    let r := s.labels.2[axis]!
    let lo := hintVectorReceipt p.keys b x (fun t => !t.mask[axis]!)
    let hi := hintVectorReceipt p.keys b x (fun t => t.mask[axis]!)
    ((color != l || lo.1 == gamma[j]!) &&
      (color != r || List.zipWith (·+·) gamma[j]! hi.1 == eta[j]!),
      lo.2+hi.2+1)

theorem blockCheckReceipt_cost (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (x : Nat → Bool) (b : List Slot) (j : Nat) :
    (blockCheckReceipt p eta gamma axis color x b j).2 ≤
      2*p.keys.length*b.length+1 := by
  cases b <;> simp [blockCheckReceipt,hintVectorReceipt_exact] <;> ring_nf <;> omega

def localChecksReceipt (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (x : Nat → Bool) : Bool × Nat :=
  let out := p.blocks.zipIdx.map fun z =>
    blockCheckReceipt p eta gamma axis color x z.1 z.2
  (out.all Prod.fst,(out.map Prod.snd).sum)

theorem localChecksReceipt_value (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (x : Nat → Bool) :
    (localChecksReceipt p eta gamma axis color x).1 = localChecks p eta gamma axis color x := by
  simp only [localChecksReceipt,localChecks,List.all_map,Function.comp_def]
  congr 1
  funext z
  rcases z with ⟨b,j⟩
  cases b <;> simp [blockCheckReceipt,hintVectorReceipt_exact]

#print axioms maskLookupReceipt_value
#print axioms maskLookupReceipt_cost
#print axioms meteredSignedFold_value
#print axioms meteredSignedFold_cost
#print axioms constantReceipt_value
#print axioms constantReceipt_cost
#print axioms preparedLinearReceipt_value
#print axioms hintVectorReceipt_exact
#print axioms blockCheckReceipt_cost
#print axioms localChecksReceipt_value
end GIR.Complexity
