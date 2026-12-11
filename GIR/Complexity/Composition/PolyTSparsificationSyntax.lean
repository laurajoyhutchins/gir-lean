import GIR.Complexity.Geography.PolyTIncidenceProduction
import GIR.SAT.Sparsification.ListSyntax

/-! Width-three frontier syntax, using only the actual encoded literals
and lists. The operations match the historical ExecCNF normalization
and disjoint core children. No counting takes place in the controller. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open Groundwork GIR.CNF
open PolyTIncidenceProduction
theorem dedupLast_poly {α : Type} [Enc α] (eq : α → α → Bool)
    (he : PolyT (fun p : α × α => eq p.1 p.2)) : PolyT (dedupLast eq) := by
  unfold dedupLast
  have ht : PolyT (fun q : (List α × (α × Nat)) × α => eq q.1.2.1 q.2) :=
    PolyT.comp he (PolyT.prodMk PolyT.id'.fst.snd.fst PolyT.id'.snd)
  have hd : PolyT (fun p : List α × (α × Nat) => p.1.drop (p.2.2+1)) := by fun_prop
  have hf : PolyT (fun p : List α × (α × Nat) => !((p.1.drop (p.2.2+1)).any (eq p.2.1))) :=
    PolyT.not' (PolyT.any ht hd)
  exact PolyT.map (PolyT.id'.snd.fst : PolyT (fun p : List α × (α × Nat) => p.2.1)) (PolyT.filter hf zipIdx_poly)

theorem subset_poly : PolyT (fun p : Clause × Clause => subset p.1 p.2) := by
  unfold subset
  fun_prop

theorem equivalent_poly : PolyT (fun p : Clause × Clause => equivalent p.1 p.2) := by
  unfold equivalent
  exact PolyT.and' subset_poly (PolyT.comp subset_poly (PolyT.prodMk PolyT.id'.snd PolyT.id'.fst))

theorem strictSubset_poly : PolyT (fun p : Clause × Clause => strictSubset p.1 p.2) := by
  unfold strictSubset
  exact PolyT.and' subset_poly (PolyT.not' (PolyT.comp subset_poly (PolyT.prodMk PolyT.id'.snd PolyT.id'.fst)))

theorem opposite_poly : PolyT opposite := by unfold opposite; fun_prop

theorem tautology_poly : PolyT tautology := by
  unfold tautology
  have h : PolyT (fun p : Clause × Literal => opposite p.2) := PolyT.comp opposite_poly PolyT.id'.snd
  exact PolyT.any (PolyT.contains h PolyT.id'.fst) PolyT.id'

theorem absorb_poly : PolyT absorb := by
  unfold absorb
  have h : PolyT (fun p : (Formula × Clause) × Clause => strictSubset p.2 p.1.2) :=
    PolyT.comp strictSubset_poly (PolyT.prodMk PolyT.id'.snd PolyT.id'.fst.snd)
  exact PolyT.filter (PolyT.not' (PolyT.any h PolyT.id'.fst)) (dedupLast_poly _ equivalent_poly)

theorem normalize_poly : PolyT normalize := by
  unfold normalize
  have h : PolyT (dedupLast (fun a b : Literal => a == b)) := dedupLast_poly _ (by fun_prop)
  have hm : PolyT (fun f : Formula => f.map (dedupLast (· == ·))) :=
    PolyT.map (PolyT.comp h PolyT.id'.snd) PolyT.id'
  exact PolyT.comp absorb_poly (PolyT.filter (PolyT.not' (PolyT.comp tautology_poly PolyT.id'.snd)) hm)

theorem selected_poly : PolyT (fun p : Formula × Nat × Clause => selected p.1 p.2.1 p.2.2) := by
  unfold selected
  have hs : PolyT (fun p : (Formula × Nat × Clause) × Clause => subset p.1.2.2 p.2) := PolyT.comp subset_poly (PolyT.prodMk PolyT.id'.fst.snd.snd PolyT.id'.snd)
  exact PolyT.filter (PolyT.and' (PolyT.beq' (PolyT.length PolyT.id'.snd) PolyT.id'.fst.snd.fst) hs) PolyT.id'.fst

theorem split_poly : PolyT (fun p : Formula × Nat × Clause => split p.1 p.2.1 p.2.2) := by
  unfold split
  have hs : PolyT (fun p : (Formula × Nat × Clause) × Clause => subset p.1.2.2 p.2) := PolyT.comp subset_poly (PolyT.prodMk PolyT.id'.fst.snd.snd PolyT.id'.snd)
  have hk : PolyT (fun p : Formula × Nat × Clause => p.1.filter fun c => !(c.length == p.2.1 && subset p.2.2 c)) :=
    PolyT.filter (PolyT.not' (PolyT.and' (PolyT.beq' (PolyT.length PolyT.id'.snd) PolyT.id'.fst.snd.fst) hs)) PolyT.id'.fst
  have hp : PolyT (fun p : Formula × Nat × Clause => (selected p.1 p.2.1 p.2.2).map fun c => c.filter fun x => !(p.2.2.contains x)) := by
    have hf : PolyT (fun p : ((Formula × Nat × Clause) × Clause) × Literal => !(p.1.1.2.2.contains p.2)) :=
      PolyT.not' (PolyT.contains PolyT.id'.snd PolyT.id'.fst.fst.snd.snd)
    exact PolyT.map (PolyT.filter hf PolyT.id'.snd) selected_poly
  have hu : PolyT (fun p : Formula × Nat × Clause => p.2.2.map fun l => [opposite l]) := by
    have ho : PolyT (fun p : (Formula × Nat × Clause) × Literal => opposite p.2) := PolyT.comp opposite_poly PolyT.id'.snd
    exact PolyT.map (PolyT.cons' ho (PolyT.const [])) PolyT.id'.snd.snd
  exact PolyT.prodMk (PolyT.comp absorb_poly (PolyT.cons' PolyT.id'.snd.snd hk))
    (PolyT.comp absorb_poly (PolyT.append (PolyT.append hk hp) hu))

#print axioms normalize_poly
#print axioms split_poly
end GIR.Complexity.PolyTSparsificationSyntax
