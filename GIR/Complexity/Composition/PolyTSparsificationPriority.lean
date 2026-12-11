import GIR.Complexity.Composition.PolyTSparsificationSyntax
import GIR.SAT.Sparsification.ListPriority

/-! Fixed-width Appendix A priority scan. The candidate stream is polynomial
on every input, including malformed wider formulas. Duplicate candidate
cores are harmless: degree is measured in the normalized formula. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open Groundwork GIR.CNF
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem singletons_poly : PolyT singletons := by
  unfold singletons
  exact PolyT.map (PolyT.cons' PolyT.id'.snd (PolyT.const [])) (PolyT.flatten PolyT.id')

theorem pairs_poly : PolyT pairs := by
  unfold pairs
  have hf : PolyT (fun p : Formula × Literal => p.1.flatten.filter fun r => p.2 != r) :=
    PolyT.filter (PolyT.not' (PolyT.beq' PolyT.id'.fst.snd PolyT.id'.snd)) (PolyT.flatten PolyT.id'.fst)
  have hm : PolyT (fun p : Formula × Literal => (p.1.flatten.filter fun r => p.2 != r).map fun r => [p.2,r]) :=
    PolyT.map (PolyT.cons' PolyT.id'.fst.snd (PolyT.cons' PolyT.id'.snd (PolyT.const []))) hf
  exact PolyT.flatMap hm (PolyT.flatten PolyT.id')

theorem candidates_poly : PolyT candidates := by
  unfold candidates
  exact PolyT.append (PolyT.append
    (PolyT.map (PolyT.prodMk (PolyT.const 2) PolyT.id'.snd) singletons_poly)
    (PolyT.map (PolyT.prodMk (PolyT.const 3) PolyT.id'.snd) pairs_poly))
    (PolyT.map (PolyT.prodMk (PolyT.const 3) PolyT.id'.snd) singletons_poly)

theorem threshold_poly : PolyT (fun p : Nat × Candidate => threshold p.1 p.2) := by
  let hi : PolyT (fun p : Nat × Candidate => p) := PolyT.id'
  have hw : PolyT (fun p : Nat × Candidate => p.2.1 == 3) :=
    PolyT.beq' hi.snd.fst (PolyT.const 3)
  have hl : PolyT (fun p : Nat × Candidate => p.2.2.length == 1) :=
    PolyT.beq' (PolyT.length hi.snd.snd) (PolyT.const 1)
  exact PolyT.cond' (PolyT.and' hw hl) (PolyT.mul hi.fst hi.fst) hi.fst

theorem violates_poly : PolyT (fun p : SearchInput × Candidate => violates p.1 p.2) := by
  let hi : PolyT (fun p : SearchInput × Candidate => p) := PolyT.id'
  have ht : PolyT (fun p : SearchInput × Candidate => threshold p.1.2 p.2) :=
    PolyT.comp (g := fun p : SearchInput × Candidate => (p.1.2,p.2))
      threshold_poly (PolyT.prodMk hi.fst.snd hi.snd)
  have hd : PolyT (fun p : SearchInput × Candidate => selected p.1.1 p.2.1 p.2.2) :=
    PolyT.comp (g := fun p : SearchInput × Candidate => (p.1.1,p.2))
      selected_poly (PolyT.prodMk hi.fst.fst hi.snd)
  exact PolyT.decide_le ht (PolyT.length hd)

theorem priority_poly : PolyT priority := by
  unfold priority
  exact PolyT.find? violates_poly (PolyT.comp candidates_poly PolyT.id'.fst)

#print axioms priority_poly
end GIR.Complexity.PolyTSparsificationSyntax
