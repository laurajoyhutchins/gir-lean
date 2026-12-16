import GIR.Complexity.Composition.PolyTWitnessListIndex
import GIR.Complexity.Composition.NumberedParameterSchedule
import GIR.Complexity.Composition.NumberedGIRCompiler

/-! Numbered ports of the original width-three controller certificates.
The normalized list syntax and candidate priority order are unchanged. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open Groundwork GIR.CNF
open PolyTWitness
def dedupLast_numbered {α : Type} [Enc α] (eq : α → α → Bool)
    (he : PolyTWitness (fun p : α × α => eq p.1 p.2)) : PolyTWitness (dedupLast eq) := by
  unfold dedupLast
  let ht : PolyTWitness (fun q : (List α × (α × Nat)) × α => eq q.1.2.1 q.2) :=
    PolyTWitness.comp he (PolyTWitness.prodMk PolyTWitness.id'.fst.snd.fst PolyTWitness.id'.snd)
  let hd : PolyTWitness (fun p : List α × (α × Nat) => p.1.drop (p.2.2+1)) := drop (add (snd (snd id')) (const 1)) (fst id')
  let hf : PolyTWitness (fun p : List α × (α × Nat) => !((p.1.drop (p.2.2+1)).any (eq p.2.1))) :=
    PolyTWitness.not' (PolyTWitness.any ht hd)
  exact PolyTWitness.map (PolyTWitness.id'.snd.fst : PolyTWitness (fun p : List α × (α × Nat) => p.2.1)) (PolyTWitness.filter hf (zipIdx id'))

def subset_numbered : PolyTWitness (fun p : Clause × Clause => subset p.1 p.2) := by
  unfold subset
  exact all (contains (snd id') (snd (fst id'))) (fst id')

def equivalent_numbered : PolyTWitness (fun p : Clause × Clause => equivalent p.1 p.2) := by
  unfold equivalent
  exact PolyTWitness.and' subset_numbered (PolyTWitness.comp subset_numbered (PolyTWitness.prodMk PolyTWitness.id'.snd PolyTWitness.id'.fst))

def strictSubset_numbered : PolyTWitness (fun p : Clause × Clause => strictSubset p.1 p.2) := by
  unfold strictSubset
  exact PolyTWitness.and' subset_numbered (PolyTWitness.not' (PolyTWitness.comp subset_numbered (PolyTWitness.prodMk PolyTWitness.id'.snd PolyTWitness.id'.fst)))

def opposite_numbered : PolyTWitness opposite := by unfold opposite; exact prodMk (fst id') (not' (snd id'))

def tautology_numbered : PolyTWitness tautology := by
  unfold tautology
  let h : PolyTWitness (fun p : Clause × Literal => opposite p.2) := PolyTWitness.comp opposite_numbered PolyTWitness.id'.snd
  exact PolyTWitness.any (PolyTWitness.contains h PolyTWitness.id'.fst) PolyTWitness.id'

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def absorb_numbered : PolyTWitness absorb := by
  unfold absorb
  let h : PolyTWitness (fun p : (Formula × Clause) × Clause => strictSubset p.2 p.1.2) :=
    PolyTWitness.comp strictSubset_numbered (PolyTWitness.prodMk PolyTWitness.id'.snd PolyTWitness.id'.fst.snd)
  exact PolyTWitness.filter (PolyTWitness.not' (PolyTWitness.any h PolyTWitness.id'.fst)) (dedupLast_numbered _ equivalent_numbered)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def normalize_numbered : PolyTWitness normalize := by
  unfold normalize
  let h : PolyTWitness (dedupLast (fun a b : Literal => a == b)) := dedupLast_numbered _ (beq' (fst id') (snd id'))
  let hm : PolyTWitness (fun f : Formula => f.map (dedupLast (· == ·))) :=
    PolyTWitness.map (PolyTWitness.comp h PolyTWitness.id'.snd) PolyTWitness.id'
  exact PolyTWitness.comp absorb_numbered (PolyTWitness.filter (PolyTWitness.not' (PolyTWitness.comp tautology_numbered PolyTWitness.id'.snd)) hm)

def selected_numbered : PolyTWitness (fun p : Formula × Nat × Clause => selected p.1 p.2.1 p.2.2) := by
  unfold selected
  let hs : PolyTWitness (fun p : (Formula × Nat × Clause) × Clause => subset p.1.2.2 p.2) := PolyTWitness.comp subset_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.snd.snd PolyTWitness.id'.snd)
  exact PolyTWitness.filter (PolyTWitness.and' (PolyTWitness.beq' (PolyTWitness.length PolyTWitness.id'.snd) PolyTWitness.id'.fst.snd.fst) hs) PolyTWitness.id'.fst

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def split_numbered : PolyTWitness (fun p : Formula × Nat × Clause => split p.1 p.2.1 p.2.2) := by
  unfold split
  let hs : PolyTWitness (fun p : (Formula × Nat × Clause) × Clause => subset p.1.2.2 p.2) := PolyTWitness.comp subset_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.snd.snd PolyTWitness.id'.snd)
  let hk : PolyTWitness (fun p : Formula × Nat × Clause => p.1.filter fun c => !(c.length == p.2.1 && subset p.2.2 c)) :=
    PolyTWitness.filter (PolyTWitness.not' (PolyTWitness.and' (PolyTWitness.beq' (PolyTWitness.length PolyTWitness.id'.snd) PolyTWitness.id'.fst.snd.fst) hs)) PolyTWitness.id'.fst
  let hp : PolyTWitness (fun p : Formula × Nat × Clause => (selected p.1 p.2.1 p.2.2).map fun c => c.filter fun x => !(p.2.2.contains x)) := by
    let hf : PolyTWitness (fun p : ((Formula × Nat × Clause) × Clause) × Literal => !(p.1.1.2.2.contains p.2)) :=
      PolyTWitness.not' (PolyTWitness.contains PolyTWitness.id'.snd PolyTWitness.id'.fst.fst.snd.snd)
    exact PolyTWitness.map (PolyTWitness.filter hf PolyTWitness.id'.snd) selected_numbered
  let hu : PolyTWitness (fun p : Formula × Nat × Clause => p.2.2.map fun l => [opposite l]) := by
    let ho : PolyTWitness (fun p : (Formula × Nat × Clause) × Literal => opposite p.2) := PolyTWitness.comp opposite_numbered PolyTWitness.id'.snd
    exact PolyTWitness.map (PolyTWitness.cons' ho (PolyTWitness.const [])) PolyTWitness.id'.snd.snd
  exact PolyTWitness.prodMk (PolyTWitness.comp absorb_numbered (PolyTWitness.cons' PolyTWitness.id'.snd.snd hk))
    (PolyTWitness.comp absorb_numbered (PolyTWitness.append (PolyTWitness.append hk hp) hu))


end GIR.Complexity.PolyTSparsificationSyntax

namespace GIR.Complexity.PolyTSparsificationSyntax
open Groundwork GIR.CNF PolyTWitness

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def singletons_numbered : PolyTWitness singletons := by
  unfold singletons
  exact PolyTWitness.map (PolyTWitness.cons' PolyTWitness.id'.snd (PolyTWitness.const [])) (PolyTWitness.flatten PolyTWitness.id')

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def pairs_numbered : PolyTWitness pairs := by
  unfold pairs
  let hf : PolyTWitness (fun p : Formula × Literal => p.1.flatten.filter fun r => p.2 != r) :=
    PolyTWitness.filter (PolyTWitness.not' (PolyTWitness.beq' PolyTWitness.id'.fst.snd PolyTWitness.id'.snd)) (PolyTWitness.flatten PolyTWitness.id'.fst)
  let hm : PolyTWitness (fun p : Formula × Literal => (p.1.flatten.filter fun r => p.2 != r).map fun r => [p.2,r]) :=
    PolyTWitness.map (PolyTWitness.cons' PolyTWitness.id'.fst.snd (PolyTWitness.cons' PolyTWitness.id'.snd (PolyTWitness.const []))) hf
  exact PolyTWitness.flatMap hm (PolyTWitness.flatten PolyTWitness.id')

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def candidates_numbered : PolyTWitness candidates := by
  unfold candidates
  exact PolyTWitness.append (PolyTWitness.append
    (PolyTWitness.map (PolyTWitness.prodMk (PolyTWitness.const 2) PolyTWitness.id'.snd) singletons_numbered)
    (PolyTWitness.map (PolyTWitness.prodMk (PolyTWitness.const 3) PolyTWitness.id'.snd) pairs_numbered))
    (PolyTWitness.map (PolyTWitness.prodMk (PolyTWitness.const 3) PolyTWitness.id'.snd) singletons_numbered)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def threshold_numbered : PolyTWitness (fun p : Nat × Candidate => threshold p.1 p.2) := by
  let hi : PolyTWitness (fun p : Nat × Candidate => p) := PolyTWitness.id'
  let hw : PolyTWitness (fun p : Nat × Candidate => p.2.1 == 3) :=
    PolyTWitness.beq' hi.snd.fst (PolyTWitness.const 3)
  let hl : PolyTWitness (fun p : Nat × Candidate => p.2.2.length == 1) :=
    PolyTWitness.beq' (PolyTWitness.length hi.snd.snd) (PolyTWitness.const 1)
  exact PolyTWitness.cond' (PolyTWitness.and' hw hl) (PolyTWitness.mul hi.fst hi.fst) hi.fst

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def violates_numbered : PolyTWitness (fun p : SearchInput × Candidate => violates p.1 p.2) := by
  let hi : PolyTWitness (fun p : SearchInput × Candidate => p) := PolyTWitness.id'
  let ht : PolyTWitness (fun p : SearchInput × Candidate => threshold p.1.2 p.2) :=
    PolyTWitness.comp (g := fun p : SearchInput × Candidate => (p.1.2,p.2))
      threshold_numbered (PolyTWitness.prodMk hi.fst.snd hi.snd)
  let hd : PolyTWitness (fun p : SearchInput × Candidate => selected p.1.1 p.2.1 p.2.2) :=
    PolyTWitness.comp (g := fun p : SearchInput × Candidate => (p.1.1,p.2))
      selected_numbered (PolyTWitness.prodMk hi.fst.fst hi.snd)
  exact PolyTWitness.decide_le ht (PolyTWitness.length hd)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def priority_numbered : PolyTWitness priority := by
  unfold priority
  exact PolyTWitness.find? violates_numbered (PolyTWitness.comp candidates_numbered PolyTWitness.id'.fst)


end GIR.Complexity.PolyTSparsificationSyntax

namespace GIR.Complexity
open Groundwork PolyTScheduledWidth PolyTWitness

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def sparsificationThreshold_numbered :
    PolyTWitness (fun a : Ambient => sparsificationThreshold a.length) := by
  unfold sparsificationThreshold sparsificationThresholdAt
  exact (mul (const 256) (mul scale_numbered scale_numbered)).congr
    (fun a => by simp [Nat.pow_two])

end GIR.Complexity

namespace GIR.Complexity.PolyTDFS
open Groundwork PolyTSparsificationSyntax

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
@[instance_reducible] def concreteCounter_numbered (leaf : IsPolyTWitness PolyTLeafRun.geographicLeaf) :
    IsPolyTWitness sparsifiedCounter :=
  let choose := choice_numbered priority_numbered
  counter_numbered PolyTLeafRun.geographicLeaf leaf
    (start_numbered sparsificationThreshold_numbered normalize_numbered)
    (next_numbered choose (branchFrontier_numbered split_numbered)) choose

end GIR.Complexity.PolyTDFS

namespace GIR.Complexity.ConstructiveHost
open Groundwork GIR.Contract.V1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assembleFromLeaf (leaf : IsPolyTWitness PolyTLeafRun.geographicLeaf) : Program :=
  assembleMachine (PolyTDFS.concreteCounter_numbered leaf)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem assembleFromLeaf_accepts (leaf : IsPolyTWitness PolyTLeafRun.geographicLeaf) :
    Accepts (assembleFromLeaf leaf) :=
  assembleMachine_accepts (PolyTDFS.concreteCounter_numbered leaf)

end GIR.Complexity.ConstructiveHost
