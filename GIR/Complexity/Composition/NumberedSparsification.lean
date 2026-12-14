import GIR.Complexity.Composition.NumberedWitnessListIndex
import GIR.Complexity.Composition.NumberedGIRCompiler

/-! Numbered ports of the original width-three controller certificates.
The normalized list syntax and candidate priority order are unchanged. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open Groundwork GIR.CNF
open NumberedPolyTWitness
def dedupLast_numbered {α : Type} [Enc α] (eq : α → α → Bool)
    (he : NumberedPolyTWitness (fun p : α × α => eq p.1 p.2)) : NumberedPolyTWitness (dedupLast eq) := by
  unfold dedupLast
  let ht : NumberedPolyTWitness (fun q : (List α × (α × Nat)) × α => eq q.1.2.1 q.2) :=
    NumberedPolyTWitness.comp he (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.snd.fst NumberedPolyTWitness.id'.snd)
  let hd : NumberedPolyTWitness (fun p : List α × (α × Nat) => p.1.drop (p.2.2+1)) := drop (add (snd (snd id')) (const 1)) (fst id')
  let hf : NumberedPolyTWitness (fun p : List α × (α × Nat) => !((p.1.drop (p.2.2+1)).any (eq p.2.1))) :=
    NumberedPolyTWitness.not' (NumberedPolyTWitness.any ht hd)
  exact NumberedPolyTWitness.map (NumberedPolyTWitness.id'.snd.fst : NumberedPolyTWitness (fun p : List α × (α × Nat) => p.2.1)) (NumberedPolyTWitness.filter hf (zipIdx id'))

def subset_numbered : NumberedPolyTWitness (fun p : Clause × Clause => subset p.1 p.2) := by
  unfold subset
  exact all (contains (snd id') (snd (fst id'))) (fst id')

def equivalent_numbered : NumberedPolyTWitness (fun p : Clause × Clause => equivalent p.1 p.2) := by
  unfold equivalent
  exact NumberedPolyTWitness.and' subset_numbered (NumberedPolyTWitness.comp subset_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd NumberedPolyTWitness.id'.fst))

def strictSubset_numbered : NumberedPolyTWitness (fun p : Clause × Clause => strictSubset p.1 p.2) := by
  unfold strictSubset
  exact NumberedPolyTWitness.and' subset_numbered (NumberedPolyTWitness.not' (NumberedPolyTWitness.comp subset_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd NumberedPolyTWitness.id'.fst)))

def opposite_numbered : NumberedPolyTWitness opposite := by unfold opposite; exact prodMk (fst id') (not' (snd id'))

def tautology_numbered : NumberedPolyTWitness tautology := by
  unfold tautology
  let h : NumberedPolyTWitness (fun p : Clause × Literal => opposite p.2) := NumberedPolyTWitness.comp opposite_numbered NumberedPolyTWitness.id'.snd
  exact NumberedPolyTWitness.any (NumberedPolyTWitness.contains h NumberedPolyTWitness.id'.fst) NumberedPolyTWitness.id'

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def absorb_numbered : NumberedPolyTWitness absorb := by
  unfold absorb
  let h : NumberedPolyTWitness (fun p : (Formula × Clause) × Clause => strictSubset p.2 p.1.2) :=
    NumberedPolyTWitness.comp strictSubset_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd NumberedPolyTWitness.id'.fst.snd)
  exact NumberedPolyTWitness.filter (NumberedPolyTWitness.not' (NumberedPolyTWitness.any h NumberedPolyTWitness.id'.fst)) (dedupLast_numbered _ equivalent_numbered)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def normalize_numbered : NumberedPolyTWitness normalize := by
  unfold normalize
  let h : NumberedPolyTWitness (dedupLast (fun a b : Literal => a == b)) := dedupLast_numbered _ (beq' (fst id') (snd id'))
  let hm : NumberedPolyTWitness (fun f : Formula => f.map (dedupLast (· == ·))) :=
    NumberedPolyTWitness.map (NumberedPolyTWitness.comp h NumberedPolyTWitness.id'.snd) NumberedPolyTWitness.id'
  exact NumberedPolyTWitness.comp absorb_numbered (NumberedPolyTWitness.filter (NumberedPolyTWitness.not' (NumberedPolyTWitness.comp tautology_numbered NumberedPolyTWitness.id'.snd)) hm)

def selected_numbered : NumberedPolyTWitness (fun p : Formula × Nat × Clause => selected p.1 p.2.1 p.2.2) := by
  unfold selected
  let hs : NumberedPolyTWitness (fun p : (Formula × Nat × Clause) × Clause => subset p.1.2.2 p.2) := NumberedPolyTWitness.comp subset_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.snd.snd NumberedPolyTWitness.id'.snd)
  exact NumberedPolyTWitness.filter (NumberedPolyTWitness.and' (NumberedPolyTWitness.beq' (NumberedPolyTWitness.length NumberedPolyTWitness.id'.snd) NumberedPolyTWitness.id'.fst.snd.fst) hs) NumberedPolyTWitness.id'.fst

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def split_numbered : NumberedPolyTWitness (fun p : Formula × Nat × Clause => split p.1 p.2.1 p.2.2) := by
  unfold split
  let hs : NumberedPolyTWitness (fun p : (Formula × Nat × Clause) × Clause => subset p.1.2.2 p.2) := NumberedPolyTWitness.comp subset_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.snd.snd NumberedPolyTWitness.id'.snd)
  let hk : NumberedPolyTWitness (fun p : Formula × Nat × Clause => p.1.filter fun c => !(c.length == p.2.1 && subset p.2.2 c)) :=
    NumberedPolyTWitness.filter (NumberedPolyTWitness.not' (NumberedPolyTWitness.and' (NumberedPolyTWitness.beq' (NumberedPolyTWitness.length NumberedPolyTWitness.id'.snd) NumberedPolyTWitness.id'.fst.snd.fst) hs)) NumberedPolyTWitness.id'.fst
  let hp : NumberedPolyTWitness (fun p : Formula × Nat × Clause => (selected p.1 p.2.1 p.2.2).map fun c => c.filter fun x => !(p.2.2.contains x)) := by
    let hf : NumberedPolyTWitness (fun p : ((Formula × Nat × Clause) × Clause) × Literal => !(p.1.1.2.2.contains p.2)) :=
      NumberedPolyTWitness.not' (NumberedPolyTWitness.contains NumberedPolyTWitness.id'.snd NumberedPolyTWitness.id'.fst.fst.snd.snd)
    exact NumberedPolyTWitness.map (NumberedPolyTWitness.filter hf NumberedPolyTWitness.id'.snd) selected_numbered
  let hu : NumberedPolyTWitness (fun p : Formula × Nat × Clause => p.2.2.map fun l => [opposite l]) := by
    let ho : NumberedPolyTWitness (fun p : (Formula × Nat × Clause) × Literal => opposite p.2) := NumberedPolyTWitness.comp opposite_numbered NumberedPolyTWitness.id'.snd
    exact NumberedPolyTWitness.map (NumberedPolyTWitness.cons' ho (NumberedPolyTWitness.const [])) NumberedPolyTWitness.id'.snd.snd
  exact NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp absorb_numbered (NumberedPolyTWitness.cons' NumberedPolyTWitness.id'.snd.snd hk))
    (NumberedPolyTWitness.comp absorb_numbered (NumberedPolyTWitness.append (NumberedPolyTWitness.append hk hp) hu))


end GIR.Complexity.PolyTSparsificationSyntax

namespace GIR.Complexity.PolyTSparsificationSyntax
open Groundwork GIR.CNF NumberedPolyTWitness

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def singletons_numbered : NumberedPolyTWitness singletons := by
  unfold singletons
  exact NumberedPolyTWitness.map (NumberedPolyTWitness.cons' NumberedPolyTWitness.id'.snd (NumberedPolyTWitness.const [])) (NumberedPolyTWitness.flatten NumberedPolyTWitness.id')

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def pairs_numbered : NumberedPolyTWitness pairs := by
  unfold pairs
  let hf : NumberedPolyTWitness (fun p : Formula × Literal => p.1.flatten.filter fun r => p.2 != r) :=
    NumberedPolyTWitness.filter (NumberedPolyTWitness.not' (NumberedPolyTWitness.beq' NumberedPolyTWitness.id'.fst.snd NumberedPolyTWitness.id'.snd)) (NumberedPolyTWitness.flatten NumberedPolyTWitness.id'.fst)
  let hm : NumberedPolyTWitness (fun p : Formula × Literal => (p.1.flatten.filter fun r => p.2 != r).map fun r => [p.2,r]) :=
    NumberedPolyTWitness.map (NumberedPolyTWitness.cons' NumberedPolyTWitness.id'.fst.snd (NumberedPolyTWitness.cons' NumberedPolyTWitness.id'.snd (NumberedPolyTWitness.const []))) hf
  exact NumberedPolyTWitness.flatMap hm (NumberedPolyTWitness.flatten NumberedPolyTWitness.id')

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def candidates_numbered : NumberedPolyTWitness candidates := by
  unfold candidates
  exact NumberedPolyTWitness.append (NumberedPolyTWitness.append
    (NumberedPolyTWitness.map (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const 2) NumberedPolyTWitness.id'.snd) singletons_numbered)
    (NumberedPolyTWitness.map (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const 3) NumberedPolyTWitness.id'.snd) pairs_numbered))
    (NumberedPolyTWitness.map (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const 3) NumberedPolyTWitness.id'.snd) singletons_numbered)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def threshold_numbered : NumberedPolyTWitness (fun p : Nat × Candidate => threshold p.1 p.2) := by
  let hi : NumberedPolyTWitness (fun p : Nat × Candidate => p) := NumberedPolyTWitness.id'
  let hw : NumberedPolyTWitness (fun p : Nat × Candidate => p.2.1 == 3) :=
    NumberedPolyTWitness.beq' hi.snd.fst (NumberedPolyTWitness.const 3)
  let hl : NumberedPolyTWitness (fun p : Nat × Candidate => p.2.2.length == 1) :=
    NumberedPolyTWitness.beq' (NumberedPolyTWitness.length hi.snd.snd) (NumberedPolyTWitness.const 1)
  exact NumberedPolyTWitness.cond' (NumberedPolyTWitness.and' hw hl) (NumberedPolyTWitness.mul hi.fst hi.fst) hi.fst

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def violates_numbered : NumberedPolyTWitness (fun p : SearchInput × Candidate => violates p.1 p.2) := by
  let hi : NumberedPolyTWitness (fun p : SearchInput × Candidate => p) := NumberedPolyTWitness.id'
  let ht : NumberedPolyTWitness (fun p : SearchInput × Candidate => threshold p.1.2 p.2) :=
    NumberedPolyTWitness.comp (g := fun p : SearchInput × Candidate => (p.1.2,p.2))
      threshold_numbered (NumberedPolyTWitness.prodMk hi.fst.snd hi.snd)
  let hd : NumberedPolyTWitness (fun p : SearchInput × Candidate => selected p.1.1 p.2.1 p.2.2) :=
    NumberedPolyTWitness.comp (g := fun p : SearchInput × Candidate => (p.1.1,p.2))
      selected_numbered (NumberedPolyTWitness.prodMk hi.fst.fst hi.snd)
  exact NumberedPolyTWitness.decide_le ht (NumberedPolyTWitness.length hd)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def priority_numbered : NumberedPolyTWitness priority := by
  unfold priority
  exact NumberedPolyTWitness.find? violates_numbered (NumberedPolyTWitness.comp candidates_numbered NumberedPolyTWitness.id'.fst)


end GIR.Complexity.PolyTSparsificationSyntax

namespace GIR.Complexity
open Groundwork PolyTScheduledWidth NumberedPolyTWitness

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def scale_numbered : NumberedPolyTWitness (fun a : Ambient => scheduleScale a.length) :=
  max' (const 3) (log2' (log2' (add (length id') (const 2))))

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
def sparsificationThreshold_numbered :
    NumberedPolyTWitness (fun a : Ambient => sparsificationThreshold a.length) := by
  unfold sparsificationThreshold
  exact (mul (const 256) (mul scale_numbered scale_numbered)).congr
    (fun a => by simp [Nat.pow_two])

end GIR.Complexity

namespace GIR.Complexity.PolyTDFS
open Groundwork PolyTSparsificationSyntax

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def concreteCounter_numbered (leaf : NumberedStepped PolyTLeafRun.geographicLeaf) :
    NumberedStepped sparsifiedCounter :=
  let choose := choice_numbered priority_numbered
  counter_numbered PolyTLeafRun.geographicLeaf leaf
    (start_numbered sparsificationThreshold_numbered normalize_numbered)
    (next_numbered choose (branchFrontier_numbered split_numbered)) choose

end GIR.Complexity.PolyTDFS

namespace GIR.Complexity.ConstructiveHost
open Groundwork GIR.Contract.V1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assembleFromLeaf (leaf : NumberedStepped PolyTLeafRun.geographicLeaf) : Program :=
  assembleMachine (PolyTDFS.concreteCounter_numbered leaf)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem assembleFromLeaf_accepts (leaf : NumberedStepped PolyTLeafRun.geographicLeaf) :
    Accepts (assembleFromLeaf leaf) :=
  assembleMachine_accepts (PolyTDFS.concreteCounter_numbered leaf)

end GIR.Complexity.ConstructiveHost
