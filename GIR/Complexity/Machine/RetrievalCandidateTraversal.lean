import GIR.Complexity.Machine.RetrievalFactorFold
import GIR.Complexity.Machine.ProducerFieldLoader
import GIR.Complexity.Machine.RetrievalCandidateWorkspace
import GIR.Complexity.Machine.RetrievalCandidateArchive
import GIR.Complexity.Machine.RetrievalCandidateUnpack
import GIR.Complexity.Machine.RetrievalCandidateAssignment
import GIR.Complexity.Machine.RetrievalCandidatePreparation

/-! The fixed candidate-record traversal. The outer list contains physical
records with three fields: mask bits, canonical address word, and unary
variable index. The current assignment is a physical forward bit archive;
lookup is an actual bounded-index scan, not a supplied selection flag.
A full callback qualification still must establish the exact loading,
reset and all-prefix admission contract of this command. -/
namespace GIR.Complexity.RetrievalCandidateTraversal
open GIR.Algebra GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding

structure Candidate where
  mask : Mask
  address : List Nat
  varId : Nat

def Candidate.payload (t : Candidate) : List Bool :=
  encodeRecords [t.mask,InsertionKeyMachine.keyPayload t.address,
    List.replicate t.varId true]

def candidates (p : Placement) (b : List Slot) : List Candidate :=
  b.map fun t => ⟨t.mask,p.variables[t.edge.2]!,t.edge.2⟩

def term (s : Mask) (d : Nat) (pred : List Nat) (axis : Nat) (remote : Bool)
    (x : Nat → Bool) (t : Candidate) : Option (Exponent × Int) :=
  let c := GIR.Linear.coefficient s t.mask d
  let e := mismatches pred t.address
  if c == 0 then none
  else if ((e[axis]! != 0) == remote) && x t.varId then some (e,c) else none

theorem candidates_terms (p : Placement) (d : Nat) (s : Slot) (b : List Slot)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) :
    (candidates p b).filterMap (term s.mask d p.predicates[s.edge.1]! axis remote x) =
      RetrievalFactorFold.rawTerms p d s b axis remote x := by
  induction b with
  | nil => rfl
  | cons t b ih =>
    simp only [candidates,List.map_cons,List.filterMap_cons,term,
      RetrievalFactorFold.rawTerms] at ih ⊢
    rw [ih]

def coreRegs : Fin 34 → Fin 42 := Fin.castAdd 8
def coreStacks : Fin 36 → Fin 48 := Fin.castAdd 12
theorem coreRegs_inj : Function.Injective coreRegs := Fin.castAdd_injective 34 8
theorem coreStacks_inj : Function.Injective coreStacks := Fin.castAdd_injective 36 12

def outer : RecordPrograms.Ports 42 48 where
  tag := 37
  present := 38
  found := 39
  source := 44
  payload := 45
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def emit : Code :=
  liftCommand RetrievalCandidateMachine.command 5 24 coreRegs coreStacks

def callback : Code :=
  .seq prepareRecord emit

def command : Code := RecordPrograms.iterate outer callback

/-- Actual static iterator trace, conditional only on qualification of
the exact callback above on admitted candidate records. The iterator
cannot stop early, and its measured budget includes physical parsing. -/
theorem traversal_eval (records : List (List Bool)) (suffix : List Bool)
    (cost : List Bool → Nat) (invariant : Data → Prop)
    (effect : List Bool → Data → Data → Prop) (validPayload : List Bool → Prop)
    (hcontract : RecordPrograms.CallbackContractWithOn outer callback
      (fun _ => false) cost invariant effect validPayload)
    (hrecords : ∀ bits ∈ records, validPayload bits)
    (base : Data) (hb : invariant base) (v p f : Bool) :
    ∃ n next, n ≤ 3+RecordPrograms.budget cost records ∧ invariant next ∧
      RecordPrograms.Visits (fun _ => false) effect records base next ∧
      Eval command n
        (RecordPrograms.state outer base v p f (encodeRecords records++suffix) [])
        (RecordPrograms.state outer next false true false suffix []) := by
  obtain ⟨n,next,hn,hi,hvis,he⟩ := RecordPrograms.iterate_run_with_on
    outer callback (fun _ => false) cost invariant effect validPayload hcontract
    records suffix base hrecords hb v p f
  have hany : records.any (fun _ => false) = false := by
    induction records <;> simp_all
  have hunread : RecordPrograms.unread (fun _ => false) records suffix = suffix := by
    induction records <;> simp_all [RecordPrograms.unread]
  rw [hany,hunread] at he
  exact ⟨n,next,hn,hi,hvis,he⟩

/-- The exact reverse collector effect follows from the ordered traversal,
with no permutation or duplicate-removal assumption. -/
theorem traversal_fold (records : List (List Bool)) (base next : Data)
    (effect : List Bool → Data → Data → Prop)
    (h : RecordPrograms.Visits (fun _ => false) effect records base next)
    (measure : Data → List (List Bool)) (update : List (List Bool) → List Bool → List (List Bool))
    (hstep : ∀ bits a b, effect bits a b → measure b = update (measure a) bits) :
    measure next = records.foldl update (measure base) :=
  RecordPrograms.Visits.fold_of_false h (by intros; rfl) measure update hstep

#print axioms candidates_terms
#print axioms protected_workPorts
#print axioms traversal_eval
#print axioms traversal_fold
end GIR.Complexity.RetrievalCandidateTraversal
