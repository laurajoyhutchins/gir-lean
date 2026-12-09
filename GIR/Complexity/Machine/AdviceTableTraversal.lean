import GIR.Complexity.Machine.RetrievalCursorReload
import GIR.Complexity.Machine.ProducerFieldLoader
import GIR.Complexity.Machine.AdviceContributionMachine

/-! Visit every supplied low-order advice record, preserving the query
archive and both signed buckets. The callback admission theorem and
canonical signed finalization remain separate obligations. -/
namespace GIR.Complexity.AdviceTableTraversal
open GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding

def payload (e : Mask × Int) : List Bool :=
  encodeRecords [e.1,binaryNat e.2.natAbs,[decide (e.2 < 0)]]

def records (ks : List Mask) (vs : List Int) : List (List Bool) :=
  (ks.zip vs).map payload

abbrev Data := StructuredProgram.State 21 13
abbrev Code := Cmd 21 13

def coreRegs : Fin 15 → Fin 21 := Fin.castAdd 6
def coreStacks : Fin 6 → Fin 13 := Fin.castAdd 7

def outer : RecordPrograms.Ports 21 13 where
  tag := 18
  present := 19
  found := 20
  source := 7
  payload := 8
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def field : RecordPrograms.Ports 21 13 where
  tag := 15
  present := 16
  found := 17
  source := 9
  payload := 10
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def workPorts : List (Fin 13) := [2,3,4,5,9,10,11]
def reset : Code := ProducerFieldLoader.clearMany 15 16 workPorts
def restore : Code := RetrievalCursorReload.reload 6 5 12 15 16
def unpack : Code :=
  .seq (.call (StackRoutines.transferProgram 8 9 15 16))
  (.seq (ProducerFieldLoader.readField field 4)
  (.seq (ProducerFieldLoader.readField field 2)
  (.seq (ProducerFieldLoader.readField field 11)
  (.seq (RecordPrograms.atom (.pop 9 15 16))
        (RecordPrograms.atom (.pop 11 14 16))))))
def addEntry : Code :=
  liftCommand AdviceContributionMachine.command 4 0 coreRegs coreStacks
def callback : Code := .seq reset (.seq restore (.seq unpack addEntry))
def command : Code := RecordPrograms.iterate outer callback

theorem protected_workPorts :
    ∀ i ∈ workPorts, i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 12 := by decide

theorem traversal_eval (rs : List (List Bool)) (suffix : List Bool)
    (cost : List Bool → Nat) (invariant : Data → Prop)
    (effect : List Bool → Data → Data → Prop) (validPayload : List Bool → Prop)
    (hcontract : RecordPrograms.CallbackContractWithOn outer callback
      (fun _ => false) cost invariant effect validPayload)
    (hrecords : ∀ bits ∈ rs, validPayload bits)
    (base : Data) (hb : invariant base) (v p f : Bool) :
    ∃ n next, n ≤ 3+RecordPrograms.budget cost rs ∧ invariant next ∧
      RecordPrograms.Visits (fun _ => false) effect rs base next ∧
      Eval command n
        (RecordPrograms.state outer base v p f (encodeRecords rs++suffix) [])
        (RecordPrograms.state outer next false true false suffix []) := by
  obtain ⟨n,next,hn,hi,hvis,he⟩ := RecordPrograms.iterate_run_with_on
    outer callback (fun _ => false) cost invariant effect validPayload hcontract
    rs suffix base hrecords hb v p f
  have hany : rs.any (fun _ => false) = false := by
    induction rs <;> simp_all
  have hunread : RecordPrograms.unread (fun _ => false) rs suffix = suffix := by
    induction rs <;> simp_all [RecordPrograms.unread]
  rw [hany,hunread] at he
  exact ⟨n,next,hn,hi,hvis,he⟩

theorem traversal_fold (rs : List (List Bool)) (base next : Data)
    (effect : List Bool → Data → Data → Prop)
    (h : RecordPrograms.Visits (fun _ => false) effect rs base next)
    (measure : Data → Int) (update : Int → List Bool → Int)
    (hstep : ∀ bits a b, effect bits a b → measure b = update (measure a) bits) :
    measure next = rs.foldl update (measure base) :=
  RecordPrograms.Visits.fold_of_false h (by intros; rfl) measure update hstep

#print axioms protected_workPorts
#print axioms traversal_eval
#print axioms traversal_fold
end GIR.Complexity.AdviceTableTraversal
