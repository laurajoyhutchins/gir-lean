import GIR.Complexity.Machine.RetrievalFactorAdmission
import GIR.Complexity.Machine.ProducerFieldSequence

/-! Prepared packet -> actual factor machine ports. The packet contains
raw masks, addresses, assignment and advice records; it contains no
retrieval coefficient, selected term, or final polynomial. The two
unused global stack slots are the packet source and reader scratch. -/
namespace GIR.Complexity.RetrievalFactorProducer
open GIR.Algebra GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open RetrievalCandidateTraversal (Candidate)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def loaderPorts : RecordPrograms.Ports 142 123 where
  source := 81
  payload := 122
  tag := 115
  present := 116
  found := 114
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

/-- Static destination sequence. Both unary widths and the two copies
of the mask are explicit packet fields; their production is charged at
the upstream preparation boundary, not hidden by this loader. -/
def packetPorts : List (Fin 123) :=
  [0,10,36,49,52,55,93,94,95,96,97,101,105,106,111,112,118,121]

def packetFields (s : Mask) (d W : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (entries : List Candidate)
    (vs : List Int) : List (Fin 123 × List Bool) :=
  [(0,[false]),(10,[false]),(36,[false]),(49,[false]),
   (52,List.replicate W true),(55,[false]),
   (93,s),(94,List.replicate d true),(95,InsertionKeyMachine.keyPayload xs),
   (96,List.replicate axis true),(97,assignment),
   (101,encodeRecords (entries.map Candidate.payload)),
   (105,[false]),(106,[false]),(111,s),
   (112,encodeRecords (AdviceTableTraversal.records (hintKeys s.length d) vs)),
   (118,List.replicate W true),(121,[remote])]

def packet (s : Mask) (d W : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (entries : List Candidate)
    (vs : List Int) : List Bool :=
  encodeRecords ((packetFields s d W xs axis remote assignment entries vs).map Prod.snd)

theorem packet_ports (s : Mask) (d W : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (entries : List Candidate) (vs : List Int) :
    (packetFields s d W xs axis remote assignment entries vs).map Prod.fst = packetPorts := rfl

theorem packetPorts_nodup : packetPorts.Nodup := by decide
theorem packetPorts_disjoint : ∀ i ∈ packetPorts,
    i ≠ loaderPorts.source ∧ i ≠ loaderPorts.payload := by decide

def loadPacket : Code := ProducerFieldLoader.loadFields loaderPorts packetPorts
def atom (a : StructuredProgram.Atom 142 123) : Code := .base (.atom a)
def finishLoad : Code :=
  .seq (atom (.pop 81 115 116))
    (.seq (atom (.pop 121 (candidateRegs 32) 116))
      (.seq (atom (.set 65 false)) (.seq (atom (.set 66 true)) (atom (.set 67 false)))))
def preparePacket : Code := .seq loadPacket finishLoad
def packetCommand : Code := .seq preparePacket command

theorem loadPacket_eval (s : Mask) (d W : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (entries : List Candidate) (vs : List Int)
    (a : Data) (suffix : List Bool)
    (hsrc : a.stacks 81 = packet s d W xs axis remote assignment entries vs ++ suffix)
    (hclean : ∀ i : Fin 123, i ≠ 81 → a.stacks i = []) :
    let fields := packetFields s d W xs axis remote assignment entries vs
    ∃ b, Eval loadPacket (ProducerFieldLoader.loadCost fields) a b ∧
      b.stacks 81 = [false]++suffix ∧ b.stacks 122 = [] ∧
      (∀ e ∈ fields, b.stacks e.1 = e.2) ∧
      (∀ i : Fin 123, i ≠ 81 → i ∉ packetPorts → b.stacks i = []) := by
  let fs := packetFields s d W xs axis remote assignment entries vs
  have hports : fs.map Prod.fst = packetPorts := rfl
  have hdis : ∀ e ∈ fs, e.1 ≠ loaderPorts.source ∧ e.1 ≠ loaderPorts.payload := by
    intro e he
    apply packetPorts_disjoint
    rw [← hports]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  obtain ⟨b,he,hs,hp,hfields,hframe,_⟩ :=
    ProducerFieldLoader.loadFields_eval loaderPorts fs a suffix hsrc
      (hclean 122 (by decide)) (hports ▸ packetPorts_nodup)
      hdis (fun e he => hclean e.1 (hdis e he).1)
  rw [hports] at he
  refine ⟨b,he,hs,hp,hfields,?_⟩
  intro i hi hm
  by_cases h : i = 122
  · subst i; exact hp
  · exact (hframe i hi h (by rw [hports]; exact hm)).trans (hclean i hi)

/-- Consume the physical end tag and remote bit, then initialize the
collision parser controls. No computed state is installed semantically. -/
theorem finishLoad_eval (a : Data) (remote : Bool) (suffix : List Bool)
    (h81 : a.stacks 81 = [false]++suffix) (h121 : a.stacks 121 = [remote]) :
    ∃ b, Eval finishLoad 5 a b ∧
      b.stacks 81 = suffix ∧ b.stacks 121 = [] ∧
      (∀ i : Fin 123, i ≠ 81 → i ≠ 121 → b.stacks i = a.stacks i) ∧
      b.regs (candidateRegs 32) = remote ∧
      b.regs 65 = false ∧ b.regs 66 = true ∧ b.regs 67 = false := by
  let c := (StructuredProgram.Atom.pop (81 : Fin 123) (115 : Fin 142) 116).eval a
  let d := (StructuredProgram.Atom.pop (121 : Fin 123) (candidateRegs 32) 116).eval c
  let e := (StructuredProgram.Atom.set (65 : Fin 142) false : StructuredProgram.Atom 142 123).eval d
  let f := (StructuredProgram.Atom.set (66 : Fin 142) true : StructuredProgram.Atom 142 123).eval e
  let b := (StructuredProgram.Atom.set (67 : Fin 142) false : StructuredProgram.Atom 142 123).eval f
  refine ⟨b, (Eval.base (.atom _ a)).seq ((Eval.base (.atom _ c)).seq
    ((Eval.base (.atom _ d)).seq ((Eval.base (.atom _ e)).seq (Eval.base (.atom _ f))))),?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp [b,f,e,d,c,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,h81,h121,candidateRegs]
  · intro i hi hj
    simp [hi,hj]

/-- Complete loader endpoint on actual encoded packet, preserving all
non-packet fields as empty. The source suffix is not overwritten. -/
theorem preparePacket_eval (s : Mask) (d W : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (entries : List Candidate) (vs : List Int)
    (a : Data) (suffix : List Bool)
    (hsrc : a.stacks 81 = packet s d W xs axis remote assignment entries vs ++ suffix)
    (hclean : ∀ i : Fin 123, i ≠ 81 → a.stacks i = []) :
    let fields := packetFields s d W xs axis remote assignment entries vs
    ∃ b, Eval preparePacket (ProducerFieldLoader.loadCost fields+5) a b ∧
      b.stacks 81 = suffix ∧ b.stacks 121 = [] ∧
      (∀ e ∈ fields, e.1 ≠ 121 → b.stacks e.1 = e.2) ∧
      (∀ i : Fin 123, i ≠ 81 → i ∉ packetPorts → b.stacks i = []) ∧
      b.regs (candidateRegs 32) = remote ∧
      b.regs 65 = false ∧ b.regs 66 = true ∧ b.regs 67 = false := by
  obtain ⟨c,hc,h81,_,hfields,hzero⟩ :=
    loadPacket_eval s d W xs axis remote assignment entries vs a suffix hsrc hclean
  have h121 : c.stacks 121 = [remote] := hfields (121,[remote]) (by simp [packetFields])
  obtain ⟨b,hb,hs,hr,hframe,hremote,h65,h66,h67⟩ := finishLoad_eval c remote suffix h81 h121
  refine ⟨b,hc.seq hb,hs,hr,?_,?_,hremote,h65,h66,h67⟩
  · intro e he hne
    have hp := packetPorts_disjoint e.1 (by
      rw [← packet_ports s d W xs axis remote assignment entries vs]
      exact List.mem_map.mpr ⟨e,he,rfl⟩)
    exact (hframe e.1 hp.1 hne).trans (hfields e he)
  · intro i hi hnot
    have hne : i ≠ 121 := by intro h; apply hnot; simp [h,packetPorts]
    exact (hframe i hi hne).trans (hzero i hi hnot)

#print axioms loadPacket_eval
#print axioms finishLoad_eval
#print axioms preparePacket_eval
end GIR.Complexity.RetrievalFactorProducer
