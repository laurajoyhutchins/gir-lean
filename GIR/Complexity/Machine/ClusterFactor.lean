import GIR.Complexity.Machine.ClausePacket

/-! One tagged cluster factor packet. Clause packets and remote incidence
packets enter the same physical product loop in their original order.
The remote branch reuses the admitted retrieval kernel. -/
namespace GIR.Complexity.ClusterFactor
open GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open PolynomialAssembly.Fold (word)
abbrev Data := ClauseAssembly.Data
abbrev Code := ClauseAssembly.Code

inductive Job where
  | clause (literals : List LiteralProducer.Job)
  | remote (retrieval : RetrievalFactorStream.Job)

def remoteJob (j : RetrievalFactorStream.Job) : RetrievalFactorStream.Job := {j with remote := true}
def payload (k : Nat) (p : Prepared) : Job → List Bool
  | .clause js => false :: ClausePacket.jobPayload k p js
  | .remote j => true :: RetrievalFactorStream.jobPayload p (remoteJob j)
def value (k : Nat) (p : Prepared) : Job → Poly
  | .clause js => ClausePacket.jobValue k p js
  | .remote j => RetrievalAssembly.jobPoly p (remoteJob j)
def cost (k H : Nat) (p : Prepared) : Job → Nat
  | .clause js => 2+ClausePacket.jobCost k H p js
  | .remote j => 3+RetrievalFactorStream.jobCost k H p (remoteJob j)

def remoteRegs : Fin 142 → Fin 297 := Fin.castAdd 155
def remoteStacks (i : Fin 123) : Fin 239 :=
  if i = 81 then ClausePacket.inputPort
  else if i = 0 then ClausePacket.outputPort else Fin.castAdd 116 i
theorem remoteRegs_inj : Function.Injective remoteRegs := Fin.castAdd_injective 142 155
theorem remoteStacks_inj : Function.Injective remoteStacks := by
  intro i j h
  have hv := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  by_cases h1 : i = 81 <;> by_cases h2 : j = 81 <;>
    by_cases h3 : i = 0 <;> by_cases h4 : j = 0 <;>
    simp_all [remoteStacks,ClausePacket.inputPort,ClausePacket.outputPort,
      ClauseAssembly.affineStacks,ClauseAssembly.affineAliases,MachineComposition.stackMap] <;>
    first | rfl | omega | exact Fin.ext (by omega)

def readTag : Code := .base (.atom (.pop ClausePacket.inputPort 296 295))
def remoteCommand : Code := liftCommand RetrievalFactorProducer.packetCommand 81 0 remoteRegs remoteStacks
def command : Code := .seq readTag (.ite 296 remoteCommand ClausePacket.command)

theorem readTag_eval (a : Data) (b : Bool) (bits : List Bool)
    (hs : a.stacks ClausePacket.inputPort = b::bits) :
    ∃ c, Eval readTag 1 a c ∧ c.regs 296 = b ∧ c.stacks ClausePacket.inputPort = bits ∧
      (∀ i : Fin 239, i ≠ ClausePacket.inputPort → c.stacks i = a.stacks i) := by
  let c := (StructuredProgram.Atom.pop ClausePacket.inputPort (296 : Fin 297) 295).eval a
  refine ⟨c,.base (.atom _ _),?_,?_,?_⟩
  · simp [c,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,hs]
  · simp [c,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,hs]
  · intro i hi
    simp [c,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,hi]

/-- Physical tagged dispatch. No remote factor archive is supplied by the caller. -/
theorem command_eval (tag : Bool) (bits : List Bool) (q : Poly) (T : Nat) (a : Data)
    (hs : a.stacks ClausePacket.inputPort = tag::bits)
    (hz : ∀ i : Fin 239, i ≠ ClausePacket.inputPort → a.stacks i = [])
    (hc : tag = false → ∀ b : Data, b.stacks ClausePacket.inputPort = bits →
      (∀ i : Fin 239, i ≠ ClausePacket.inputPort → b.stacks i = []) →
      ∃ t z, Eval ClausePacket.command t b z ∧ t ≤ T ∧ z.stacks ClausePacket.outputPort = word q)
    (hr : tag = true → ∀ b : RetrievalFactorProducer.Data, b.stacks 81 = bits →
      (∀ i : Fin 123, i ≠ 81 → b.stacks i = []) →
      ∃ t z, Eval RetrievalFactorProducer.packetCommand t b z ∧ t ≤ T ∧ z.stacks 0 = word q) :
    ∃ t b, Eval command t a b ∧ t ≤ T+3 ∧ b.stacks ClausePacket.outputPort = word q := by
  obtain ⟨c,he,hflag,hinput,hframe⟩ := readTag_eval a tag bits hs
  have hclean (i : Fin 239) (hi : i ≠ ClausePacket.inputPort) : c.stacks i = [] :=
    (hframe i hi).trans (hz i hi)
  cases tag
  · obtain ⟨t,z,hz',ht,hout⟩ := hc rfl c hinput hclean
    exact ⟨_,z,he.seq (Eval.ite_false hflag hz'),by omega,hout⟩
  · let b := projectState remoteRegs remoteStacks c
    have hi : b.stacks 81 = bits := hinput
    have hblank (i : Fin 123) (hne : i ≠ 81) : b.stacks i = [] :=
      hclean (remoteStacks i) (fun h => hne (remoteStacks_inj h))
    obtain ⟨t,z,hz',ht,hout⟩ := hr rfl b hi hblank
    let d := embedState remoteRegs remoteStacks c z
    have hd := eval_liftCommand_from_state RetrievalFactorProducer.packetCommand 81 0
      remoteRegs remoteStacks c remoteRegs_inj remoteStacks_inj hz'
    exact ⟨_,d,he.seq (Eval.ite_true hflag hd),by omega,
      (embedState_stack remoteRegs remoteStacks c z remoteStacks_inj 0).trans hout⟩

def jobs (clauses : List (List LiteralProducer.Job)) (remotes : List RetrievalFactorStream.Job) : List Job :=
  clauses.map Job.clause ++ remotes.map Job.remote

theorem jobs_value (k : Nat) (p : Prepared) (clauses : List (List LiteralProducer.Job))
    (remotes : List RetrievalFactorStream.Job) :
    (jobs clauses remotes).map (value k p) =
      clauses.map (ClausePacket.jobValue k p) ++
        remotes.map (fun j => RetrievalAssembly.jobPoly p (remoteJob j)) := by
  simp [jobs,List.map_map,Function.comp_def,value]

/-- Both branches have the same resource interface; one product over the
ordered concatenation needs no second accumulator or multiplication pass. -/
theorem product_eval (W D A : Nat) (js : List Job)
    (packet : Job → List Bool) (factor : Job → Poly) (budget : Job → Nat)
    (hkernel : ∀ j ∈ js, ∀ a : Data, a.stacks ClausePacket.inputPort = packet j →
      (∀ i : Fin 239, i ≠ ClausePacket.inputPort → a.stacks i = []) →
      ∃ t b, Eval command t a b ∧ t ≤ budget j ∧ b.stacks ClausePacket.outputPort = word (factor j))
    (hf : ∀ j ∈ js, KeysWithin (BoundedKey W D) (factor j) ∧
      (keys (factor j)).Nodup ∧ coefficientMass (factor j) ≤ 2^A)
    (a : FusedPolynomialProducer.Data 297 239)
    (ha : FusedPolynomialProducer.invariant W a (scalar W 1))
    (suffix : List Bool) (v pr found : Bool) :=
  FusedPolynomialProducer.product_eval command ClausePacket.inputPort ClausePacket.outputPort
    W D A js packet factor budget hkernel hf a ha suffix v pr found

#print axioms command_eval
#print axioms jobs_value
end GIR.Complexity.ClusterFactor
