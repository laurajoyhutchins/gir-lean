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
  | .clause js => 3+ClausePacket.jobCost k H p js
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


def admittedJob (p : Prepared) (n k D : Nat) : Job → Prop
  | .clause js => js.length ≤ D ∧
      ∀ j ∈ js, RetrievalFactorStream.admittedJob p n k (LiteralProducer.localJob j)
  | .remote j => 1 ≤ D ∧ RetrievalFactorStream.admittedJob p n k (remoteJob j)

theorem placed_job_eval (g k n d H D : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hcolor : g ≤ 2^H)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) (j : Job)
    (hj : admittedJob (prepare (place g k n (f.map (List.map Prod.fst))) d f) n k D j) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    KeysWithin (BoundedKey (2*k) D) (value k p j) ∧
      (keys (value k p j)).Nodup ∧ coefficientMass (value k p j) ≤ 2^((4*k+2)*D+1) ∧
      (∀ a : Data, a.stacks ClausePacket.inputPort = payload k p j →
        (∀ i : Fin 239, i ≠ ClausePacket.inputPort → a.stacks i = []) →
        ∃ t b, Eval command t a b ∧ t ≤ cost k H p j ∧
          b.stacks ClausePacket.outputPort = word (value k p j)) := by
  let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
  cases j with
  | clause js =>
    obtain ⟨hsize,hjs⟩ := hj
    obtain ⟨hk,hn,hm⟩ := ClausePacket.jobValue_admitted g k n d H f hg hcolor hv js hjs
    refine ⟨?_,hn,hm.trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (Nat.mul_le_mul_left (4*k+2) hsize) 1)),?_⟩
    · intro e he
      have h := hk e he
      exact ⟨h.1,fun x hx => (h.2 x hx).trans hsize⟩
    · intro a hs hz
      have h := command_eval false (ClausePacket.jobPayload k p js) (ClausePacket.jobValue k p js)
        (ClausePacket.jobCost k H p js) a hs hz (by
          intro _ b hb hc
          obtain ⟨t,z,he,ht,hout,_,_,_⟩ := ClausePacket.placed_job_eval g k n d H f
            hg hcolor hv js hjs b hb hc
          exact ⟨t,z,he,ht,hout⟩) (by intro h; contradiction)
      simpa [cost,p,value,Nat.add_comm] using h
  | remote j =>
    obtain ⟨hsize,hj⟩ := hj
    let l := remoteJob j
    have hjob := hj
    obtain ⟨hi,ha,hx,he⟩ := hj
    obtain ⟨_,_,_,hside⟩ := RetrievalFactorProducer.placed_incidence_admission
      g k n d l.axis H f hg hcolor hv ha l.assignment hx l.advice he l.incidence hi
    obtain ⟨hq,hm,_,hv'⟩ := hside true
    let terms := (RetrievalCandidateTraversal.candidates p.placement p.blocks[l.incidence.copy]!).filterMap
      (RetrievalCandidateTraversal.term l.incidence.mask d p.placement.predicates[l.incidence.edge.1]!
        l.axis true (fun v => l.assignment[v]!))
    have hvalue : add (scalar (2*k) 0) terms = RetrievalAssembly.jobPoly p l := by
      simpa only [RetrievalAssembly.jobPoly,l,remoteJob,if_true,terms] using hv'
    have hkey : KeysWithin (BoundedKey (2*k) 1) (RetrievalAssembly.jobPoly p l) := by
      rw [← hvalue]
      exact keysWithin_add _ _ _ (scalar_support _ _ _) hq
    have hnodup : (keys (RetrievalAssembly.jobPoly p l)).Nodup := by
      rw [← hvalue]
      exact keys_add_nodup _ _ (scalar_keys_nodup _ _)
    have hmass : coefficientMass (RetrievalAssembly.jobPoly p l) ≤ 2^(4*k+1) := by
      rw [← hvalue]
      exact (coefficientMass_add _ _).trans (by simpa only [if_true,terms] using hm)
    refine ⟨?_,hnodup,hmass.trans (Nat.pow_le_pow_right (by decide) ?_),?_⟩
    · intro e he
      have h := hkey e he
      exact ⟨h.1,fun x hx => (h.2 x hx).trans hsize⟩
    · have h := Nat.mul_le_mul_left (4*k+2) hsize
      simp only [Nat.mul_one] at h
      omega
    · intro a hs hz
      have h := command_eval true (RetrievalFactorStream.jobPayload p l)
        (RetrievalAssembly.jobPoly p l) (RetrievalFactorStream.jobCost k H p l) a hs hz
        (by intro h; contradiction) (by
          intro _ b hb hc
          obtain ⟨t,z,he,ht,hout⟩ := RetrievalFactorStream.placed_job_eval g k n d H f
            hg hcolor hv l hjob b hb hc
          exact ⟨t,z,he,ht,hout.trans (RetrievalAssembly.jobResult_word p l)⟩)
      simpa [cost,p,l,value,Nat.add_comm] using h

/-- Complete cluster factor multiplication, in the prescribed
clause-then-remote order. Only packet preparation and admission remain
as inputs; no factor polynomial is preloaded. -/
theorem placed_product_eval (g k n d H D : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hcolor : g ≤ 2^H)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (js : List Job)
    (hj : ∀ j ∈ js, admittedJob (prepare (place g k n (f.map (List.map Prod.fst))) d f) n k D j)
    (a : FusedPolynomialProducer.Data 297 239)
    (ha : FusedPolynomialProducer.invariant (2*k) a (scalar (2*k) 1))
    (suffix : List Bool) (v pr found : Bool) :=
  let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
  FusedPolynomialProducer.product_eval command ClausePacket.inputPort ClausePacket.outputPort
    (2*k) D ((4*k+2)*D+1) js (payload k p) (value k p) (cost k H p)
    (fun j hj' => (placed_job_eval g k n d H D f hg hcolor hv j (hj j hj')).2.2.2)
    (fun j hj' =>
      let h := placed_job_eval g k n d H D f hg hcolor hv j (hj j hj')
      ⟨h.1,h.2.1,h.2.2.1⟩) a ha suffix v pr found

#print axioms placed_job_eval
#print axioms placed_product_eval

#print axioms command_eval
#print axioms jobs_value
end GIR.Complexity.ClusterFactor
