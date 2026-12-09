import GIR.Complexity.Machine.RetrievalFactorAdmission
import GIR.Complexity.Machine.ProducerFieldSequence

/-! Prepared packet -> actual factor machine ports. The packet contains
raw masks, addresses, assignment and advice records; it contains no
retrieval coefficient, selected term, or final polynomial. The two
unused global stack slots are the packet source and reader scratch. -/
namespace GIR.Complexity.RetrievalFactorProducer
open GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme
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
      (hclean 122 (by decide)) (by rw [hports]; exact packetPorts_nodup)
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


/-- Bind the exact loader endpoint to all three existing machine
interfaces. The source packet, not an existential preloaded polynomial,
supplies the initial archives and empty sparse representation. -/
theorem packetCommand_eval
    (S W B d : Nat) (s : Mask) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (entries : List Candidate)
    (vs : List Int) (a : Data) (suffix : List Bool)
    (hsrc : a.stacks 81 = packet s d W xs axis remote assignment entries vs ++ suffix)
    (hclean : ∀ i : Fin 123, i ≠ 81 → a.stacks i = [])
    (hadm : ∀ t ∈ entries, RetrievalCandidateTraversal.admitted S s d xs axis assignment t)
    (hl : (hintKeys s.length d).length = vs.length)
    (hadviceMass : AdviceConstant.mass ((hintKeys s.length d).zip vs) ≤ 2^B)
    (hq : KeysWithin (BoundedKey W 1)
      (entries.filterMap (RetrievalCandidateTraversal.term s d xs axis remote
        (fun i => assignment[i]!))))
    (hm : coefficientMass (scalar W (if remote then 0 else GIR.Linear.constant s d
      (lookup (hintKeys s.length d) vs))) +
      coefficientMass (entries.filterMap (RetrievalCandidateTraversal.term s d xs axis remote
        (fun i => assignment[i]!))) ≤ 2^B) :
    let z := GIR.Linear.constant s d (lookup (hintKeys s.length d) vs)
    let p := scalar W (if remote then 0 else z)
    let q := entries.filterMap (RetrievalCandidateTraversal.term s d xs axis remote
      (fun i => assignment[i]!))
    ∃ n b next, Eval packetCommand n a b ∧
      n ≤ ProducerFieldLoader.loadCost (packetFields s d W xs axis remote assignment entries vs)+5+
        factorAllowance S W 1 B d s xs axis remote assignment entries vs z q ∧
      MeasuredPolynomialProduct.ready q next (add p q) ∧
      RetrievalCollisionFold.rowView (collisionView b) =
        RecordPrograms.state PairReplay.outer next false true false [] [] ∧
      (collisionView b).stacks 52 = List.replicate W true := by
  obtain ⟨c,hc,_,h121,hfields,hzero,hremote,h65,h66,h67⟩ :=
    preparePacket_eval s d W xs axis remote assignment entries vs a suffix hsrc hclean
  have field (j : Fin 123) (bits : List Bool)
      (hj : (j,bits) ∈ packetFields s d W xs axis remote assignment entries vs)
      (hne : j ≠ 121) : c.stacks j = bits := hfields (j,bits) hj hne
  have h0 : c.stacks 0 = [false] := field 0 _ (by simp [packetFields]) (by decide)
  have h10 : c.stacks 10 = [false] := field 10 _ (by simp [packetFields]) (by decide)
  have h36 : c.stacks 36 = [false] := field 36 _ (by simp [packetFields]) (by decide)
  have h49 : c.stacks 49 = [false] := field 49 _ (by simp [packetFields]) (by decide)
  have h52 : c.stacks 52 = List.replicate W true := field 52 _ (by simp [packetFields]) (by decide)
  have h55 : c.stacks 55 = [false] := field 55 _ (by simp [packetFields]) (by decide)
  have h93 : c.stacks 93 = s := field 93 _ (by simp [packetFields]) (by decide)
  have h94 : c.stacks 94 = List.replicate d true := field 94 _ (by simp [packetFields]) (by decide)
  have h95 : c.stacks 95 = InsertionKeyMachine.keyPayload xs :=
    field 95 _ (by simp [packetFields]) (by decide)
  have h96 : c.stacks 96 = List.replicate axis true := field 96 _ (by simp [packetFields]) (by decide)
  have h97 : c.stacks 97 = assignment := field 97 _ (by simp [packetFields]) (by decide)
  have h101 : c.stacks 101 = encodeRecords (entries.map Candidate.payload) :=
    field 101 _ (by simp [packetFields]) (by decide)
  have h105 : c.stacks 105 = [false] := field 105 _ (by simp [packetFields]) (by decide)
  have h106 : c.stacks 106 = [false] := field 106 _ (by simp [packetFields]) (by decide)
  have h111 : c.stacks 111 = s := field 111 _ (by simp [packetFields]) (by decide)
  have h112 : c.stacks 112 = encodeRecords (AdviceTableTraversal.records (hintKeys s.length d) vs) :=
    field 112 _ (by simp [packetFields]) (by decide)
  have h118 : c.stacks 118 = List.replicate W true := field 118 _ (by simp [packetFields]) (by decide)
  let base := candidateView c
  let av := AdviceScalarRecordBridge.adviceView (scalarView c)
  have hframe : RetrievalCandidateTraversal.frame S s d xs axis remote assignment base := by
    refine ⟨h93,h94,h95,h96,h97,hzero 100 (by decide) (by decide),hremote,?_⟩
    intro j hj
    have hwork : base.stacks j = [] := by
      fin_cases j <;> simp [RetrievalCandidateTraversal.workPorts] at hj <;>
        (change c.stacks _ = []; exact hzero _ (by decide) (by decide))
    simp [hwork]
  have hstart : candidateView c = RecordPrograms.state RetrievalCandidateTraversal.outer
      base (base.regs 37) (base.regs 38) (base.regs 39)
        (encodeRecords (entries.map Candidate.payload)++[]) [] := by
    symm
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · simpa only [List.append_nil] using h101
    · exact hzero 102 (by decide) (by decide)
  have hadvice : av = RecordPrograms.state AdviceTableTraversal.outer
      (AdviceTableTraversal.clean av.regs ⟨0,0⟩ s [] [])
      (av.regs 18) (av.regs 19) (av.regs 20)
      (encodeRecords (AdviceTableTraversal.records (hintKeys s.length d) vs)++[]) [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j
      fin_cases j <;> simp [RecordPrograms.state,AdviceTableTraversal.outer,
        AdviceTableTraversal.clean,AdviceTableTraversal.work]
    · funext j
      fin_cases j <;> simp [RecordPrograms.state,AdviceTableTraversal.outer,
        AdviceTableTraversal.clean,AdviceTableTraversal.work] <;>
        first
        | exact h105
        | exact h106
        | exact h111
        | exact h112
        | exact hzero _ (by decide) (by decide)
  have hready : MeasuredPolynomialProduct.ready [] (RetrievalCollisionFold.rowView (collisionView c)) [] := by
    refine ⟨⟨h0,h10,?_,h36,?_⟩,
      hzero 35 (by decide) (by decide),hzero 24 (by decide) (by decide),
      hzero 46 (by decide) (by decide),hzero 47 (by decide) (by decide),
      hzero 48 (by decide) (by decide),h49,hzero 50 (by decide) (by decide)⟩
    · intro j hj hne hne'
      fin_cases j <;> simp at hj hne hne' <;>
        (change c.stacks _ = []; exact hzero _ (by decide) (by decide))
    · intro j hj hne hne' hne''
      fin_cases j <;> simp at hj hne hne' hne'' <;>
        (change c.stacks _ = []; exact hzero _ (by decide) (by decide))
  obtain ⟨n,b,next,he,hn,hout,hrow,hwidth,_,_,_,_⟩ :=
    command_eval S W 1 B d s xs axis remote assignment entries vs av.regs base [] []
      (base.regs 37) (base.regs 38) (base.regs 39) (av.regs 18) (av.regs 19) (av.regs 20)
      c hstart hframe h55 hadm hl hadviceMass hadvice h118
      (hzero 119 (by decide) (by decide)) (hzero 120 (by decide) (by decide)) h121
      hready h52 (hzero 53 (by decide) (by decide)) (hzero 54 (by decide) (by decide))
      (hzero 56 (by decide) (by decide)) h65 h66 h67
      (scalar_support W 1 _) (scalar_keys_nodup W _) hq hm
  have htail : (collisionView c).stacks 51 = [] := hzero 51 (by decide) (by decide)
  rw [htail] at hrow
  exact ⟨_,b,next,hc.seq he,by omega,hout,hrow,hwidth.trans h52⟩


/-- Exact packet selected by the incidence's own copy and edge indices.
This is a reference serialization of prepared input, not an uncharged
implementation of the upstream CNF-to-packet generator. -/
def incidencePacket (p : Prepared) (eta : Hints) (i : Incidence) (axis : Nat)
    (remote : Bool) (assignment : List Bool) : List Bool :=
  packet i.mask p.d (2*p.placement.k) p.placement.predicates[i.edge.1]! axis remote
    assignment (RetrievalCandidateTraversal.candidates p.placement p.blocks[i.copy]!) eta[i.copy]!

/-- Public geographic factor boundary. The actual packet command
consumes the canonical serialized incidence and produces its exact sparse
linear factor on stack zero. All semantic arithmetic and candidate
admission hypotheses follow from placement and enumerated advice. The
input is still a prepared packet; constructing it from raw CNF is separate. -/
theorem placed_packet_eval (g k n d axis H : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hcolor : g ≤ 2^H)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (ha : axis < 2*k) (assignment : List Bool) (hx : assignment.length = n)
    (eta : List Int)
    (he : eta ∈ adviceVectors
      (hintDomains (prepare (place g k n (f.map (List.map Prod.fst))) d f)))
    (i : Incidence)
    (hi : i ∈ (prepare (place g k n (f.map (List.map Prod.fst))) d f).incidences)
    (remote : Bool) (a : Data) (suffix : List Bool)
    (hsrc : let prep := prepare (place g k n (f.map (List.map Prod.fst))) d f
      a.stacks 81 = incidencePacket prep
        (unpack prep.keys.length prep.blocks.length eta) i axis remote assignment ++ suffix)
    (hclean : ∀ j : Fin 123, j ≠ 81 → a.stacks j = []) :
    let p := place g k n (f.map (List.map Prod.fst))
    let prep := prepare p d f
    let hints := unpack prep.keys.length prep.blocks.length eta
    let xs := p.predicates[i.edge.1]!
    let es := RetrievalCandidateTraversal.candidates p prep.blocks[i.copy]!
    let vs := hints[i.copy]!
    let z := GIR.Linear.constant i.mask d (lookup (hintKeys i.mask.length d) vs)
    let q := es.filterMap (RetrievalCandidateTraversal.term i.mask d xs axis remote
      (fun j => assignment[j]!))
    ∃ t b, Eval packetCommand t a b ∧
      t ≤ ProducerFieldLoader.loadCost (packetFields i.mask d (2*k) xs axis remote assignment es vs)+5+
        factorAllowance (uniformScratch (2*k) (H+1) d) (2*k) 1 (4*k+1) d
          i.mask xs axis remote assignment es vs z q ∧
      b.stacks 0 = encodeRecords (InsertionRecordIterator.records
        (linearPart prep hints axis remote i (fun j => assignment[j]!))) ∧
      b.stacks 52 = List.replicate (2*k) true := by
  let p := place g k n (f.map (List.map Prod.fst))
  let prep := prepare p d f
  let hints := unpack prep.keys.length prep.blocks.length eta
  let xs := p.predicates[i.edge.1]!
  let es := RetrievalCandidateTraversal.candidates p prep.blocks[i.copy]!
  let vs := hints[i.copy]!
  obtain ⟨hl,hadm,_,hside⟩ :=
    placed_incidence_admission g k n d axis H f hg hcolor hv ha assignment hx eta he i hi
  obtain ⟨hq,hm,hadvice,hvalue⟩ := hside remote
  have hpacket : a.stacks 81 =
      packet i.mask d (2*k) xs axis remote assignment es vs ++ suffix := hsrc
  obtain ⟨t,b,next,hrun,ht,hready,hrow,hw⟩ :=
    packetCommand_eval (uniformScratch (2*k) (H+1) d) (2*k) (4*k+1) d
      i.mask xs axis remote assignment es vs a suffix hpacket hclean hadm hl hadvice hq hm
  refine ⟨t,b,hrun,ht,?_,hw⟩
  have h0 := congrArg (fun x : PairReplay.Data => x.stacks 0) hrow
  have hframe := RecordPrograms.state_stack_frame PairReplay.outer next false true false
    [] [] 0 (by decide) (by decide)
  have hout := h0.trans hframe
  change b.stacks 0 = next.stacks 0 at hout
  rw [hout]
  have hp := hready.1.1
  change next.stacks 0 = _ at hp
  rw [hp,hvalue]

#print axioms placed_packet_eval

#print axioms packetCommand_eval

#print axioms loadPacket_eval
#print axioms finishLoad_eval
#print axioms preparePacket_eval
end GIR.Complexity.RetrievalFactorProducer
