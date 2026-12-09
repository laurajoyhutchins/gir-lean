import GIR.Complexity.Machine.PolynomialAffine
import GIR.Complexity.Machine.RetrievalAssembly

/-! A literal packet starts with selection and polarity. Selected literals
carry only the unary exponent width; unselected literals carry the
existing local retrieval packet. Positive unselected literals complement
the computed factor in place, reusing its workspace after measured
cleanup. No polynomial or signed unit is precomputed in the packet. -/
namespace GIR.Complexity.LiteralProducer
open GIR.Algebra GIR.Geography GIR.Scheme GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open PolynomialAssembly.Fold (word)
open RetrievalFactorProducer (Data Code packetCommand)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def atom (a : StructuredProgram.Atom 142 123) : Code := .base (.atom a)

def header : Code := .seq (atom (.pop 81 114 116)) (atom (.pop 81 65 116))
def packet (W : Nat) (selected positive : Bool) (localPacket : List Bool) : List Bool :=
  selected::positive::(if selected then List.replicate W true else localPacket)

def affineRegs : Fin 72 → Fin 142 := Fin.castAdd 70
def affineStacks : Fin 55 → Fin 123 := Fin.castAdd 68
theorem affineRegs_inj : Function.Injective affineRegs := Fin.castAdd_injective 72 70
theorem affineStacks_inj : Function.Injective affineStacks := Fin.castAdd_injective 55 68
def affineView (a : Data) := projectState affineRegs affineStacks a

def selectedCommand : Code :=
  .seq (ArchiveTransfer.reverse 81 52 115 116)
    (.seq (atom (.set 70 true))
      (liftCommand PolynomialAssembly.seedSignedConstant 52 0 affineRegs affineStacks))

def scratch : List (Fin 123) := (List.finRange 123).filter (fun i => i != 0 && i != 52)

theorem scratch_mem (i : Fin 123) : i ∈ scratch ↔ i ≠ 0 ∧ i ≠ 52 := by
  simp [scratch, Bool.and_eq_true, bne_iff_ne]

def complement : Code :=
  .seq (ProducerFieldLoader.clearMany 115 116 scratch)
    (.seq (ArchiveTransfer.forward 0 57 49 115 116)
      (.seq (atom (.set 70 true))
        (.seq (atom (.set 71 true))
          (liftCommand PolynomialAssembly.affine 49 0 affineRegs affineStacks))))

def command : Code :=
  .seq header (.ite 114 selectedCommand
    (.ite 65 (.seq packetCommand complement) packetCommand))

def value (W : Nat) (selected positive : Bool) (q : Poly) : Poly :=
  if selected then scalar W (if positive then -1 else 1)
  else if positive then add (scalar W 1) (neg q) else q

theorem header_eval (a : Data) (selected positive : Bool) (tail : List Bool)
    (hs : a.stacks 81 = selected::positive::tail) :
    ∃ b, Eval header 2 a b ∧ b.stacks 81 = tail ∧
      b.regs 114 = selected ∧ b.regs 65 = positive ∧
      (∀ i : Fin 123, i ≠ 81 → b.stacks i = a.stacks i) := by
  let c := (StructuredProgram.Atom.pop (81 : Fin 123) (114 : Fin 142) 116).eval a
  let b := (StructuredProgram.Atom.pop (81 : Fin 123) (65 : Fin 142) 116).eval c
  refine ⟨b,(Eval.base (.atom _ a)).seq (Eval.base (.atom _ c)),?_,?_,?_,?_⟩
  all_goals
    simp [b,c,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,hs]
  · intro i hi
    simp [hi]

theorem selected_eval (W : Nat) (positive : Bool) (a : Data)
    (hs : a.stacks 81 = List.replicate W true) (hp : a.regs 65 = positive)
    (hz : ∀ i : Fin 123, i ≠ 81 → a.stacks i = []) :
    ∃ n b, Eval selectedCommand n a b ∧
      n ≤ 3*W+5+PolynomialAssembly.signedConstantAllowance W true positive ∧
      b.stacks 0 = word (scalar W (if positive then -1 else 1)) := by
  obtain ⟨c,hc,h81,h52,hf,hr⟩ := ArchiveTransfer.reverse_eval 81 52 115 116
    (by decide) (by decide) a (List.replicate W true) (by simpa using hs) (hz 52 (by decide))
  let d : Data := ⟨Function.update c.regs 70 true,c.stacks⟩
  have hd : Eval (atom (.set 70 true)) 1 c d := .base (.atom _ _)
  have hneg : (affineView d).regs 65 = decide (PolynomialAssembly.signedBit true positive < 0) := by
    change Function.update c.regs 70 true 65 = _
    have h := (hr 65 (by decide) (by decide)).trans hp
    cases positive <;> simp_all [PolynomialAssembly.signedBit]
  have hclean (i : Fin 55) (h49 : i ≠ 49) (h52' : i ≠ 52) :
      (affineView d).stacks i = [] := by
    change c.stacks (affineStacks i) = []
    have hi := i.isLt
    have h81' : affineStacks i ≠ 81 := by
      intro he; have hv := congrArg (fun j : Fin 123 => j.val) he
      change i.val = 81 at hv
      omega
    exact (hf _ h81' (fun he => h52' (affineStacks_inj he))).trans (hz _ h81')
  obtain ⟨t,z,he,ht,hout,_,_,_,_⟩ := PolynomialAssembly.seedSignedConstant_eval
    W true positive (affineView d) h52 (by rfl) hneg hclean
  let b := embedState affineRegs affineStacks d z
  have hb := eval_liftCommand_from_state PolynomialAssembly.seedSignedConstant 52 0
    affineRegs affineStacks d affineRegs_inj affineStacks_inj he
  refine ⟨_,b,hc.seq (hd.seq hb),?_,?_⟩
  · simp only [List.length_replicate]
    omega
  · exact (embedState_stack affineRegs affineStacks d z affineStacks_inj 0).trans
      (by simpa [PolynomialAssembly.signedBit,word,InsertionRecordIterator.records,
        MeasuredPolynomialFold.encodeTerm,List.map_map,Function.comp_def] using hout)

def complementAllowance (W D B L : Nat) (q : Poly) : Nat :=
  123*(2*L+3)+6*(word q).length+9+PolynomialAssembly.constantAllowance W true+
    6+SignedAccumulationRuntime.allowance W D B q.length

/-- Reuse the retrieval workspace for affine arithmetic, retaining only
the actual polynomial and width. L bounds the live incoming words; no
initialization assumption about old scratch contents is needed. -/
theorem complement_eval (W D B L : Nat) (q : Poly) (a : Data)
    (hq : a.stacks 0 = word q) (hw : a.stacks 52 = List.replicate W true)
    (hlen : ∀ i : Fin 123, (a.stacks i).length ≤ L)
    (hk : KeysWithin (BoundedKey W D) q)
    (hm : coefficientMass (scalar W 1)+coefficientMass q ≤ 2^B) :
    ∃ n b, Eval complement n a b ∧ n ≤ complementAllowance W D B L q ∧
      b.stacks 0 = word (add (scalar W 1) (neg q)) := by
  obtain ⟨t,c,hc,ht,hcs,_⟩ := ProducerFieldLoader.clearMany_eval 115 116 scratch a
  have hz (i : Fin 123) (h0 : i ≠ 0) (h52 : i ≠ 52) : c.stacks i = [] := by
    rw [hcs,ProducerFieldLoader.clearManyStacks_apply,if_pos ((scratch_mem i).mpr ⟨h0,h52⟩)]
  have hc0 : c.stacks 0 = word q := by
    rw [hcs,ProducerFieldLoader.clearManyStacks_apply,if_neg (by decide)]
    exact hq
  have hc52 : c.stacks 52 = List.replicate W true := by
    rw [hcs,ProducerFieldLoader.clearManyStacks_apply,if_neg (by decide)]
    exact hw
  obtain ⟨d,hd,h0,h57,h49,hf,_⟩ := ArchiveTransfer.forward_eval 0 57 49 115 116
    (by decide) (by decide) (by decide) (by decide) c (word q) hc0
    (hz 57 (by decide) (by decide)) (hz 49 (by decide) (by decide))
  let e : Data := ⟨Function.update d.regs 70 true,d.stacks⟩
  let f : Data := ⟨Function.update e.regs 71 true,e.stacks⟩
  have he : Eval (atom (.set 70 true)) 1 d e := .base (.atom _ _)
  have hf' : Eval (atom (.set 71 true)) 1 e f := .base (.atom _ _)
  have hclean (i : Fin 55) (h49' : i ≠ 49) (h52' : i ≠ 52) :
      (affineView f).stacks i = [] := by
    change d.stacks (affineStacks i) = []
    by_cases hi : i = 0
    · subst i; exact h0
    · have hi0 : affineStacks i ≠ 0 := fun h => hi (affineStacks_inj h)
      have hi49 : affineStacks i ≠ 49 := fun h => h49' (affineStacks_inj h)
      have hi52 : affineStacks i ≠ 52 := fun h => h52' (affineStacks_inj h)
      have hi57 : affineStacks i ≠ 57 := by
        intro h
        have hv := congrArg (fun x : Fin 123 => x.val) h
        have hlt := i.isLt
        change i.val = 57 at hv
        omega
      exact (hf _ hi0 hi57 hi49).trans (hz _ hi0 hi52)
  have hwidth : (affineView f).stacks 52 = List.replicate W true :=
    (hf 52 (by decide) (by decide) (by decide)).trans hc52
  have hreg70 : (affineView f).regs 70 = true := by
    change Function.update (Function.update d.regs 70 true) 71 true 70 = true
    simp
  have hreg71 : (affineView f).regs 71 = decide ((-1 : Int) < 0) := by
    change Function.update e.regs 71 true 71 = _
    simp
  obtain ⟨u,z,hz',hu,hout,_⟩ := PolynomialAssembly.affine_eval W D B true (-1) q
    (affineView f) hwidth hreg70 hreg71 (by decide) h49 hclean hk
    (by simpa [PolynomialAssembly.constantBit] using hm)
  rw [PolynomialAssembly.scaled_negative] at hout
  let b := embedState affineRegs affineStacks f z
  have hb := eval_liftCommand_from_state PolynomialAssembly.affine 49 0
    affineRegs affineStacks f affineRegs_inj affineStacks_inj hz'
  have hs := ProducerWorkspaceReset.clearCost_le scratch a L (fun i _ => hlen i)
  have hcard : scratch.length ≤ 123 := by
    unfold scratch
    exact (List.length_filter_le _ _).trans (by simp)
  have hbound := Nat.mul_le_mul_right (2*L+3) hcard
  refine ⟨_,b,hc.seq (hd.seq (he.seq (hf'.seq hb))),?_,?_⟩
  · unfold complementAllowance
    omega
  · exact (embedState_stack affineRegs affineStacks f z affineStacks_inj 0).trans
      (by simpa [word,PolynomialAssembly.constantBit,InsertionRecordIterator.records,
        MeasuredPolynomialFold.encodeTerm,List.map_map,Function.comp_def] using hout)

def allowance (W D B : Nat) (selected positive : Bool) (localPacket : List Bool)
    (q : Poly) (T : Nat) : Nat :=
  5+(if selected then 3*W+5+PolynomialAssembly.signedConstantAllowance W true positive
     else T+(if positive then complementAllowance W D B (localPacket.length+T+1) q else 0))

/-- All three literal cases use a single fixed packet kernel. The
unselected branches invoke local retrieval, while selected constants
never invoke retrieval. -/
theorem command_eval (W D B : Nat) (selected positive : Bool)
    (localPacket : List Bool) (q : Poly) (T : Nat) (a : Data)
    (hs : a.stacks 81 = packet W selected positive localPacket)
    (hz : ∀ i : Fin 123, i ≠ 81 → a.stacks i = [])
    (hlocal : ∀ b : Data, b.stacks 81 = localPacket →
      (∀ i : Fin 123, i ≠ 81 → b.stacks i = []) →
      ∃ n c, Eval packetCommand n b c ∧ n ≤ T ∧
        c.stacks 0 = word q ∧ c.stacks 52 = List.replicate W true)
    (hk : KeysWithin (BoundedKey W D) q)
    (hm : coefficientMass (scalar W 1)+coefficientMass q ≤ 2^B) :
    ∃ n b, Eval command n a b ∧ n ≤ allowance W D B selected positive localPacket q T ∧
      b.stacks 0 = word (value W selected positive q) := by
  obtain ⟨b,hb,hs',hsel,hpos,hframe⟩ := header_eval a selected positive
    (if selected then List.replicate W true else localPacket) hs
  have hclean (i : Fin 123) (hi : i ≠ 81) : b.stacks i = [] :=
    (hframe i hi).trans (hz i hi)
  cases selected
  · obtain ⟨t,c,hc,ht,hq,hw⟩ := hlocal b (by simpa using hs') hclean
    cases positive
    · refine ⟨_,c,hb.seq (Eval.ite_false hsel (Eval.ite_false hpos hc)),?_,hq⟩
      simp [allowance]
      omega
    · have hlen (i : Fin 123) : (c.stacks i).length ≤ localPacket.length+T+1 := by
        have h := RetrievalCandidateTraversal.trace_stack_growth
          (compiled packetCommand 81 0) (compiled_halt_trace hc 81 0) i
        change (c.stacks i).length ≤ (b.stacks i).length+(t+1) at h
        by_cases hi : i = 81
        · subst i
          have hsrc : b.stacks 81 = localPacket := by simpa using hs'
          rw [hsrc] at h
          omega
        · rw [hclean i hi] at h
          simp at h
          omega
      obtain ⟨u,d,hd,hu,hout⟩ := complement_eval W D B (localPacket.length+T+1)
        q c hq hw hlen hk hm
      refine ⟨_,d,hb.seq (Eval.ite_false hsel (Eval.ite_true hpos (hc.seq hd))),?_,hout⟩
      simp [allowance]
      omega
  · obtain ⟨t,c,hc,ht,hout⟩ := selected_eval W positive b (by simpa using hs') hpos hclean
    refine ⟨_,c,hb.seq (Eval.ite_true hsel hc),?_,hout⟩
    simp [allowance]
    omega


/-- Both the support and absolute mass of the literal follow from the
local retrieval bounds. The constant and complement paths need no
separate algebraic resource envelope. -/
theorem value_admitted (W D B : Nat) (selected positive : Bool) (q : Poly)
    (hk : KeysWithin (BoundedKey W D) q) (hn : (keys q).Nodup)
    (hm : coefficientMass (scalar W 1)+coefficientMass q ≤ 2^B) :
    KeysWithin (BoundedKey W D) (value W selected positive q) ∧
      (keys (value W selected positive q)).Nodup ∧
      coefficientMass (value W selected positive q) ≤ 2^B := by
  cases selected
  · cases positive
    · refine ⟨hk,hn,?_⟩
      omega
    · change KeysWithin (BoundedKey W D) (add (scalar W 1) (neg q)) ∧
        (keys (add (scalar W 1) (neg q))).Nodup ∧
        coefficientMass (add (scalar W 1) (neg q)) ≤ 2^B
      refine ⟨keysWithin_add _ _ _ (scalar_support W D 1) (neg_support _ _ hk),
        keys_add_nodup _ _ (scalar_keys_nodup W 1),?_⟩
      exact (coefficientMass_add _ _).trans (by rw [coefficientMass_neg]; exact hm)
  · let z : Int := if positive then -1 else 1
    change KeysWithin (BoundedKey W D) (scalar W z) ∧
      (keys (scalar W z)).Nodup ∧ coefficientMass (scalar W z) ≤ 2^B
    refine ⟨scalar_support W D z,scalar_keys_nodup W z,?_⟩
    rw [coefficientMass_scalar]
    have hz : z.natAbs = 1 := by cases positive <;> decide
    rw [hz]
    have hpos : 0 < (2:Nat)^B := by positivity
    omega

/-- Each literal has its selection bit in the packet. Remote retrieval
is not used for literal production; it belongs to the separate local
check boundary. -/
structure Job where
  retrieval : RetrievalFactorStream.Job
  selected : Bool

def localJob (j : Job) : RetrievalFactorStream.Job := { j.retrieval with remote := false }
def localPoly (p : Prepared) (j : Job) : Poly := RetrievalAssembly.jobPoly p (localJob j)
def jobPayload (k : Nat) (p : Prepared) (j : Job) : List Bool :=
  packet (2*k) j.selected j.retrieval.incidence.positive
    (RetrievalFactorStream.jobPayload p (localJob j))
def jobValue (k : Nat) (p : Prepared) (j : Job) : Poly :=
  value (2*k) j.selected j.retrieval.incidence.positive (localPoly p j)
def jobCost (k H : Nat) (p : Prepared) (j : Job) : Nat :=
  allowance (2*k) 1 (4*k+2) j.selected j.retrieval.incidence.positive
    (RetrievalFactorStream.jobPayload p (localJob j)) (localPoly p j)
    (RetrievalFactorStream.jobCost k H p (localJob j))

/-- Geographic admission supplies the polynomial support, mass and
measured packet execution simultaneously. The resulting job can be fed
directly to the fused product theorem. -/
theorem placed_job_eval (g k n d H : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hcolor : g ≤ 2^H)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (j : Job)
    (hj : RetrievalFactorStream.admittedJob
      (prepare (place g k n (f.map (List.map Prod.fst))) d f) n k (localJob j)) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    KeysWithin (BoundedKey (2*k) 1) (jobValue k p j) ∧
      (keys (jobValue k p j)).Nodup ∧ coefficientMass (jobValue k p j) ≤ 2^(4*k+2) ∧
      (∀ a : Data, a.stacks 81 = jobPayload k p j →
        (∀ i : Fin 123, i ≠ 81 → a.stacks i = []) →
        ∃ t b, Eval command t a b ∧ t ≤ jobCost k H p j ∧
          b.stacks 0 = word (jobValue k p j)) := by
  let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
  let l := localJob j
  obtain ⟨hi,ha,hx,he⟩ := hj
  obtain ⟨_,_,_,hside⟩ := RetrievalFactorProducer.placed_incidence_admission
    g k n d l.axis H f hg hcolor hv ha l.assignment hx l.advice he l.incidence hi
  obtain ⟨hq,hm,_,hv'⟩ := hside false
  let z := GIR.Linear.constant l.incidence.mask d
    (lookup (hintKeys l.incidence.mask.length d)
      (RetrievalFactorStream.jobHints p l)[l.incidence.copy]!)
  let terms := (RetrievalCandidateTraversal.candidates p.placement p.blocks[l.incidence.copy]!).filterMap
    (RetrievalCandidateTraversal.term l.incidence.mask d p.placement.predicates[l.incidence.edge.1]!
      l.axis false (fun v => l.assignment[v]!))
  have hvalue : add (scalar (2*k) z) terms = localPoly p j := by
    simpa only [localPoly,RetrievalAssembly.jobPoly,localJob,if_false,z,terms] using hv'
  have hkey : KeysWithin (BoundedKey (2*k) 1) (localPoly p j) := by
    rw [← hvalue]
    exact keysWithin_add _ _ _ (scalar_support _ _ _) hq
  have hnodup : (keys (localPoly p j)).Nodup := by
    rw [← hvalue]
    exact keys_add_nodup _ _ (scalar_keys_nodup _ _)
  have hmass : coefficientMass (localPoly p j) ≤ 2^(4*k+1) := by
    rw [← hvalue]
    exact (coefficientMass_add _ _).trans (by simpa only [if_false,z,terms] using hm)
  have hbound : coefficientMass (scalar (2*k) 1)+coefficientMass (localPoly p j) ≤ 2^(4*k+2) := by
    rw [coefficientMass_scalar,show 4*k+2 = (4*k+1)+1 by omega,Nat.pow_succ]
    have hpos : 0 < (2:Nat)^(4*k+1) := by positivity
    norm_num
    omega
  obtain ⟨hk,hn,hb⟩ := value_admitted (2*k) 1 (4*k+2) j.selected
    j.retrieval.incidence.positive (localPoly p j) hkey hnodup hbound
  refine ⟨hk,hn,hb,?_⟩
  intro a hs hz
  apply command_eval (2*k) 1 (4*k+2) j.selected j.retrieval.incidence.positive
    (RetrievalFactorStream.jobPayload p l) (localPoly p j) (RetrievalFactorStream.jobCost k H p l)
    a hs hz _ hkey hbound
  intro b hsrc hc
  have hinput : b.stacks 81 = RetrievalFactorProducer.incidencePacket p
      (RetrievalFactorStream.jobHints p l) l.incidence l.axis false l.assignment ++ [] := by
    simpa [RetrievalFactorStream.jobPayload,l,localJob] using hsrc
  obtain ⟨t,c,hrun,ht,hout,hw⟩ := RetrievalFactorProducer.placed_packet_eval
    g k n d l.axis H f hg hcolor hv ha l.assignment hx l.advice he l.incidence hi
    false b [] hinput hc
  exact ⟨t,c,hrun,ht,by simpa [localPoly,RetrievalAssembly.jobPoly,l,localJob,word,
    InsertionRecordIterator.records,MeasuredPolynomialFold.encodeTerm,List.map_map,Function.comp_def] using hout,hw⟩

/-- One fixed literal-to-product loop: no collection, reordering or
precomputed literal polynomial stream. -/
theorem placed_product_eval (g k n d H : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hcolor : g ≤ 2^H)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (jobs : List Job)
    (hjobs : ∀ j ∈ jobs, RetrievalFactorStream.admittedJob
      (prepare (place g k n (f.map (List.map Prod.fst))) d f) n k (localJob j))
    (a : RetrievalAssembly.Data)
    (hr : RetrievalAssembly.invariant (2*k) a (scalar (2*k) 1))
    (suffix : List Bool) (v pr found : Bool) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    let G := jobs.length
    let B := (4*k+2)*jobs.length
    let U := PolynomialAssembly.Fold.uniformVisit true
      (BatchVolumeArithmetic.upperExponent G) (2*k) B G 1 B
      ((G+1)^(2*k)) (2^(2*k))
      (PolynomialAssembly.Fold.archiveBound (2*k) G B)
      (PolynomialAssembly.Fold.archiveBound (2*k) 1 (4*k+2))
    ∃ t b, Eval (RetrievalAssembly.commandWith command true) t
        (RecordPrograms.state RetrievalAssembly.outer a v pr found
          (encodeRecords (jobs.map (jobPayload k p))++suffix) []) b ∧
      t ≤ 3+MeasuredPolynomialFold.budget (jobPayload k p)
        (fun j => RetrievalAssembly.visitAllowance (jobPayload k p j)
          (jobValue k p j) (jobCost k H p j) U) jobs ∧
      RetrievalAssembly.invariant (2*k) b (product (2*k) (jobs.map (jobValue k p))) ∧
      b.stacks 123 = suffix ∧ b.stacks 124 = [] := by
  let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
  have h (j : Job) (hj : j ∈ jobs) :=
    placed_job_eval g k n d H f hg hcolor hv j (hjobs j hj)
  simpa only [Nat.mul_one,Nat.one_add,show (1:Nat)+1=2 by decide] using
    RetrievalAssembly.product_eval command (2*k) 1 (4*k+2) jobs
      (jobPayload k p) (jobValue k p) (jobCost k H p)
      (fun j hj => (h j hj).2.2.2)
      (fun j hj => ⟨(h j hj).1,(h j hj).2.1,(h j hj).2.2.1⟩)
      a hr suffix v pr found

#print axioms placed_job_eval
#print axioms placed_product_eval

#print axioms selected_eval
#print axioms complement_eval
#print axioms command_eval
end GIR.Complexity.LiteralProducer
