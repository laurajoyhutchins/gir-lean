import GIR.Complexity.Machine.RetrievalFactorFold
import GIR.Complexity.Machine.IndexedRecordTraversal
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


/-- The nested retrieval workspace is exactly the initialized arithmetic
state. Only its first eight registers may be arbitrary; all scratch
registers and all unrelated words have been reset by prepareRecord. -/
theorem prepared_term_view (a b : Data) (s t : Mask) (d : Nat)
    (addr : List Bool) (hs : a.stacks 36 = s)
    (hd : a.stacks 37 = List.replicate d true)
    (hb : b.stacks = preparedStacks a t addr)
    (hr : ∀ j ∈ resetRegs, b.regs j = false) :
    ∃ rs : Fin 8 → Bool,
      PhysicalRetrievalFactor.termView
        (RetrievalCandidateMachine.view (projectState coreRegs coreStacks b)) =
          RetrievalTerm.initial rs s t d [] := by
  let v := PhysicalRetrievalFactor.termView
    (RetrievalCandidateMachine.view (projectState coreRegs coreStacks b))
  let w := RetrievalTerm.retrieveView v
  let rs : Fin 8 → Bool := fun i => b.regs (Fin.castAdd 34 i)
  have hw : SignedRetrieval.initial rs s t d = w := by
    unfold SignedRetrieval.initial
    apply embedState_eq_of_ports _ _ _ _ _ SignedRetrieval.regs_inj SignedRetrieval.stacks_inj
    · intro i
      rfl
    · intro i hi
      fin_cases i
      · exact False.elim (hi ⟨0,rfl⟩)
      · exact False.elim (hi ⟨1,rfl⟩)
      · exact False.elim (hi ⟨2,rfl⟩)
      · exact False.elim (hi ⟨3,rfl⟩)
      · exact False.elim (hi ⟨4,rfl⟩)
      · exact False.elim (hi ⟨5,rfl⟩)
      · exact False.elim (hi ⟨6,rfl⟩)
      · exact False.elim (hi ⟨7,rfl⟩)
      · exact hr 8 (by decide)
      · exact hr 9 (by decide)
      · exact hr 10 (by decide)
      · exact hr 11 (by decide)
    · intro i
      fin_cases i
      · change b.stacks 0 = []
        rw [hb]
        rfl
      · change b.stacks 1 = []
        rw [hb]
        rfl
      · change b.stacks 2 = []
        rw [hb]
        rfl
      · change b.stacks 3 = []
        rw [hb]
        rfl
      · change b.stacks 4 = []
        rw [hb]
        rfl
      · change b.stacks 5 = s
        rw [hb]
        exact hs
      · change b.stacks 6 = t
        rw [hb]
        rfl
      · change b.stacks 7 = []
        rw [hb]
        rfl
      · change b.stacks 8 = []
        rw [hb]
        rfl
      · change b.stacks 9 = []
        rw [hb]
        rfl
      · change b.stacks 10 = []
        rw [hb]
        rfl
      · change b.stacks 11 = []
        rw [hb]
        rfl
      · change b.stacks 12 = []
        rw [hb]
        rfl
      · change b.stacks 13 = []
        rw [hb]
        rfl
      · change b.stacks 14 = []
        rw [hb]
        rfl
      · change b.stacks 15 = List.replicate d true
        rw [hb]
        exact hd
    · intro i hi
      fin_cases i
      · exact False.elim (hi ⟨0,rfl⟩)
      · exact False.elim (hi ⟨1,rfl⟩)
      · exact False.elim (hi ⟨2,rfl⟩)
      · exact False.elim (hi ⟨3,rfl⟩)
      · exact False.elim (hi ⟨4,rfl⟩)
      · exact False.elim (hi ⟨5,rfl⟩)
      · exact False.elim (hi ⟨6,rfl⟩)
      · exact False.elim (hi ⟨7,rfl⟩)
      · exact False.elim (hi ⟨8,rfl⟩)
      · exact False.elim (hi ⟨9,rfl⟩)
      · exact False.elim (hi ⟨10,rfl⟩)
      · exact False.elim (hi ⟨11,rfl⟩)
      · exact False.elim (hi ⟨12,rfl⟩)
      · exact False.elim (hi ⟨13,rfl⟩)
      · exact False.elim (hi ⟨14,rfl⟩)
      · exact False.elim (hi ⟨15,rfl⟩)
      · change b.stacks 16 = []
        rw [hb]
        rfl
      · change b.stacks 17 = []
        rw [hb]
        rfl
  refine ⟨rs,?_⟩
  change v = RetrievalTerm.initial rs s t d []
  unfold RetrievalTerm.initial
  rw [hw]
  symm
  apply embedState_eq_of_ports _ _ _ _ _ RetrievalTerm.retrieveRegs_inj RetrievalTerm.retrieveStacks_inj
  · intro i; rfl
  · intro i hi
    fin_cases i
    · exact False.elim (hi ⟨0,rfl⟩)
    · exact False.elim (hi ⟨1,rfl⟩)
    · exact False.elim (hi ⟨2,rfl⟩)
    · exact False.elim (hi ⟨3,rfl⟩)
    · exact False.elim (hi ⟨4,rfl⟩)
    · exact False.elim (hi ⟨5,rfl⟩)
    · exact False.elim (hi ⟨6,rfl⟩)
    · exact False.elim (hi ⟨7,rfl⟩)
    · exact False.elim (hi ⟨8,rfl⟩)
    · exact False.elim (hi ⟨9,rfl⟩)
    · exact False.elim (hi ⟨10,rfl⟩)
    · exact False.elim (hi ⟨11,rfl⟩)
    · exact hr 12 (by decide)
    · exact hr 13 (by decide)
    · exact hr 14 (by decide)
    · exact hr 15 (by decide)
  · intro i; rfl
  · intro i hi
    fin_cases i
    · exact False.elim (hi ⟨0,rfl⟩)
    · exact False.elim (hi ⟨1,rfl⟩)
    · exact False.elim (hi ⟨2,rfl⟩)
    · exact False.elim (hi ⟨3,rfl⟩)
    · exact False.elim (hi ⟨4,rfl⟩)
    · exact False.elim (hi ⟨5,rfl⟩)
    · exact False.elim (hi ⟨6,rfl⟩)
    · exact False.elim (hi ⟨7,rfl⟩)
    · exact False.elim (hi ⟨8,rfl⟩)
    · exact False.elim (hi ⟨9,rfl⟩)
    · exact False.elim (hi ⟨10,rfl⟩)
    · exact False.elim (hi ⟨11,rfl⟩)
    · exact False.elim (hi ⟨12,rfl⟩)
    · exact False.elim (hi ⟨13,rfl⟩)
    · exact False.elim (hi ⟨14,rfl⟩)
    · exact False.elim (hi ⟨15,rfl⟩)
    · exact False.elim (hi ⟨16,rfl⟩)
    · exact False.elim (hi ⟨17,rfl⟩)
    · change b.stacks 18 = []
      rw [hb]
      rfl
    · change b.stacks 19 = []
      rw [hb]
      rfl
    · change b.stacks 20 = []
      rw [hb]
      rfl
    · change b.stacks 21 = []
      rw [hb]
      rfl

def emissionCost (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (t : Candidate) : Nat :=
  let bs := PhysicalRetrievalFactor.mismatchBits xs t.address
  let c := GIR.Linear.coefficient s t.mask d
  let bits := RetrievalFactorFold.payload (mismatches xs t.address,c)
  AddressMismatch.allowance xs t.address+2700*(s.length+2)^3+
    21*bs.length+4*axis+8*bits.length+56

/-- Bound only the copied candidate work words, excluding the growing
output collector and the unread candidate stream. -/
def preparedWordBound (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (t : Candidate) : Nat :=
  s.length+t.mask.length+d+(InsertionKeyMachine.keyPayload xs).length+
    (InsertionKeyMachine.keyPayload t.address).length+axis

/-- One concrete callback, from a physical candidate payload and the five
preserved input archives to its actual reverse-cons collector. No selection
bit, decoded coefficient, or callback contract is supplied by the caller. -/
theorem callback_eval (a : Data) (s : Mask) (d : Nat) (xs : List Nat)
    (axis : Nat) (remote : Bool) (assignment : List Bool)
    (t : Candidate) (acc : List (List Bool))
    (hi : t.varId < assignment.length) (hl : s.length = t.mask.length)
    (hlen : xs.length = t.address.length)
    (haxis : axis < (PhysicalRetrievalFactor.mismatchBits xs t.address).length)
    (h36 : a.stacks 36 = s) (h37 : a.stacks 37 = List.replicate d true)
    (h38 : a.stacks 38 = InsertionKeyMachine.keyPayload xs)
    (h39 : a.stacks 39 = List.replicate axis true)
    (h40 : a.stacks 40 = assignment) (h43 : a.stacks 43 = [])
    (h45 : a.stacks 45 = t.payload.reverse)
    (h24 : a.stacks 24 = encodeRecords acc) (hr : a.regs 32 = remote) :
    ∃ n b, Eval callback n a b ∧
      n ≤ preparationCost a t.mask (InsertionKeyMachine.keyPayload t.address) t.varId +
        emissionCost s d xs axis t ∧
      b.stacks 24 = encodeRecords
        (RetrievalFactorEmission.consIf
          (decide (GIR.Linear.coefficient s t.mask d ≠ 0) &&
            (decide ((PhysicalRetrievalFactor.mismatchBits xs t.address)[axis]! = remote) &&
              assignment[t.varId]!))
          (RetrievalFactorFold.payload
            (mismatches xs t.address,GIR.Linear.coefficient s t.mask d)) acc) ∧
      (∀ j : Fin 48, 36 ≤ j.val → b.stacks j = preparedStacks a t.mask
        (InsertionKeyMachine.keyPayload t.address) j) ∧
      b.regs 32 = remote ∧
      (∀ j : Fin 42, 37 ≤ j.val → j.val ≤ 39 → b.regs j = a.regs j) ∧
      (∀ j ∈ workPorts, (b.stacks j).length ≤
        preparedWordBound s d xs axis t+emissionCost s d xs axis t) := by
  obtain ⟨n,c,hc,hn,hcs,hbit,hreset,hremote,hcontrol⟩ :=
    prepareRecord_eval a t.mask (InsertionKeyMachine.keyPayload t.address) t.varId
      (by rw [h40]; exact hi) h43 h45
  let v := projectState coreRegs coreStacks c
  obtain ⟨rs,ht⟩ := prepared_term_view a c s t.mask d
    (InsertionKeyMachine.keyPayload t.address) h36 h37 hcs hreset
  have ha : AddressMismatch.ready
      (projectState RetrievalCandidateMachine.addressRegs
        RetrievalCandidateMachine.addressStacks v) xs t.address [] := by
    refine ⟨?_,?_,?_,?_⟩
    · change c.stacks 30 = _
      rw [hcs]
      exact h38
    · change c.stacks 31 = _
      rw [hcs]
      rfl
    · change c.stacks 22 = []
      rw [hcs]
      rfl
    · intro i hpos hlt
      fin_cases i <;> first | contradiction | (change c.stacks _ = []; rw [hcs]; rfl)
  have hv32 : v.stacks 32 = List.replicate axis true := by
    change c.stacks 32 = _
    rw [hcs]
    exact h39
  have hv33 : v.stacks 33 = [] := by change c.stacks 33 = []; rw [hcs]; rfl
  have hv34 : v.stacks 34 = [] := by change c.stacks 34 = []; rw [hcs]; rfl
  have hv35 : v.stacks 35 = [] := by change c.stacks 35 = []; rw [hcs]; rfl
  have hv23 : v.stacks 23 = [] := by change c.stacks 23 = []; rw [hcs]; rfl
  have hv24 : v.stacks 24 = encodeRecords acc := by
    change c.stacks 24 = _
    rw [hcs]
    exact h24
  have hv25 : v.stacks 25 = [] := by change c.stacks 25 = []; rw [hcs]; rfl
  have hvr : v.regs 32 = remote := hremote.trans hr
  have hvx : v.regs 33 = assignment[t.varId]! := by
    change c.regs 33 = _
    rw [hbit,h40]
  obtain ⟨m,q,hq,hm,hq24,_,_,_,_,_,hqremote⟩ :=
    RetrievalCandidateMachine.command_eval v rs s t.mask d hl xs t.address axis
      remote assignment[t.varId]! hlen haxis ha hv32 hv33 hv34 hv35 hvr hvx
      ht acc hv23 hv24 hv25
  let b := embedState coreRegs coreStacks c q
  have he := eval_liftCommand_from_state RetrievalCandidateMachine.command 5 24
    coreRegs coreStacks c coreRegs_inj coreStacks_inj hq
  refine ⟨n+(m+1),b,hc.seq he,?_,?_,?_,?_,?_,?_⟩
  · simp only [emissionCost]
    change m ≤ AddressMismatch.allowance xs t.address+2700*(s.length+2)^3+
      21*(PhysicalRetrievalFactor.mismatchBits xs t.address).length+4*axis+
      8*(RetrievalFactorFold.payload (mismatches xs t.address,
        GIR.Linear.coefficient s t.mask d)).length+55 at hm
    omega
  · exact (embedState_stack coreRegs coreStacks c q coreStacks_inj 24).trans hq24
  · intro j hj
    have hnot : ¬ ∃ k, coreStacks k = j := by
      rintro ⟨k,hk⟩
      have hlt : (coreStacks k).val < 36 := k.isLt
      rw [hk] at hlt
      omega
    exact (embedState_stack_frame coreRegs coreStacks c q j hnot).trans (congrFun hcs j)
  · exact (embedState_register coreRegs coreStacks c q coreRegs_inj 32).trans
      (hqremote.trans hvr)
  · intro j hj hk
    have hnot : ¬ ∃ k, coreRegs k = j := by
      rintro ⟨k,hk'⟩
      have hlt : (coreRegs k).val < 34 := k.isLt
      rw [hk'] at hlt
      omega
    exact (embedState_register_frame coreRegs coreStacks c q j hnot).trans (hcontrol j hj hk)

  · intro j hj
    have hg := trace_stack_growth _ (compiled_trace he 5 24) j
    change (b.stacks j).length ≤ (c.stacks j).length+(m+1) at hg
    have hinit : (c.stacks j).length ≤ preparedWordBound s d xs axis t := by
      rw [hcs]
      fin_cases j <;> simp [workPorts] at hj <;>
        simp [preparedStacks,preparedWordBound,h36,h37,h38,h39] <;> omega
    have htime : m+1 ≤ emissionCost s d xs axis t := by
      simp only [emissionCost]
      change m ≤ AddressMismatch.allowance xs t.address+2700*(s.length+2)^3+
        21*(PhysicalRetrievalFactor.mismatchBits xs t.address).length+4*axis+
        8*(RetrievalFactorFold.payload (mismatches xs t.address,
          GIR.Linear.coefficient s t.mask d)).length+55 at hm
      omega
    omega

#print axioms prepared_term_view
#print axioms callback_eval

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


/-- Static cost of a visit, parameterized by the admitted maximum size
of each scratch port, rather than by the growing collector. -/
def callbackCost (W : Nat) (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (assignment : List Bool) (t : Candidate) : Nat :=
  2*(workPorts.length*W)+125+
    7*(s.length+d+(InsertionKeyMachine.keyPayload xs).length+axis+assignment.length)+40+
    3*t.payload.length+
    9*(t.mask.length+(InsertionKeyMachine.keyPayload t.address).length+t.varId)+28+
    4*t.varId+12+2*(assignment.drop (t.varId+1)).length+emissionCost s d xs axis t

def admitted (W : Nat) (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (assignment : List Bool) (t : Candidate) : Prop :=
  t.varId < assignment.length ∧ s.length = t.mask.length ∧
    xs.length = t.address.length ∧
    axis < (PhysicalRetrievalFactor.mismatchBits xs t.address).length ∧
    preparedWordBound s d xs axis t+emissionCost s d xs axis t ≤ W

def frame (W : Nat) (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (a : Data) : Prop :=
  a.stacks 36 = s ∧ a.stacks 37 = List.replicate d true ∧
    a.stacks 38 = InsertionKeyMachine.keyPayload xs ∧
    a.stacks 39 = List.replicate axis true ∧ a.stacks 40 = assignment ∧
    a.stacks 43 = [] ∧ a.regs 32 = remote ∧
    (∀ j ∈ workPorts, (a.stacks j).length ≤ W)

theorem frame_outer (W : Nat) (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (base : Data)
    (h : frame W s d xs axis remote assignment base)
    (v p f : Bool) (tail bits : List Bool) :
    frame W s d xs axis remote assignment (RecordPrograms.state outer base v p f tail bits) := by
  obtain ⟨h36,h37,h38,h39,h40,h43,hr,hw⟩ := h
  have hkeep (j : Fin 48) (hj : j ≠ 44) (hk : j ≠ 45) :=
    RecordPrograms.state_stack_frame outer base v p f tail bits j hj hk
  refine ⟨(hkeep 36 (by decide) (by decide)).trans h36,
    (hkeep 37 (by decide) (by decide)).trans h37,
    (hkeep 38 (by decide) (by decide)).trans h38,
    (hkeep 39 (by decide) (by decide)).trans h39,
    (hkeep 40 (by decide) (by decide)).trans h40,
    (hkeep 43 (by decide) (by decide)).trans h43,
    (RecordPrograms.state_register_frame outer base v p f tail bits 32
      (by decide) (by decide) (by decide)).trans hr,?_⟩
  intro j hj
  obtain ⟨_,_,_,_,_,_,_,h44,h45⟩ := protected_workPorts j hj
  rw [hkeep j h44 h45]
  exact hw j hj

def collect (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool)
    (acc : List (List Bool)) (t : Candidate) : List (List Bool) :=
  match term s d xs axis remote (fun i => assignment[i]!) t with
  | none => acc
  | some z => RetrievalFactorFold.payload z :: acc

/-- Exact agreement between the machine's selected mismatch bit and the
original geographic exponent test, at an admitted axis. -/
theorem collect_physical (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (acc : List (List Bool)) (t : Candidate)
    (haxis : axis < (PhysicalRetrievalFactor.mismatchBits xs t.address).length) :
    RetrievalFactorEmission.consIf
      (decide (GIR.Linear.coefficient s t.mask d ≠ 0) &&
        (decide ((PhysicalRetrievalFactor.mismatchBits xs t.address)[axis]! = remote) &&
          assignment[t.varId]!))
      (RetrievalFactorFold.payload (mismatches xs t.address,
        GIR.Linear.coefficient s t.mask d)) acc =
      collect s d xs axis remote assignment acc t := by
  let bs := PhysicalRetrievalFactor.mismatchBits xs t.address
  have hkey := PhysicalRetrievalFactor.mismatch_degree xs t.address
  have he : (mismatches xs t.address)[axis]! = RetrievalCoordinates.degree bs[axis]! := by
    rw [← hkey]
    change (bs.map RetrievalCoordinates.degree)[axis]! = _
    rw [getElem!_pos (bs.map RetrievalCoordinates.degree) axis (by simpa using haxis),
      getElem!_pos bs axis haxis,List.getElem_map]
  change RetrievalFactorEmission.consIf
    (decide (GIR.Linear.coefficient s t.mask d ≠ 0) &&
      (decide (bs[axis]! = remote) && assignment[t.varId]!)) _ _ = _
  simp only [collect,term,he]
  by_cases hc : GIR.Linear.coefficient s t.mask d = 0 <;>
    cases hb : bs[axis]! <;> cases remote <;> cases hx : assignment[t.varId]! <;>
    (try simp only [hb,hx]) <;> simp [RetrievalFactorEmission.consIf,RetrievalCoordinates.degree,hc]

theorem collect_fold (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (entries : List Candidate)
    (acc : List (List Bool)) :
    entries.foldl (collect s d xs axis remote assignment) acc =
      (RetrievalFactorFold.records
        (entries.filterMap (term s d xs axis remote (fun i => assignment[i]!)))).reverse ++ acc := by
  induction entries generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases h : term s d xs axis remote (fun i => assignment[i]!) t <;>
      simp only [collect,RetrievalFactorFold.records,List.filterMap_cons,h,List.map_cons,
        List.reverse_cons,List.append_assoc,List.singleton_append]

def invariant (W : Nat) (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (target : List (List Bool))
    (entries : List Candidate) (a : Data) : Prop :=
  frame W s d xs axis remote assignment a ∧
    (∃ acc, a.stacks 24 = encodeRecords acc ∧
      entries.foldl (collect s d xs axis remote assignment) acc = target) ∧
    (∀ t ∈ entries, admitted W s d xs axis assignment t)

/-- Discharge the dependent traversal contract using the physical callback,
the per-port scratch bound, and the exact ordered collector invariant. -/
theorem contract (W : Nat) (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (target : List (List Bool))
    (suffix : List Bool) :
    IndexedRecordTraversal.Contract outer callback Candidate.payload
      (callbackCost W s d xs axis assignment)
      (invariant W s d xs axis remote assignment target) suffix := by
  intro t ts base hinv
  obtain ⟨hf,⟨acc,hacc,htarget⟩,hadm⟩ := hinv
  obtain ⟨hi,hl,hlen,haxis,hW⟩ := hadm t (by simp)
  let tail := Encoding.encodeList id (ts.map Candidate.payload) ++ suffix
  let a := RecordPrograms.state outer base false true false tail t.payload.reverse
  obtain ⟨h36,h37,h38,h39,h40,h43,hr,hw⟩ :=
    frame_outer W s d xs axis remote assignment base hf false true false tail t.payload.reverse
  have h24 : a.stacks 24 = encodeRecords acc :=
    (RecordPrograms.state_stack_frame outer base false true false tail t.payload.reverse
      24 (by decide) (by decide)).trans hacc
  obtain ⟨n,b,he,hn,hout,hframe,hremote,hcontrol,hwork⟩ :=
    callback_eval a s d xs axis remote assignment t acc hi hl hlen haxis
      h36 h37 h38 h39 h40 h43 (RecordPrograms.state_payload _ _ _ _ _ _ _)
      h24 hr
  have hbound : n ≤ callbackCost W s d xs axis assignment t := by
    have hwb := workBits_le a W hw
    unfold preparationCost archiveCost at hn
    rw [h36,h37,h38,h39,h40] at hn
    simp only [List.length_replicate] at hn
    unfold callbackCost Candidate.payload
    omega
  have hnew : frame W s d xs axis remote assignment b :=
    ⟨(hframe 36 (by decide)).trans h36,(hframe 37 (by decide)).trans h37,
      (hframe 38 (by decide)).trans h38,(hframe 39 (by decide)).trans h39,
      (hframe 40 (by decide)).trans h40,hframe 43 (by decide),hremote,
      fun j hj => (hwork j hj).trans hW⟩
  have houtput : b.stacks 24 = encodeRecords (collect s d xs axis remote assignment acc t) := by
    rw [hout,collect_physical s d xs axis remote assignment acc t haxis]
  have htag : b.regs outer.tag = false :=
    (hcontrol 37 (by decide) (by decide)).trans (RecordPrograms.state_tag _ _ _ _ _ _ _)
  have hpr : b.regs outer.present = true :=
    (hcontrol 38 (by decide) (by decide)).trans (RecordPrograms.state_present _ _ _ _ _ _ _)
  have hfound : b.regs outer.found = false :=
    (hcontrol 39 (by decide) (by decide)).trans (RecordPrograms.state_found _ _ _ _ _ _ _)
  have hsource : b.stacks outer.source = tail :=
    (hframe 44 (by decide)).trans (RecordPrograms.state_source _ _ _ _ _ _ _)
  have hpacket : b.stacks outer.payload = [] := hframe 45 (by decide)
  refine ⟨n,b,hbound,⟨hnew,⟨_,houtput,htarget⟩,?_⟩,?_⟩
  · intro u hu
    exact hadm u (by simp [hu])
  · rw [RecordPrograms.state_eq_self outer b false true false tail [] htag hpr hfound hsource hpacket]
    exact he

/-- The complete physical traversal on admitted serialized candidate
records. Every candidate is consumed exactly once, including duplicates.
The output is the mathematical selected record list in reverse order;
the growing output does not enter the callback's scratch bound. -/
theorem typed_traversal_eval (W : Nat) (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (entries : List Candidate)
    (acc : List (List Bool)) (base : Data) (suffix : List Bool)
    (hf : frame W s d xs axis remote assignment base)
    (hacc : base.stacks 24 = encodeRecords acc)
    (hadm : ∀ t ∈ entries, admitted W s d xs axis assignment t)
    (v p f : Bool) :
    ∃ n next, n ≤ 3+IndexedRecordTraversal.budget Candidate.payload
        (callbackCost W s d xs axis assignment) entries ∧
      Eval command n
        (RecordPrograms.state outer base v p f
          (encodeRecords (entries.map Candidate.payload)++suffix) [])
        (RecordPrograms.state outer next false true false suffix []) ∧
      frame W s d xs axis remote assignment next ∧
      next.stacks 24 = encodeRecords ((RetrievalFactorFold.records
        (entries.filterMap (term s d xs axis remote (fun i => assignment[i]!)))).reverse ++ acc) := by
  let target := entries.foldl (collect s d xs axis remote assignment) acc
  have hinv : invariant W s d xs axis remote assignment target entries base :=
    ⟨hf,⟨acc,hacc,rfl⟩,hadm⟩
  obtain ⟨n,next,hn,hnext,he⟩ := IndexedRecordTraversal.iterate_run outer callback
    Candidate.payload (callbackCost W s d xs axis assignment)
    (invariant W s d xs axis remote assignment target) suffix
    (contract W s d xs axis remote assignment target suffix) entries base hinv v p f
  obtain ⟨hframe,⟨out,hout,ht⟩,_⟩ := hnext
  change out = target at ht
  rw [ht] at hout
  change next.stacks 24 = encodeRecords (entries.foldl
    (collect s d xs axis remote assignment) acc) at hout
  rw [collect_fold] at hout
  exact ⟨n,next,hn,he,hframe,hout⟩

#print axioms collect_physical
#print axioms collect_fold
#print axioms contract
#print axioms typed_traversal_eval

#print axioms candidates_terms
#print axioms protected_workPorts
#print axioms traversal_eval
#print axioms traversal_fold
end GIR.Complexity.RetrievalCandidateTraversal
