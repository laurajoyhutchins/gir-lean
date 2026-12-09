import GIR.Complexity.Machine.RetrievalCoordinates
import GIR.Complexity.Machine.RetrievalFactorEmission

/-! A fixed physical retrieval-record producer. The caller supplies the
actual mask words, unary cutoff, reverse mismatch-bit cursor and existing
record-list accumulator. The command builds coordinates, computes and
normalizes the signed coefficient, and emits precisely when its computed
sign-word presence and the caller's physical selection bit both hold.
Address comparison, selection computation, input reload and sparse
collision merging are distinct upstream/downstream obligations. -/
namespace GIR.Complexity.PhysicalRetrievalFactor
open GIR.Algebra GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding BinaryArithmetic
open SubexpNormalizeProgram (filterState)

abbrev Data := StructuredProgram.State 21 26
abbrev Code := Cmd 21 26

def termRegs : Fin 16 → Fin 21 := Fin.castAdd 5
def termStacks : Fin 22 → Fin 26 := Fin.castAdd 4
theorem termRegs_inj : Function.Injective termRegs := Fin.castAdd_injective 16 5
theorem termStacks_inj : Function.Injective termStacks := Fin.castAdd_injective 22 4

def coordRegs : Fin 4 → Fin 21 := ![16,17,18,19]
def coordStacks : Fin 2 → Fin 26 := ![22,21]
theorem coordRegs_inj : Function.Injective coordRegs := by decide
theorem coordStacks_inj : Function.Injective coordStacks := by decide

def emitRegs : Fin 3 → Fin 21 := ![16,17,8]
def emitStacks : Fin 4 → Fin 26 := ![21,25,24,23]
theorem emitRegs_inj : Function.Injective emitRegs := by decide
theorem emitStacks_inj : Function.Injective emitStacks := by decide

def coordinates : Code :=
  liftCommand (.base RetrievalCoordinates.command) 0 1 coordRegs coordStacks
def term : Code := liftCommand RetrievalTerm.command 5 21 termRegs termStacks
def select : Code := .base (.atom (.band 8 8 20))
def emit : Code := liftCommand RetrievalFactorEmission.command 0 2 emitRegs emitStacks
def command : Code := .seq coordinates (.seq term (.seq select emit))

def termView (a : Data) := projectState termRegs termStacks a

theorem initial_key_other (rs : Fin 8 → Bool) (s t : Mask) (d : Nat)
    (key : List Bool) (i : Fin 22) (hi : i ≠ 21) :
    (RetrievalTerm.initial rs s t d []).stacks i =
      (RetrievalTerm.initial rs s t d key).stacks i := by
  unfold RetrievalTerm.initial
  by_cases h : ∃ j, RetrievalTerm.retrieveStacks j = i
  · obtain ⟨j,rfl⟩ := h
    rw [embedState_stack _ _ _ _ RetrievalTerm.retrieveStacks_inj,
        embedState_stack _ _ _ _ RetrievalTerm.retrieveStacks_inj]
  · rw [embedState_stack_frame _ _ _ _ i h,embedState_stack_frame _ _ _ _ i h]
    simp [hi]

theorem initial_key (rs : Fin 8 → Bool) (s t : Mask) (d : Nat) (key : List Bool) :
    (RetrievalTerm.initial rs s t d key).stacks 21 = key := by
  unfold RetrievalTerm.initial
  rw [RetrievalTerm.retrieve_side _ _ 21 (by decide)]
  simp

theorem coord_reg_frame (a : Data) (b : RetrievalCoordinates.Data)
    (i : Fin 21) (hi : i.val < 16 ∨ i.val = 20) :
    (embedState coordRegs coordStacks a b).regs i = a.regs i := by
  apply embedState_register_frame
  rintro ⟨j,hj⟩
  have h : 16 ≤ (coordRegs j).val ∧ (coordRegs j).val < 20 := by
    fin_cases j <;> decide
  rw [hj] at h
  omega

theorem coord_stack_frame (a : Data) (b : RetrievalCoordinates.Data)
    (i : Fin 26) (h21 : i ≠ 21) (h22 : i ≠ 22) :
    (embedState coordRegs coordStacks a b).stacks i = a.stacks i := by
  apply embedState_stack_frame
  rintro ⟨j,hj⟩
  fin_cases j
  · exact h22 hj.symm
  · exact h21 hj.symm

theorem term_stack_frame (a : Data) (b : RetrievalTerm.Data)
    (i : Fin 26) (hi : 22 ≤ i.val) :
    (embedState termRegs termStacks a b).stacks i = a.stacks i := by
  apply embedState_stack_frame
  rintro ⟨j,hj⟩
  have h : (termStacks j).val < 22 := j.isLt
  rw [hj] at h
  omega

theorem term_reg_frame (a : Data) (b : RetrievalTerm.Data) :
    (embedState termRegs termStacks a b).regs 20 = a.regs 20 := by
  apply embedState_register_frame
  rintro ⟨j,hj⟩
  have h : (termRegs j).val < 16 := j.isLt
  rw [hj] at h
  omega

/-- The output key is generated on the exact port consumed by RetrievalTerm. -/
theorem coordinates_eval (a : Data) (rs : Fin 8 → Bool) (s t : Mask) (d : Nat)
    (bs : List Bool) (ha : termView a = RetrievalTerm.initial rs s t d [])
    (hb : a.stacks 22 = bs.reverse) :
    ∃ b, Eval coordinates (9*bs.length+5) a b ∧
      termView b = RetrievalTerm.initial rs s t d
        (encodeRecords ((bs.map RetrievalCoordinates.degree).map binaryNat)) ∧
      b.stacks 22 = [] ∧
      (∀ i : Fin 26, i ≠ 21 → i ≠ 22 → b.stacks i = a.stacks i) ∧
      b.regs 20 = a.regs 20 := by
  let r := a.regs ∘ coordRegs
  have hk : a.stacks 21 = [] := by
    exact (congrArg (fun z : RetrievalTerm.Data => z.stacks 21) ha).trans
      (initial_key rs s t d [])
  have hp : projectState coordRegs coordStacks a =
      RetrievalCoordinates.state r bs.reverse [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> first | exact hb | exact hk
  obtain ⟨q,hq⟩ := RetrievalCoordinates.command_eval r bs
  let z := RetrievalCoordinates.ready q [] (encodeRecords (RetrievalCoordinates.words bs))
  let b := embedState coordRegs coordStacks a z
  have hrun : Eval (.base RetrievalCoordinates.command) (9*bs.length+4)
      (projectState coordRegs coordStacks a) z := by
    rw [hp]
    exact .base hq
  have he := eval_liftCommand_from_state (.base RetrievalCoordinates.command) 0 1
    coordRegs coordStacks a coordRegs_inj coordStacks_inj hrun
  refine ⟨b,he,?_,?_,?_,?_⟩
  · apply congrArg₂ StructuredProgram.State.mk
    · funext i
      change b.regs (termRegs i) = _
      rw [coord_reg_frame a z _ (Or.inl i.isLt)]
      exact congrArg (fun x : RetrievalTerm.Data => x.regs i) ha
    · funext i
      by_cases hi : i = 21
      · subst i
        change b.stacks (coordStacks 1) = _
        rw [embedState_stack coordRegs coordStacks a z coordStacks_inj 1]
        change encodeRecords (RetrievalCoordinates.words bs) = _
        rw [RetrievalCoordinates.words_degree]
        exact (initial_key rs s t d (encodeRecords ((bs.map RetrievalCoordinates.degree).map binaryNat))).symm
      · change b.stacks (termStacks i) = _
        have h21 : termStacks i ≠ 21 := by
          intro h
          apply hi
          exact termStacks_inj (show termStacks i = termStacks 21 from h)
        have h22 : termStacks i ≠ 22 := by
          intro h
          have hh : (termStacks i).val < 22 := i.isLt
          rw [h] at hh
          omega
        rw [coord_stack_frame a z _ h21 h22]
        exact (congrArg (fun x : RetrievalTerm.Data => x.stacks i) ha).trans
          (initial_key_other rs s t d _ i hi)
  · exact embedState_stack coordRegs coordStacks a z coordStacks_inj 0
  · exact coord_stack_frame a z
  · exact coord_reg_frame a z 20 (Or.inr rfl)

theorem select_eval (a : Data) :
    ∃ b, Eval select 1 a b ∧ b.stacks = a.stacks ∧
      b.regs 8 = (a.regs 8 && a.regs 20) := by
  let b := (StructuredProgram.Atom.band (8 : Fin 21) (8 : Fin 21) 20).eval a
  exact ⟨b,.base (.atom _ _),rfl,rfl⟩

/-- One physical candidate record, with zero and inactive candidates omitted.
The encoded accumulator is extended by one record at most. The bound charges
the coordinate loop, coefficient machine, and full payload reversal/writing;
it never charges an unimplemented coefficient or serializer as one step. -/
theorem command_eval (a : Data) (rs : Fin 8 → Bool) (s t : Mask) (d : Nat)
    (hl : s.length = t.length) (bs : List Bool) (active : Bool)
    (acc : List (List Bool))
    (ha : termView a = RetrievalTerm.initial rs s t d [])
    (hb : a.stacks 22 = bs.reverse) (hs : a.regs 20 = active)
    (h23 : a.stacks 23 = []) (h24 : a.stacks 24 = encodeRecords acc)
    (h25 : a.stacks 25 = []) :
    let c := GIR.Linear.coefficient s t d
    let payload := (termWords binaryNat (bs.map RetrievalCoordinates.degree,c)).payload
    ∃ u out, u ≤ 2700*(s.length+2)^3+9*bs.length+8*payload.length+23 ∧
      Eval command u a out ∧
      out.stacks 24 = encodeRecords
        (RetrievalFactorEmission.consIf (decide (c ≠ 0) && active) payload acc) ∧
      out.stacks 21 = [] ∧ out.stacks 22 = [] ∧ out.stacks 23 = [] ∧
      out.stacks 25 = [] := by
  let c := GIR.Linear.coefficient s t d
  let e := bs.map RetrievalCoordinates.degree
  let payload := (termWords binaryNat (e,c)).payload
  obtain ⟨b,hbRun,hbView,hb22,hbFrame,hbReg⟩ :=
    coordinates_eval a rs s t d bs ha hb
  obtain ⟨u,z,hu,hz,hpayload,_,_,_,_,hnz⟩ :=
    RetrievalTerm.command_eval_presence rs s t d hl e
  rw [← hbView] at hz
  let p := embedState termRegs termStacks b z
  have hp := eval_liftCommand_from_state RetrievalTerm.command 5 21
    termRegs termStacks b termRegs_inj termStacks_inj hz
  have hp21 : p.stacks 21 = payload :=
    (embedState_stack termRegs termStacks b z termStacks_inj 21).trans hpayload
  have hp22 : p.stacks 22 = [] := (term_stack_frame b z 22 (by decide)).trans hb22
  have hp23 : p.stacks 23 = [] := (term_stack_frame b z 23 (by decide)).trans
    ((hbFrame 23 (by decide) (by decide)).trans h23)
  have hp24 : p.stacks 24 = encodeRecords acc :=
    (term_stack_frame b z 24 (by decide)).trans ((hbFrame 24 (by decide) (by decide)).trans h24)
  have hp25 : p.stacks 25 = [] := (term_stack_frame b z 25 (by decide)).trans
    ((hbFrame 25 (by decide) (by decide)).trans h25)
  have hp8 : p.regs 8 = decide (c ≠ 0) :=
    (embedState_register termRegs termStacks b z termRegs_inj 8).trans hnz
  have hp20 : p.regs 20 = active := (term_reg_frame b z).trans (hbReg.trans hs)
  obtain ⟨q,hq,hqS,hqR⟩ := select_eval p
  let keep := decide (c ≠ 0) && active
  have hsrc : projectState emitRegs emitStacks q =
      filterState (q.regs 16) (q.regs 17) keep payload [] (encodeRecords acc) [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i
      · rfl
      · rfl
      · change q.regs 8 = keep
        exact hqR.trans (by rw [hp8,hp20])
    · funext i
      fin_cases i
      · exact (congrFun hqS 21).trans hp21
      · exact (congrFun hqS 25).trans hp25
      · exact (congrFun hqS 24).trans hp24
      · exact (congrFun hqS 23).trans hp23
  obtain ⟨v,hv,he⟩ := RetrievalFactorEmission.command_eval
    (q.regs 16) (q.regs 17) keep payload [] acc
  let f := filterState false true false [] []
    (encodeRecords (RetrievalFactorEmission.consIf keep payload acc)) []
  change Eval RetrievalFactorEmission.command v _ f at he
  rw [← hsrc] at he
  let out := embedState emitRegs emitStacks q f
  have hf := eval_liftCommand_from_state RetrievalFactorEmission.command 0 2
    emitRegs emitStacks q emitRegs_inj emitStacks_inj he
  refine ⟨(9*bs.length+5)+((u+1)+(1+(v+1))),out,?_,
    hbRun.seq (hp.seq (hq.seq hf)),?_,?_,?_,?_,?_⟩
  · change (9*bs.length+5)+((u+1)+(1+(v+1))) ≤ 2700*(s.length+2)^3+9*bs.length+8*payload.length+23
    omega
  · exact embedState_stack emitRegs emitStacks q f emitStacks_inj 2
  · exact embedState_stack emitRegs emitStacks q f emitStacks_inj 0
  · have hframe : ¬ ∃ j, emitStacks j = 22 := by decide
    exact (embedState_stack_frame emitRegs emitStacks q f 22 hframe).trans
      ((congrFun hqS 22).trans hp22)
  · exact embedState_stack emitRegs emitStacks q f emitStacks_inj 3
  · exact embedState_stack emitRegs emitStacks q f emitStacks_inj 1


/-- The size of the actual canonical record is linear in both widths.
The magnitude bound is inherited from the actual coefficient execution,
not inferred from a free numerical-size oracle. -/
theorem payload_width (rs : Fin 8 → Bool) (s t : Mask) (d : Nat)
    (hl : s.length = t.length) (bs : List Bool) :
    (termWords binaryNat (bs.map RetrievalCoordinates.degree,
      GIR.Linear.coefficient s t d)).payload.length ≤
      2*(s.length+1)+4*bs.length+3 := by
  obtain ⟨u,z,_,_,_,_,hm,_,hw,_⟩ :=
    SignedRetrieval.command_eval_fields_sign rs s t d hl
  have hmag := CanonicalTermFrame.normalized_width (z.stacks 0)
  rw [hm] at hmag
  have hcoord : (((bs.map RetrievalCoordinates.degree).map binaryNat).map List.length).sum =
      bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [ih]
      cases b <;> change 1+bs.length = bs.length+1 <;> omega
  rw [TermWords.payload_length]
  change 2*(binaryNat (GIR.Linear.coefficient s t d).natAbs).length +
    2*(((bs.map RetrievalCoordinates.degree).map binaryNat).map List.length).sum +
    2*((bs.map RetrievalCoordinates.degree).map binaryNat).length+3 ≤ _
  rw [hcoord,List.length_map,List.length_map]
  omega

/-- The coordinate representation agrees with the existing geography
definition, including its zip truncation convention. This theorem does
not assert that the address comparison has itself been executed. -/
def mismatchBits (x y : List Nat) : List Bool :=
  List.zipWith (fun a b => !(a == b)) x y

theorem mismatch_degree (x y : List Nat) :
    (mismatchBits x y).map RetrievalCoordinates.degree = GIR.Geography.mismatches x y := by
  induction x generalizing y with
  | nil => rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      by_cases h : a = b <;>
        simp [mismatchBits,GIR.Geography.mismatches,RetrievalCoordinates.degree,h,
          ← ih y]

/-- The original canonical term parser recovers the exact coefficient and
key. No alternate polynomial record schema is introduced. -/
theorem payload_roundtrip (e : Exponent) (c : Int) :
    (termWords binaryNat (e,c)).term = (e,c) :=
  termWords_term binaryNat BatchRecordModel.binaryNat_toNat (e,c)

#print axioms payload_width
#print axioms mismatch_degree
#print axioms payload_roundtrip

#print axioms coordinates_eval
#print axioms select_eval
#print axioms command_eval
end GIR.Complexity.PhysicalRetrievalFactor
