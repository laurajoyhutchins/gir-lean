import GIR.Complexity.Machine.ProducerSelectorBlock
import GIR.Complexity.Machine.ProducerClusterWidth

/-! Measured loading of an unfiltered slot record. All the copies are
from the actual current key/axis sources, and no predicate is computed
by the source serializer. -/
namespace GIR.Complexity.ProducerSelectorBlock
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open GIR.Geography GIR.RobustRetrieval
open ProducerControl (radixWord copyWordResult copyWord_eval copyWord_output copyWord_stack_frame copyWord_register_frame)

private theorem transfer_eval (src dst : Fin 12) (hne : src ≠ dst)
    (bits : List Bool) (d : Data)
    (hs : d.stacks src = bits.reverse) (hd : d.stacks dst = []) :
    ∃ e, Eval (transfer src dst) (3*bits.length+3) d e ∧
      e.stacks src = [] ∧ e.stacks dst = bits ∧
      (∀ i, i ≠ src → i ≠ dst → e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 9 → i ≠ 10 → e.regs i = d.regs i) := by
  let e : Data := ⟨readRegs d.regs 9 10 none,StackRoutines.transferStacks src dst d.stacks⟩
  have he : Eval (transfer src dst) (3*(d.stacks src).length+3) d e :=
    .call _ (ListRegisterProgram.transfer_run src dst 9 10 hne (by decide) d.regs d.stacks)
  rw [hs,List.length_reverse] at he
  refine ⟨e,he,StackRoutines.transferStacks_src src dst d.stacks hne,?_,?_,?_⟩
  · change (StackRoutines.transferStacks src dst d.stacks) dst = _
    rw [StackRoutines.transferStacks_dst,hs,hd,List.reverse_reverse,List.append_nil]
  · intro i hi hj
    exact StackRoutines.transferStacks_frame src dst i d.stacks hi hj
  · intro i hi hj
    exact StackRoutines.readRegs_frame d.regs 9 10 i none hi hj

private theorem field_eval (bits tail : List Bool) (d : Data)
    (hs : d.stacks 6 = true::(Encoding.frame bits++tail)) (hp : d.stacks 3 = []) :
    ∃ e, Eval readField (6*bits.length+5) d e ∧
      e.stacks 6 = tail ∧ e.stacks 3 = bits.reverse ∧
      (∀ i, i ≠ 6 → i ≠ 3 → e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 9 → i ≠ 10 → i ≠ 11 → e.regs i = d.regs i) := by
  let e := RecordPrograms.state inner d false true (d.regs 11) tail bits.reverse
  refine ⟨e,readField_eval bits tail d hs hp,?_,?_,?_,?_⟩
  · exact RecordPrograms.state_source inner d false true (d.regs 11) tail bits.reverse
  · exact RecordPrograms.state_payload inner d false true (d.regs 11) tail bits.reverse
  · intro i hi hj
    exact RecordPrograms.state_stack_frame inner d false true (d.regs 11) tail bits.reverse i hi hj
  · intro i hi hj hk
    exact RecordPrograms.state_register_frame inner d false true (d.regs 11) tail bits.reverse i hi hj hk

structure SlotInput (u : Mask) (axis : Nat) (s : Slot) (d : Data) : Prop where
  record : d.stacks 7 = (payload s).reverse
  key : d.stacks 8 = u
  axisWord : d.stacks 9 = radixWord axis
  empty : ∀ i : Fin 12, i.val < 4 → d.stacks i = []
  innerEmpty : d.stacks 6 = []
  tmp : d.stacks 10 = []

set_option maxHeartbeats 4000000 in
/-- The two fields are physically consumed, including the inner
terminator. The routed variable index still has its reversed delimiter.
The two retained source words and all external ports are untouched. -/
theorem readSlot_eval (u : Mask) (axis : Nat) (s : Slot) (d : Data)
    (h : SlotInput u axis s d) :
    ∃ t e, t ≤ loadCost u axis s ∧ Eval readSlot t d e ∧
      ProducerSelectorRoute.Ready u s.mask axis s.edge.2 (projectState routeRegs routeStacks e) ∧
      e.stacks 6 = [] ∧ e.stacks 7 = [] ∧ e.stacks 10 = [] ∧
      (∀ i : Fin 12, 4 ≤ i.val → i ≠ 6 → i ≠ 7 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 15, 12 ≤ i.val → e.regs i = d.regs i) := by
  let idWord := radixWord s.edge.2
  let tail := true::(Encoding.frame idWord++[false])
  obtain ⟨a,ha,a7,a6,af,ar⟩ := transfer_eval 7 6 (by decide) (payload s) d h.record h.innerEmpty
  have a6' : a.stacks 6 = true::(Encoding.frame s.mask++tail) := a6
  have a3 : a.stacks 3 = [] := (af 3 (by decide) (by decide)).trans (h.empty 3 (by decide))
  obtain ⟨b,hb,b6,b3,bf,br⟩ := field_eval s.mask tail a a6' a3
  have b1 : b.stacks 1 = [] := (bf 1 (by decide) (by decide)).trans
    ((af 1 (by decide) (by decide)).trans (h.empty 1 (by decide)))
  obtain ⟨c,hc,c3,c1,cf,cr⟩ := transfer_eval 3 1 (by decide) s.mask b b3 b1
  have c6 : c.stacks 6 = tail := (cf 6 (by decide) (by decide)).trans b6
  obtain ⟨m,hm,m6,m3,mf,mr⟩ := field_eval idWord [false] c c6 c3
  let n := (StructuredProgram.Atom.pop (6 : Fin 12) (9 : Fin 15) 10).eval m
  have hn : Eval (atom (.pop 6 9 10)) 1 m n := .base (.atom _ _)
  have n6 : n.stacks 6 = [] := by
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,m6]
  have nf (i : Fin 12) (hi : i ≠ 6) : n.stacks i = m.stacks i := by
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hi]
  have nr (i : Fin 15) (hi : i ≠ 9) (hj : i ≠ 10) : n.regs i = m.regs i := by
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,hi,hj]
  have nframe (i : Fin 12) (h1 : i ≠ 1) (h3 : i ≠ 3) (h6 : i ≠ 6) (h7 : i ≠ 7) :
      n.stacks i = d.stacks i :=
    (nf i h6).trans ((mf i h6 h3).trans ((cf i h3 h1).trans ((bf i h6 h3).trans (af i h7 h6))))
  have n7 : n.stacks 7 = [] := (nf 7 (by decide)).trans
    ((mf 7 (by decide) (by decide)).trans ((cf 7 (by decide) (by decide)).trans
      ((bf 7 (by decide) (by decide)).trans a7)))
  have n1 : n.stacks 1 = s.mask :=
    (nf 1 (by decide)).trans ((mf 1 (by decide) (by decide)).trans c1)
  have n3 : n.stacks 3 = idWord.reverse := (nf 3 (by decide)).trans m3
  have n8 : n.stacks 8 = u :=
    (nframe 8 (by decide) (by decide) (by decide) (by decide)).trans h.key
  have n9 : n.stacks 9 = radixWord axis :=
    (nframe 9 (by decide) (by decide) (by decide) (by decide)).trans h.axisWord
  have n0 : n.stacks 0 = [] :=
    (nframe 0 (by decide) (by decide) (by decide) (by decide)).trans (h.empty 0 (by decide))
  have n2 : n.stacks 2 = [] :=
    (nframe 2 (by decide) (by decide) (by decide) (by decide)).trans (h.empty 2 (by decide))
  have n10 : n.stacks 10 = [] :=
    (nframe 10 (by decide) (by decide) (by decide) (by decide)).trans h.tmp
  let y := copyWordResult copyPorts 8 0 n
  have hy := copyWord_eval copyPorts 8 0 10 (by decide) (by decide) (by decide) (by decide) n n10
  have yf (i : Fin 12) (hi : i ≠ 0) : y.stacks i = n.stacks i :=
    copyWord_stack_frame copyPorts 8 0 i n hi
  have y0 : y.stacks 0 = u := by
    change (copyWordResult copyPorts 8 0 n).stacks 0 = _
    rw [copyWord_output,n8,n0,List.append_nil]
  let e := copyWordResult copyPorts 9 2 y
  have he := copyWord_eval copyPorts 9 2 10 (by decide) (by decide) (by decide) (by decide) y
    ((yf 10 (by decide)).trans n10)
  have ef (i : Fin 12) (hi : i ≠ 2) : e.stacks i = y.stacks i :=
    copyWord_stack_frame copyPorts 9 2 i y hi
  have e2 : e.stacks 2 = radixWord axis := by
    change (copyWordResult copyPorts 9 2 y).stacks 2 = _
    rw [copyWord_output,yf 9 (by decide),yf 2 (by decide),n9,n2,List.append_nil]
  have htrace := ha.seq (hb.seq (hc.seq (hm.seq (hn.seq (hy.seq (he.seq (.base (.skip _))))))))
  refine ⟨_,e,?_,htrace,?_,?_,?_,?_,?_,?_⟩
  · unfold loadCost
    have hl : idWord.length = s.edge.2+1 := by simp [idWord,radixWord]
    have ha' : (radixWord axis).length = axis+1 := by simp [radixWord]
    simp only [hl,n8,yf 9 (by decide),n9,ha']
    omega
  · exact ⟨(ef 0 (by decide)).trans y0,(ef 1 (by decide)).trans ((yf 1 (by decide)).trans n1),
      e2,(ef 3 (by decide)).trans ((yf 3 (by decide)).trans n3)⟩
  · exact (ef 6 (by decide)).trans ((yf 6 (by decide)).trans n6)
  · exact (ef 7 (by decide)).trans ((yf 7 (by decide)).trans n7)
  · exact (ef 10 (by decide)).trans ((yf 10 (by decide)).trans n10)
  · intro i hi h6 h7
    have h0 : i ≠ 0 := by intro he; subst i; omega
    have h1 : i ≠ 1 := by intro he; subst i; omega
    have h2 : i ≠ 2 := by intro he; subst i; omega
    have h3 : i ≠ 3 := by intro he; subst i; omega
    exact (ef i h2).trans ((yf i h0).trans (nframe i h1 h3 h6 h7))
  · intro i hi
    have h9 : i ≠ 9 := by intro he; subst i; omega
    have h10 : i ≠ 10 := by intro he; subst i; omega
    have h11 : i ≠ 11 := by intro he; subst i; omega
    exact (copyWord_register_frame copyPorts 9 2 y i h9 h10).trans
      ((copyWord_register_frame copyPorts 8 0 n i h9 h10).trans
        ((nr i h9 h10).trans ((mr i h9 h10 h11).trans ((cr i h9 h10).trans
          ((br i h9 h10 h11).trans (ar i h9 h10))))))

#print axioms readSlot_eval

/-- Proof-side update of the two framed accumulators. The executable
callback does not call readRecords: it physically reads both fields,
scans the masks, and writes the original variable ID. -/
def update (u : Mask) (axis : Nat) (a : List Bool × List Bool)
    (bits : List Bool) : List Bool × List Bool :=
  match readRecords bits with
  | some ([mask,word],[]) =>
    (if disjoint u mask && !mask[axis]! then
       ProducerSelectorRoute.prepend word a.1 else a.1,
     if disjoint u mask && mask[axis]! then
       ProducerSelectorRoute.prepend word a.2 else a.2)
  | _ => a

def measure (d : Data) : List Bool × List Bool := (d.stacks 4,d.stacks 5)

def ValidPayload (u : Mask) (bits : List Bool) : Prop :=
  ∃ s : Slot, bits = payload s ∧ u.length = s.mask.length

def cost (u : Mask) (axis : Nat) (bits : List Bool) : Nat :=
  40*(bits.length+u.length+axis+1)+100

theorem slotCost_le (u : Mask) (axis : Nat) (s : Slot) :
    slotCost u axis s ≤ cost u axis (payload s) := by
  have hp : (payload s).length = 2*(s.mask.length+(s.edge.2+1))+5 := by
    unfold payload
    rw [encodeRecords_length]
    simp [radixWord] <;> omega
  unfold slotCost loadCost cost
  rw [hp]
  omega

set_option maxHeartbeats 4000000 in
theorem callback_contract (u : Mask) (axis : Nat) (ha : axis < u.length) :
    RecordPrograms.CallbackContractWithOn outer callback (fun _ => false)
      (cost u axis) (Invariant u axis)
      (fun bits a b => measure b = update u axis (measure a) bits)
      (ValidPayload u) := by
  intro bits tail base hv hi
  obtain ⟨s,rfl,hl⟩ := hv
  let d := RecordPrograms.state outer base false true false tail (payload s).reverse
  have df (i : Fin 12) (h11 : i ≠ 11) (h7 : i ≠ 7) :
      d.stacks i = base.stacks i :=
    RecordPrograms.state_stack_frame outer base false true false tail (payload s).reverse i h11 h7
  have d11 : d.stacks 11 = tail := RecordPrograms.state_source outer base false true false tail (payload s).reverse
  have d7 : d.stacks 7 = (payload s).reverse := RecordPrograms.state_payload outer base false true false tail (payload s).reverse
  obtain ⟨t,a,ht,he,hready,a6,a7,a10,af,ar⟩ := readSlot_eval u axis s d
    ⟨d7,(df 8 (by decide) (by decide)).trans hi.1,
      (df 9 (by decide) (by decide)).trans hi.2.1,
      (fun i hlt => (df i (by intro h; subst i; omega)
        (by intro h; subst i; omega)).trans (hi.2.2.1 i hlt)),
      (df 6 (by decide) (by decide)).trans hi.2.2.2.1,
      (df 10 (by decide) (by decide)).trans hi.2.2.2.2.2⟩
  obtain ⟨v,b,hv',hb,bz,b4,b5⟩ :=
    ProducerSelectorRoute.command_eval u s.mask axis s.edge.2
      (projectState routeRegs routeStacks a) hl ha hready
  let e := embedState routeRegs routeStacks a b
  have hrun := eval_liftCommand_from_state ProducerSelectorRoute.command 0 4
    routeRegs routeStacks a routeRegs_inj routeStacks_inj hb
  have ef (i : Fin 12) (hi : 6 ≤ i.val) : e.stacks i = a.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    have hlt : (routeStacks j).val < 6 := j.isLt
    rw [hj] at hlt
    omega
  have er (i : Fin 15) (hi : 12 ≤ i.val) : e.regs i = d.regs i := by
    apply Eq.trans _ (ar i hi)
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    have hlt : (routeRegs j).val < 12 := j.isLt
    rw [hj] at hlt
    omega
  have es (i : Fin 6) : e.stacks (routeStacks i) = b.stacks i :=
    embedState_stack routeRegs routeStacks a b routeStacks_inj i
  have e11 : e.stacks 11 = tail :=
    (ef 11 (by decide)).trans ((af 11 (by decide) (by decide) (by decide)).trans d11)
  have e7 : e.stacks 7 = [] := (ef 7 (by decide)).trans a7
  have hself : RecordPrograms.state outer e false true false tail [] = e :=
    RecordPrograms.state_eq_self outer e false true false tail []
      ((er 12 (by decide)).trans (RecordPrograms.state_tag outer base false true false tail (payload s).reverse))
      ((er 13 (by decide)).trans (RecordPrograms.state_present outer base false true false tail (payload s).reverse))
      ((er 14 (by decide)).trans (RecordPrograms.state_found outer base false true false tail (payload s).reverse))
      e11 e7
  refine ⟨t+(v+1),e,?_,?_,?_,?_⟩
  · have hcost := slotCost_le u axis s
    unfold slotCost at hcost
    omega
  · refine ⟨?_,?_,?_,(ef 6 (by decide)).trans a6,e7,(ef 10 (by decide)).trans a10⟩
    · exact (ef 8 (by decide)).trans ((af 8 (by decide) (by decide) (by decide)).trans
        ((df 8 (by decide) (by decide)).trans hi.1))
    · exact (ef 9 (by decide)).trans ((af 9 (by decide) (by decide) (by decide)).trans
        ((df 9 (by decide) (by decide)).trans hi.2.1))
    · intro i hlt
      let j : Fin 6 := ⟨i.val,by omega⟩
      have hj : routeStacks j = i := Fin.ext rfl
      rw [← hj,es]
      exact bz j hlt
  · have a4 : a.stacks 4 = base.stacks 4 :=
      (af 4 (by decide) (by decide) (by decide)).trans (df 4 (by decide) (by decide))
    have a5 : a.stacks 5 = base.stacks 5 :=
      (af 5 (by decide) (by decide) (by decide)).trans (df 5 (by decide) (by decide))
    change (e.stacks 4,e.stacks 5) = _
    rw [show e.stacks 4 = b.stacks 4 from es 4,show e.stacks 5 = b.stacks 5 from es 5,b4,b5]
    change ( (if disjoint u s.mask && !s.mask[axis]! then _ else a.stacks 4),
       (if disjoint u s.mask && s.mask[axis]! then _ else a.stacks 5)) = _
    rw [a4,a5]
    simp only [update,payload,readRecords_encodeRecords,measure]
  · rw [hself]
    exact he.seq hrun

theorem update_payload (u : Mask) (axis : Nat) (s : Slot) (l r : List Nat) :
    update u axis (encodeRecords (l.map radixWord),encodeRecords (r.map radixWord)) (payload s) =
      (encodeRecords ((ProducerSelectorRoute.step u axis (l,r) s).1.map radixWord),
       encodeRecords ((ProducerSelectorRoute.step u axis (l,r) s).2.map radixWord)) := by
  simp only [update,payload,readRecords_encodeRecords,ProducerSelectorRoute.step]
  cases hd : disjoint u s.mask <;> cases hs : s.mask[axis]! <;>
    simp only [hd,hs,Bool.false_and,Bool.true_and,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,List.map_cons,ProducerSelectorRoute.prepend,Encoding.encodeList]

/-- Scan the physical records in reverse slot order and account for
each occurrence, with no injectivity assumption on variable IDs. -/
theorem fold_payload (u : Mask) (axis : Nat) (bs : List Slot) (l r : List Nat) :
    (bs.map payload).foldl (update u axis)
      (encodeRecords (l.map radixWord),encodeRecords (r.map radixWord)) =
      (encodeRecords (((bs.foldl (ProducerSelectorRoute.step u axis) (l,r)).1).map radixWord),
       encodeRecords (((bs.foldl (ProducerSelectorRoute.step u axis) (l,r)).2).map radixWord)) := by
  induction bs generalizing l r with
  | nil => rfl
  | cons s bs ih =>
    simp only [List.map_cons,List.foldl_cons,update_payload]
    exact ih _ _

set_option maxHeartbeats 4000000 in
theorem command_eval (u : Mask) (axis : Nat) (block : List Slot)
    (l r : List Nat) (suffix : List Bool) (d : Data)
    (ha : axis < u.length) (hl : ∀ s ∈ block, u.length = s.mask.length)
    (hs : d.stacks 11 = source block++suffix)
    (hi : Invariant u axis d) (hacc : Accumulators l r d) :
    ∃ t e, Eval command t d e ∧
      t ≤ 3+RecordPrograms.budget (cost u axis) (block.reverse.map payload) ∧
      e.stacks 11 = suffix ∧ Invariant u axis e ∧
      Accumulators (ProducerLocalCheckSpec.ids block u axis false++l)
        (ProducerLocalCheckSpec.ids block u axis true++r) e := by
  let rs := block.reverse.map payload
  have valid : ∀ bits ∈ rs, ValidPayload u bits := by
    intro bits hb
    obtain ⟨s,hmem,rfl⟩ := List.mem_map.mp hb
    exact ⟨s,rfl,hl s (by simpa using hmem)⟩
  obtain ⟨t,base,ht,hbase,hvis,he⟩ :=
    RecordPrograms.iterate_run_with_on outer callback (fun _ => false)
      (cost u axis) (Invariant u axis)
      (fun bits a b => measure b = update u axis (measure a) bits)
      (ValidPayload u) (callback_contract u axis ha) rs suffix d valid hi
      (d.regs 12) (d.regs 13) (d.regs 14)
  have hself := RecordPrograms.state_eq_self outer d (d.regs 12) (d.regs 13) (d.regs 14)
    (encodeRecords rs++suffix) [] rfl rfl rfl hs hi.2.2.2.2.1
  rw [hself] at he
  have hunread (ys : List (List Bool)) :
      RecordPrograms.unread (fun _ => false) ys suffix = suffix := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [RecordPrograms.unread] using ih
  let e := RecordPrograms.state outer base false true (rs.any fun _ => false)
    (RecordPrograms.unread (fun _ => false) rs suffix) []
  have hf (i : Fin 12) (h11 : i ≠ 11) (h7 : i ≠ 7) :
      e.stacks i = base.stacks i :=
    RecordPrograms.state_stack_frame outer base false true (rs.any fun _ => false)
      (RecordPrograms.unread (fun _ => false) rs suffix) [] i h11 h7
  have hfold := hvis.fold_of_false (fun _ _ => rfl) measure (update u axis) (fun _ _ _ h => h)
  have hd : measure d = (encodeRecords (l.map radixWord),encodeRecords (r.map radixWord)) :=
    Prod.ext hacc.1 hacc.2
  rw [hd,show rs = block.reverse.map payload from rfl,fold_payload,
    ProducerSelectorRoute.reverseFold] at hfold
  refine ⟨t,e,he,ht,?_,?_,?_⟩
  · change (RecordPrograms.state outer base false true _ _ []).stacks outer.source = _
    rw [RecordPrograms.state_source,hunread]
  · refine ⟨(hf 8 (by decide) (by decide)).trans hbase.1,
      (hf 9 (by decide) (by decide)).trans hbase.2.1,?_,
      (hf 6 (by decide) (by decide)).trans hbase.2.2.2.1,?_,
      (hf 10 (by decide) (by decide)).trans hbase.2.2.2.2.2⟩
    · intro i hlt
      exact (hf i (by intro h; subst i; omega) (by intro h; subst i; omega)).trans (hbase.2.2.1 i hlt)
    · exact RecordPrograms.state_payload outer base _ _ _ _ _
  · exact ⟨(hf 4 (by decide) (by decide)).trans (congrArg Prod.fst hfold),
      (hf 5 (by decide) (by decide)).trans (congrArg Prod.snd hfold)⟩

#print axioms callback_contract
#print axioms command_eval


/-! The occupied-block flags are just a two-element instance of the
already qualified physical coordinate scan. No new equality routine,
and no precomputed activation Boolean, is required. The reversed
output is exactly the payload order required by the frame writer. -/
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

theorem occupiedFlags_eval (left right color : Nat)
    (d : ProducerClusterWidth.Data)
    (hs : d.stacks 0 = encodeRecords [binaryNat left,binaryNat right])
    (hp : d.stacks 1 = [])
    (hq : ProducerClusterWidth.Invariant (binaryNat color) d)
    (hf : d.stacks 5 = []) :
    ∃ t e, t ≤ 3+RecordPrograms.budget
        (fun bits => 20*(bits.length+(binaryNat color).length+1)+5)
        [binaryNat left,binaryNat right] ∧
      Eval ProducerClusterWidth.command t d e ∧
      e.stacks 0 = [] ∧ e.stacks 1 = [] ∧
      ProducerClusterWidth.Invariant (binaryNat color) e ∧
      e.stacks 5 = [color == right,color == left] := by
  obtain ⟨t,e,ht,he,e0,e1,ei,ef,_⟩ :=
    ProducerClusterWidth.command_eval (binaryNat color)
      [binaryNat left,binaryNat right] [] d (by simpa using hs) hp hq
  have hcmp (a : Nat) :
      decide (binaryNat a = binaryNat color) = (color == a) := by
    apply Bool.eq_iff_iff.mpr
    simp [ProducerClusterWidth.binary_eq,eq_comm]
  refine ⟨t,e,ht,he,e0,e1,ei,?_⟩
  simpa [hf,hcmp] using ef

#print axioms occupiedFlags_eval

end GIR.Complexity.ProducerSelectorBlock
