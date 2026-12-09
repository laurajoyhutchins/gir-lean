import GIR.Complexity.Machine.ProducerSelectorArchive

/-! Straight-line execution proofs for the fixed selector archive row.
Every stack equation below is the effect of a measured instruction
sequence, not a semantic write inserted between commands. -/
namespace GIR.Complexity.ProducerSelectorArchive
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ProducerControl (radixWord copyWord copyWord_eval copyWordResult copyWord_output copyWord_stack_frame)

private theorem embed_effect {r s : Nat} (regs : Fin r → Fin 19) (st : Fin s → Fin 20)
    (hinj : Function.Injective st) (d : Data) (out : State r s)
    (F : Fin 20 → List Bool)
    (h : ∀ j, out.stacks j = F (st j))
    (hf : ∀ i, (∀ j, st j ≠ i) → d.stacks i = F i) :
    ∀ i, (embedState regs st d out).stacks i = F i := by
  intro i
  by_cases hi : ∃ j, st j = i
  · obtain ⟨j,rfl⟩ := hi
    exact (embedState_stack regs st d out hinj j).trans (h j)
  · have hne : ∀ j, st j ≠ i := fun j hj => hi ⟨j,hj⟩
    apply Eq.trans _ (hf i hne)
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hne j hj

private theorem load_eval (dst : Fin 20) (hd17 : dst ≠ 17) (hd18 : dst ≠ 18)
    (d : Data) (bits tail : List Bool)
    (hs : d.stacks 17 = true::(Encoding.frame bits++tail))
    (hp : d.stacks 18 = []) (hd : d.stacks dst = []) :
    ∃ e, Eval (load dst) (9*bits.length+8) d e ∧
      ∀ i, e.stacks i = if i = 17 then tail else if i = dst then bits else d.stacks i := by
  obtain ⟨e,he,es,ep,ed,ef⟩ :=
    ProducerFieldLoader.readField_eval ports dst hd17 hd18 d bits tail hs hp hd
  refine ⟨e,he,?_⟩
  intro i
  by_cases h17 : i = 17
  · subst i; exact es
  by_cases hi : i = dst
  · subst i; simpa only [if_neg hd17,if_pos rfl] using ed
  simp only [if_neg h17,if_neg hi]
  by_cases h18 : i = 18
  · subst i; exact ep.trans hp.symm
  exact ef i h17 h18 hi

private theorem initWord_eval (i : Fin 20) (d : Data) :
    ∃ e, Eval (initWord i) 2 d e ∧
      ∀ j, e.stacks j = if j = i then false::d.stacks i else d.stacks j := by
  let a := (StructuredProgram.Atom.set (s:=20) (15 : Fin 19) false).eval d
  let e := (StructuredProgram.Atom.push i (15 : Fin 19)).eval a
  refine ⟨e,.seq (.base (.atom _ _)) (.base (.atom _ _)),?_⟩
  intro j
  by_cases h : j = i <;>
    simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
      execInstr,h]

private theorem clear_eval (i : Fin 20) (d : Data) :
    ∃ e, Eval (clear i) (2*(d.stacks i).length+3) d e ∧
      ∀ j, e.stacks j = if j = i then [] else d.stacks j := by
  let e : Data := ⟨readRegs d.regs 15 16 none,StackRoutines.clearStacks i d.stacks⟩
  refine ⟨e,.call _ (ListRegisterProgram.clear_run i 15 16 d.regs d.stacks),?_⟩
  intro j
  by_cases h : j = i <;> simp [e,StackRoutines.clearStacks,h]

private theorem copyAxis_eval (axis : Nat) (d : Data)
    (ha : d.stacks 9 = radixWord axis) (hd : d.stacks 2 = []) (ht : d.stacks 10 = []) :
    ∃ e, Eval (copyWord copyPorts 9 2 10) (7*(axis+1)+5) d e ∧
      ∀ i, e.stacks i = if i = 2 then radixWord axis else d.stacks i := by
  let e := copyWordResult copyPorts 9 2 d
  have he := copyWord_eval copyPorts 9 2 10 (by decide) (by decide) (by decide) (by decide) d ht
  have hl : (radixWord axis).length = axis+1 := by simp [radixWord]
  rw [ha,hl] at he
  refine ⟨e,he,?_⟩
  intro i
  by_cases hi : i = 2
  · subst i
    change (copyWordResult copyPorts 9 2 d).stacks 2 = radixWord axis
    rw [copyWord_output,ha,hd,List.append_nil]
  · rw [if_neg hi]
    exact copyWord_stack_frame copyPorts 9 2 i d hi

private theorem block_eval (axis : Nat) (b : List Slot) (u : Mask) (d : Data)
    (ha : Admitted axis b u)
    (hs : d.stacks 11 = ProducerSelectorBlock.source b)
    (hi : ProducerSelectorBlock.Invariant u axis (projectState blockRegs blockStacks d))
    (hc : ProducerSelectorBlock.Accumulators [] [] (projectState blockRegs blockStacks d)) :
    ∃ t e, Eval block t d e ∧
      t ≤ 4+RecordPrograms.budget (ProducerSelectorBlock.cost u axis)
        (b.reverse.map ProducerSelectorBlock.payload) ∧
      ∀ i, e.stacks i =
        if i = 4 then encodeRecords ((ProducerLocalCheckSpec.ids b u axis false).map radixWord)
        else if i = 5 then encodeRecords ((ProducerLocalCheckSpec.ids b u axis true).map radixWord)
        else if i = 11 then [] else d.stacks i := by
  let v := projectState blockRegs blockStacks d
  obtain ⟨t,z,he,ht,z11,zi,zc⟩ :=
    ProducerSelectorBlock.command_eval u axis b [] [] [] v ha.1 ha.2.1
      (by simpa using hs) hi hc
  let e := embedState blockRegs blockStacks d z
  refine ⟨t+1,e,eval_liftCommand_from_state ProducerSelectorBlock.command 11 4
    blockRegs blockStacks d blockRegs_inj blockStacks_inj he,by omega,?_⟩
  apply embed_effect blockRegs blockStacks blockStacks_inj d z
  · intro i
    fin_cases i
    · exact (zi.2.2.1 0 (by decide)).trans (hi.2.2.1 0 (by decide)).symm
    · exact (zi.2.2.1 1 (by decide)).trans (hi.2.2.1 1 (by decide)).symm
    · exact (zi.2.2.1 2 (by decide)).trans (hi.2.2.1 2 (by decide)).symm
    · exact (zi.2.2.1 3 (by decide)).trans (hi.2.2.1 3 (by decide)).symm
    · simpa only [List.append_nil] using zc.1
    · simpa only [List.append_nil] using zc.2
    · exact zi.2.2.2.1.trans hi.2.2.2.1.symm
    · exact zi.2.2.2.2.1.trans hi.2.2.2.2.1.symm
    · exact zi.1.trans hi.1.symm
    · exact zi.2.1.trans hi.2.1.symm
    · exact zi.2.2.2.2.2.trans hi.2.2.2.2.2.symm
    · exact z11
  · intro i h
    have h4 : i ≠ 4 := fun he => h 4 he.symm
    have h5 : i ≠ 5 := fun he => h 5 he.symm
    have h11 : i ≠ 11 := fun he => h 11 he.symm
    simp [h4,h5,h11]

private theorem column_eval (axis : Nat) (b : List Slot) (u : Mask) (d : Data)
    (ha : Admitted axis b u)
    (hs : d.stacks 0 = encodeRecords (labelRows b)) (hp : d.stacks 1 = [])
    (hi : ProducerCoordinateColumn.Invariant axis (projectState colRegs colStacks d))
    (ho : d.stacks 19 = encodeRecords []) :
    ∃ t e, Eval column t d e ∧
      t ≤ 4+RecordPrograms.budget (ProducerCoordinateColumn.rowCost axis) (labelRows b)+
        (11*((labelCoords b axis).map List.length).sum+19*(labelRows b).length+6) ∧
      ∀ i, e.stacks i = if i = 0 then encodeRecords (labelCoords b axis)
        else if i = 19 then [] else d.stacks i := by
  let v := projectState colRegs colStacks d
  obtain ⟨t,z,ht,he,z0,z1,zi,z7⟩ :=
    ProducerCoordinateColumn.command_eval axis (labelRows b) v hs hp hi ho
      (labels_valid b u axis ha)
  rw [label_pick b u axis ha] at ht z0
  let e := embedState colRegs colStacks d z
  refine ⟨t+1,e,eval_liftCommand_from_state ProducerCoordinateColumn.command 0 0
    colRegs colStacks d colRegs_inj colStacks_inj he,by omega,?_⟩
  apply embed_effect colRegs colStacks colStacks_inj d z
  · intro i
    fin_cases i
    · exact z0
    · exact z1.trans hp.symm
    · exact zi.1.trans hi.1.symm
    · exact zi.2.1.trans hi.2.1.symm
    · exact zi.2.2.1.trans hi.2.2.1.symm
    · exact zi.2.2.2.1.trans hi.2.2.2.1.symm
    · exact zi.2.2.2.2.trans hi.2.2.2.2.symm
    · exact z7
  · intro i h
    have h0 : i ≠ 0 := fun he => h 0 he.symm
    have h19 : i ≠ 19 := fun he => h 7 he.symm
    simp [h0,h19]

private theorem flags_eval (axis color : Nat) (b : List Slot) (u : Mask) (d : Data)
    (hs : d.stacks 0 = encodeRecords (labelCoords b axis))
    (h1 : d.stacks 1 = []) (h2 : d.stacks 2 = []) (h3 : d.stacks 3 = [])
    (h6 : d.stacks 6 = []) (h13 : d.stacks 13 = [])
    (hq : d.stacks 12 = (binaryNat color).reverse) :
    ∃ t e, Eval flags t d e ∧
      t ≤ 26*((labelCoords b axis).map List.length).sum+40*(binaryNat color).length+80 ∧
      ∀ i, e.stacks i = if i = 0 then [] else if i = 13 then
        [(ProducerLocalCheckSpec.row b u axis color).left,(ProducerLocalCheckSpec.row b u axis color).right]
        else d.stacks i := by
  let a := (StructuredProgram.Atom.peek (0 : Fin 20) (18 : Fin 19) 16).eval d
  have ha : Eval (atom (.peek 0 18 16)) 1 d a := .base (.atom _ _)
  have af (i : Fin 20) : a.stacks i = d.stacks i := rfl
  cases b with
  | nil =>
    have hs0 : d.stacks 0 = [false] := hs
    have ag : a.regs 18 = false := by
      simp [a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
        execInstr,readRegs,hs0]
    let m := (StructuredProgram.Atom.pop (0 : Fin 20) (15 : Fin 19) 16).eval a
    have hm : Eval (atom (.pop 0 15 16)) 1 a m := .base (.atom _ _)
    have m0 : m.stacks 0 = [] := by
      simp [m,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
        execInstr,af,hs0]
    have mf (i : Fin 20) (hi : i ≠ 0) : m.stacks i = d.stacks i := by
      simp [m,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
        execInstr,af,hi]
    obtain ⟨z,hz,z5,zf⟩ := ProducerSelectorFlags.emptyFlags_eval
      (projectState flagRegs flagStacks m) ((mf 13 (by decide)).trans h13)
    let e := embedState flagRegs flagStacks m z
    have he := eval_liftCommand_from_state ProducerSelectorFlags.emptyFlags 0 5
      flagRegs flagStacks m flagRegs_inj flagStacks_inj hz
    refine ⟨1+((1+(3+1))+1),e,ha.seq (.ite_false ag (hm.seq he)),by simp [labelCoords]; omega,?_⟩
    apply embed_effect flagRegs flagStacks flagStacks_inj m z
    · intro i
      fin_cases i
      · exact (zf 0 (by decide)).trans m0
      · exact (zf 1 (by decide)).trans (mf 1 (by decide))
      · exact (zf 2 (by decide)).trans (mf 12 (by decide))
      · exact (zf 3 (by decide)).trans (mf 2 (by decide))
      · exact (zf 4 (by decide)).trans (mf 3 (by decide))
      · exact z5
      · exact (zf 6 (by decide)).trans (mf 6 (by decide))
    · intro i h
      have h0 : i ≠ 0 := fun he => h 0 he.symm
      have h13' : i ≠ 13 := fun he => h 5 he.symm
      simpa [h0,h13'] using mf i h0
  | cons s bs =>
    let l := s.labels.1[axis]!
    let r := s.labels.2[axis]!
    have hs' : d.stacks 0 = encodeRecords (ProducerSelectorFlags.labels l r) := hs
    have ag : a.regs 18 = true := by
      simp [a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
        execInstr,readRegs,hs',ProducerSelectorFlags.labels,Encoding.encodeList]
    have hready : ProducerSelectorFlags.Ready l r color (projectState flagRegs flagStacks a) :=
      ⟨(af 0).trans hs',(af 1).trans h1,⟨(af 12).trans hq,(af 2).trans h2,(af 3).trans h3⟩,
        (af 13).trans h13,(af 6).trans h6⟩
    obtain ⟨t,z,hz,ht,z5,z0,z1,z6,zi⟩ := ProducerSelectorFlags.command_eval l r color
      (projectState flagRegs flagStacks a) hready
    let e := embedState flagRegs flagStacks a z
    have he := eval_liftCommand_from_state ProducerSelectorFlags.command 0 5
      flagRegs flagStacks a flagRegs_inj flagStacks_inj hz
    refine ⟨1+((t+1)+1),e,ha.seq (.ite_true ag he),?_,?_⟩
    · simp only [labelCoords,List.head?_cons,ProducerSelectorFlags.labels,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      dsimp [l,r] at ht
      omega
    · apply embed_effect flagRegs flagStacks flagStacks_inj a z
      · intro i
        fin_cases i
        · exact z0
        · exact z1.trans h1.symm
        · exact zi.1.trans hq.symm
        · exact zi.2.1.trans h2.symm
        · exact zi.2.2.trans h3.symm
        · exact z5
        · exact z6.trans h6.symm
      · intro i h
        have h0 : i ≠ 0 := fun he => h 0 he.symm
        have h13' : i ≠ 13 := fun he => h 5 he.symm
        simpa [h0,h13'] using af i

private theorem frame_eval (r : ProducerLocalCheckSpec.CheckRow) (acc : List (List Bool)) (d : Data)
    (hr : d.stacks 5 = encodeRecords (r.rightIds.map radixWord))
    (hl : d.stacks 4 = encodeRecords (r.leftIds.map radixWord))
    (hf : d.stacks 13 = [r.left,r.right]) (ha : d.stacks 14 = encodeRecords acc)
    (hz : d.stacks 16 = []) :
    ∃ e, Eval frame (ProducerCheckRowFrame.allowance r+1) d e ∧
      ∀ i, e.stacks i = if i = 14 then encodeRecords (r.fields++acc)
        else if i = 4 ∨ i = 5 ∨ i = 13 then [] else d.stacks i := by
  obtain ⟨z,he,z3,z0,z1,z2,z4,z5⟩ :=
    ProducerCheckRowFrame.command_eval r acc (projectState frameRegs frameStacks d) hr hl hf ha hz
  let e := embedState frameRegs frameStacks d z
  refine ⟨e,eval_liftCommand_from_state ProducerCheckRowFrame.command 0 3
    frameRegs frameStacks d frameRegs_inj frameStacks_inj he,?_⟩
  apply embed_effect frameRegs frameStacks frameStacks_inj d z
  · intro i
    fin_cases i
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
    · exact z5.trans hz.symm
  · intro i h
    have h14 : i ≠ 14 := fun he => h 3 he.symm
    have h4 : i ≠ 4 := fun he => h 1 he.symm
    have h5 : i ≠ 5 := fun he => h 0 he.symm
    have h13 : i ≠ 13 := fun he => h 2 he.symm
    simp [h14,h4,h5,h13]

set_option maxHeartbeats 8000000 in
/-- Actual complete physical row: read two raw fields, build both
selector words, select both full-label coordinates, compare, then
prepend the guard record and return the reusable workspace empty. -/
theorem row_eval (axis color : Nat) : RowContract axis color := by
  intro b u rs acc d ha h
  let rest := encodeRecords (rs.flatMap fun (b,u) => fields b u)
  let labels := encodeRecords (labelRows b)
  let tail2 := true::(Encoding.frame labels++rest)
  let tail1 := true::(Encoding.frame (ProducerSelectorBlock.source b)++tail2)
  have hs : d.stacks 17 = true::(Encoding.frame u++tail1) := h.source
  obtain ⟨a,ha1,af⟩ := load_eval 8 (by decide) (by decide) d u tail1 hs
    (h.workspace 18 (by decide)) (h.workspace 8 (by decide))
  obtain ⟨b1,hb,bf⟩ := load_eval 11 (by decide) (by decide) a (ProducerSelectorBlock.source b) tail2
    (by rw [af]; rfl) (by simpa [af] using h.workspace 18 (by decide))
    (by simpa [af] using h.workspace 11 (by decide))
  obtain ⟨c,hc,cf⟩ := initWord_eval 4 b1
  obtain ⟨m,hm,mf⟩ := initWord_eval 5 c
  have mi : ProducerSelectorBlock.Invariant u axis (projectState blockRegs blockStacks m) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp [projectState,blockStacks,mf,cf,bf,af]
    · simpa [projectState,blockStacks,mf,cf,bf,af] using h.axisWord
    · intro i hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp_all
      rcases hcases with rfl|rfl|rfl|rfl <;>
        simp [projectState,blockStacks,mf,cf,bf,af,h.workspace,work]
    · simp [projectState,blockStacks,mf,cf,bf,af,h.workspace,work]
    · simp [projectState,blockStacks,mf,cf,bf,af,h.workspace,work]
    · simp [projectState,blockStacks,mf,cf,bf,af,h.workspace,work]
  have mc : ProducerSelectorBlock.Accumulators [] [] (projectState blockRegs blockStacks m) := by
    constructor <;> simp [projectState,blockStacks,mf,cf,bf,af,h.workspace,work,Encoding.encodeList]
  obtain ⟨v,n,hn,hv,nf⟩ := block_eval axis b u m ha (by simp [mf,cf,bf]) mi mc
  obtain ⟨o,ho,ofr⟩ := clear_eval 8 n
  obtain ⟨p,hp,pf⟩ := load_eval 0 (by decide) (by decide) o labels rest
    (by simp [ofr,nf,mf,cf,bf])
    (by simp [ofr,nf,mf,cf,bf,af,h.workspace,work])
    (by simp [ofr,nf,mf,cf,bf,af,h.workspace,work])
  obtain ⟨q,hq,qf⟩ := copyAxis_eval axis p
    (by simp [pf,ofr,nf,mf,cf,bf,af,h.axisWord])
    (by simp [pf,ofr,nf,mf,cf,bf,af,h.workspace,work])
    (by simp [pf,ofr,nf,mf,cf,bf,af,h.workspace,work])
  obtain ⟨r,hr,rf⟩ := initWord_eval 19 q
  have ri : ProducerCoordinateColumn.Invariant axis (projectState colRegs colStacks r) := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      simp [projectState,colStacks,rf,qf,pf,ofr,nf,mf,cf,bf,af,h.workspace,work]
  obtain ⟨w,s,hs',hw,sf⟩ := column_eval axis b u r ha
    (by simp [rf,qf,pf,labels]) (by simp [rf,qf,pf,ofr,nf,mf,cf,bf,af,h.workspace,work])
    ri (by simp [rf,qf,pf,ofr,nf,mf,cf,bf,af,h.workspace,work,Encoding.encodeList])
  obtain ⟨t,ht,tf⟩ := clear_eval 2 s
  obtain ⟨x,z,hz,hx,zf⟩ := flags_eval axis color b u t
    (by simp [tf,sf])
    (by simp [tf,sf,rf,qf,pf,ofr,nf,mf,cf,bf,af,h.workspace,work])
    (by simp [tf])
    (by simp [tf,sf,rf,qf,pf,ofr,nf,mf,cf,bf,af,h.workspace,work])
    (by simp [tf,sf,rf,qf,pf,ofr,nf,mf,cf,bf,af,h.workspace,work])
    (by simp [tf,sf,rf,qf,pf,ofr,nf,mf,cf,bf,af,h.workspace,work])
    (by simp [tf,sf,rf,qf,pf,ofr,nf,mf,cf,bf,af,h.colorWord])
  let row := ProducerLocalCheckSpec.row b u axis color
  have leftIds : row.leftIds = ProducerLocalCheckSpec.ids b u axis false := by
    cases b <;> rfl
  have rightIds : row.rightIds = ProducerLocalCheckSpec.ids b u axis true := by
    cases b <;> rfl
  obtain ⟨y,hy,yf⟩ := frame_eval row acc z
    (by simp [zf,tf,sf,rf,qf,pf,ofr,nf,rightIds])
    (by simp [zf,tf,sf,rf,qf,pf,ofr,nf,leftIds])
    (by simp [zf,row])
    (by simp [zf,tf,sf,rf,qf,pf,ofr,nf,mf,cf,bf,af,h.archive])
    (by simp [zf,tf,sf,rf,qf,pf,ofr,nf,mf,cf,bf,af,h.workspace,work])
  let e := (StructuredProgram.Atom.peek (17 : Fin 20) (18 : Fin 19) 16).eval y
  have he : Eval peek 1 y e := .base (.atom _ _)
  have ef (i : Fin 20) : e.stacks i = y.stacks i := rfl
  have y17 : y.stacks 17 = rest := by simp [yf,zf,tf,sf,rf,qf,pf]
  have n8 : n.stacks 8 = u := by simp [nf,mf,cf,bf,af]
  have s2 : s.stacks 2 = radixWord axis := by simp [sf,rf,qf]
  have htrace := ha1.seq (hb.seq (hc.seq (hm.seq (hn.seq (ho.seq (hp.seq (hq.seq (hr.seq (hs'.seq (ht.seq (hz.seq (hy.seq (he.seq (.base (.skip _)))))))))))))))
  refine ⟨_,e,?_,htrace,?_⟩
  · unfold rowCost
    have hl : (radixWord axis).length = axis+1 := by simp [radixWord]
    simp only [n8,s2,hl,labels]
    omega
  · constructor
    · exact (ef 17).trans y17
    · simp [ef,yf,zf,tf,sf,rf,qf,pf,ofr,nf,mf,cf,bf,af,h.axisWord]
    · simp [ef,yf,zf,tf,sf,rf,qf,pf,ofr,nf,mf,cf,bf,af,h.colorWord]
    · simp [ef,yf,row]
    · intro i hi
      fin_cases i <;> simp_all [work,ef,yf,zf,tf,sf,rf,qf,pf,ofr,nf,mf,cf,bf,af]
    · cases rs with
      | nil =>
        simp [e,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
          execInstr,readRegs,y17,rest,Encoding.encodeList]
      | cons bu rs =>
        obtain ⟨bb,uu⟩ := bu
        simp [e,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
          execInstr,readRegs,y17,rest,fields,Encoding.encodeList]

#print axioms row_eval

structure Input (axis color : Nat) (rs : List (List Slot × Mask)) (d : Data) : Prop where
  source : d.stacks 17 = encodeRecords (rs.flatMap fun (b,u) => fields b u)
  axisWord : d.stacks 9 = radixWord axis
  colorWord : d.stacks 12 = (binaryNat color).reverse
  archive : d.stacks 14 = []
  workspace : ∀ i ∈ work, d.stacks i = []

/-- The complete constructor includes initialization, every row, and
consumption of the terminal record marker. No row-service assumption
is left in this execution theorem. -/
theorem command_eval (axis color : Nat) (rs : List (List Slot × Mask)) (d : Data)
    (valid : ∀ bu ∈ rs, Admitted axis bu.1 bu.2) (h : Input axis color rs d) :
    ∃ t e, t ≤ scanCost axis color rs+4 ∧ Eval command t d e ∧
      e.stacks 14 = encodeRecords ((rs.map fun (b,u) =>
        ProducerLocalCheckSpec.row b u axis color).reverse.flatMap ProducerLocalCheckSpec.CheckRow.fields) ∧
      e.stacks 9 = radixWord axis ∧ e.stacks 12 = (binaryNat color).reverse ∧
      e.stacks 17 = [] ∧ (∀ i ∈ work, e.stacks i = []) := by
  obtain ⟨a,ha,af⟩ := initWord_eval 14 d
  let b := (StructuredProgram.Atom.peek (17 : Fin 20) (18 : Fin 19) 16).eval a
  have hb : Eval peek 1 a b := .base (.atom _ _)
  have bf (i : Fin 20) : b.stacks i = a.stacks i := rfl
  have a17 : a.stacks 17 = encodeRecords (rs.flatMap fun (b,u) => fields b u) := by
    rw [af]; exact h.source
  have hguard : b.regs 18 = !rs.isEmpty := by
    cases rs with
    | nil =>
      simp [b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
        execInstr,readRegs,a17,Encoding.encodeList]
    | cons bu rs =>
      obtain ⟨bb,uu⟩ := bu
      simp [b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
        execInstr,readRegs,a17,fields,Encoding.encodeList]
  have hready : Ready axis color rs [] b := by
    constructor
    · exact (bf 17).trans a17
    · rw [bf,af]; exact h.axisWord
    · rw [bf,af]; exact h.colorWord
    · rw [bf,af]; simp [h.archive,Encoding.encodeList]
    · intro i hi
      have hne : i ≠ 14 := by intro he; subst i; simp [work] at hi
      rw [bf,af,if_neg hne]
      exact h.workspace i hi
    · exact hguard
  obtain ⟨u,m,hu,hm,hr⟩ := loop_eval axis color (row_eval axis color) rs [] b valid hready
  let e := (StructuredProgram.Atom.pop (17 : Fin 20) (15 : Fin 19) 16).eval m
  have he : Eval (atom (.pop 17 15 16)) 1 m e := .base (.atom _ _)
  have hlast : m.stacks 17 = [false] := hr.source
  have ef (i : Fin 20) (hi : i ≠ 17) : e.stacks i = m.stacks i := by
    simp [e,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,hi]
  refine ⟨2+(1+(u+(1+0))),e,by omega,ha.seq (hb.seq (hm.seq (he.seq (.base (.skip _))))),?_,?_,?_,?_,?_⟩
  · simpa only [List.append_nil] using (ef 14 (by decide)).trans hr.archive
  · exact (ef 9 (by decide)).trans hr.axisWord
  · exact (ef 12 (by decide)).trans hr.colorWord
  · simp [e,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,hlast]
  · intro i hi
    have hne : i ≠ 17 := by intro he; subst i; simp [work] at hi
    exact (ef i hne).trans (hr.workspace i hi)

theorem prepared_command_eval (p : Prepared) (axis color : Nat) (d : Data)
    (valid : ∀ bu ∈ inputs p, Admitted axis bu.1 bu.2)
    (h : Input axis color (inputs p) d) :
    ∃ t e, t ≤ scanCost axis color (inputs p)+4 ∧ Eval command t d e ∧
      e.stacks 14 = ProducerLocalCheckSpec.archive p axis color ∧
      e.stacks 9 = radixWord axis ∧ e.stacks 12 = (binaryNat color).reverse ∧
      e.stacks 17 = [] ∧ (∀ i ∈ work, e.stacks i = []) := by
  obtain ⟨t,e,ht,he,ha,hax,hc,hs,hw⟩ := command_eval axis color (inputs p) d valid h
  refine ⟨t,e,ht,he,?_,hax,hc,hs,hw⟩
  unfold ProducerLocalCheckSpec.archive
  rw [← inputRows_eq p axis color]
  exact ha

#print axioms command_eval
#print axioms prepared_command_eval

end GIR.Complexity.ProducerSelectorArchive
