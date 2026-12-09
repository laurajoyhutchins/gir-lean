import GIR.Complexity.Machine.ProducerLocalCheckLoad

/-! Measured row execution and finite-domain closure. The checker starts
with no old tally words, consumes precisely two live advice digits,
and clears both digit words at exit. The per-row cost depends only on
the current selector records and digit values. -/
namespace GIR.Complexity.ProducerLocalCheckLoop
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open ProducerControl ProducerLocalCheckSpec

def leftArchive (r : CheckRow) : List Bool := encodeRecords (r.leftIds.map radixWord)
def rightArchive (r : CheckRow) : List Bool := encodeRecords (r.rightIds.map radixWord)

def rowCost (xs : List Bool) (r : CheckRow) (eta gamma : Nat) : Nat :=
  19+(9*(leftArchive r).length+8)+(9*(rightArchive r).length+8)+
    (3*eta+5)+(3*gamma+5)+
    ProducerLocalCheckPair.allowance xs r.leftIds r.rightIds eta gamma+1+
    (2*gamma+3)+(2*eta+3)+1

private theorem archive_cons (r : CheckRow) (rs : List CheckRow) :
    archive (r::rs) = true::(Encoding.frame [r.left,r.right]++
      (true::(Encoding.frame (leftArchive r)++
        (true::(Encoding.frame (rightArchive r)++archive rs))))) := by
  rfl

private theorem clear_eval (i : Fin 15) (d : Data) :
    Eval (.call (StackRoutines.clearProgram i 13 14)) (2*(d.stacks i).length+3) d
      ⟨readRegs d.regs 13 14 none,StackRoutines.clearStacks i d.stacks⟩ :=
  .call _ (ListRegisterProgram.clear_run i 13 14 d.regs d.stacks)

set_option maxHeartbeats 4000000 in
theorem rowCommand_eval (xs : List Bool) (r : CheckRow) (rs : List CheckRow)
    (eta gamma : Nat) (es gs : List Nat) (accepted : Bool) (d : Data)
    (hl : ∀ j ∈ r.leftIds, j < xs.length) (hr : ∀ j ∈ r.rightIds, j < xs.length)
    (h : LoopReady xs (r::rs) (eta::es) (gamma::gs) accepted d) :
    ∃ t e, t ≤ rowCost xs r eta gamma ∧ Eval rowCommand t d e ∧
      LoopReady xs rs es gs (accepted && rowPass xs r eta gamma) e := by
  let L := leftArchive r
  let R := rightArchive r
  let rest := archive rs
  let tailR := true::(Encoding.frame R++rest)
  let tailL := true::(Encoding.frame L++tailR)
  have hrow : d.stacks 11 = true::(Encoding.frame [r.left,r.right]++tailL) :=
    h.rows.trans (archive_cons r rs)
  obtain ⟨a,ha,a11,a12,a9,a10,af,ar⟩ := loadFlags_eval r.left r.right tailL d hrow h.payload
  obtain ⟨b,hb,b11,b12,b0,bf,br⟩ := loadArchive_eval 0 (by decide) (by decide)
    L tailR a a11 a12 ((af 0 (by decide) (by decide)).trans (h.workspace 0 (by decide) (by decide)))
  obtain ⟨c,hc,c11,c12,c1,cf,cr⟩ := loadArchive_eval 1 (by decide) (by decide)
    R rest b b11 b12 ((bf 1 (by decide) (by decide) (by decide)).trans
      ((af 1 (by decide) (by decide)).trans (h.workspace 1 (by decide) (by decide))))
  have cframe (i : Fin 15) (h11 : i ≠ 11) (h12 : i ≠ 12)
      (h0 : i ≠ 0) (h1 : i ≠ 1) : c.stacks i = d.stacks i :=
    (cf i h11 h12 h1).trans ((bf i h11 h12 h0).trans (af i h11 h12))
  have c13 : c.stacks 13 = radixWord eta++radixWords es :=
    (cframe 13 (by decide) (by decide) (by decide) (by decide)).trans h.eta
  have c14 : c.stacks 14 = radixWord gamma++radixWords gs :=
    (cframe 14 (by decide) (by decide) (by decide) (by decide)).trans h.gamma
  have c10 : c.stacks 10 = [] :=
    (cframe 10 (by decide) (by decide) (by decide) (by decide)).trans (h.workspace 10 (by decide) (by decide))
  obtain ⟨m,hm,m13,m10,mf,mr⟩ := loadDigit_eval 13 10 (by decide) eta (radixWords es) c c13
  have m14 : m.stacks 14 = radixWord gamma++radixWords gs :=
    (mf 14 (by decide) (by decide)).trans c14
  have m9 : m.stacks 9 = [] := (mf 9 (by decide) (by decide)).trans
    ((cframe 9 (by decide) (by decide) (by decide) (by decide)).trans (h.workspace 9 (by decide) (by decide)))
  obtain ⟨n,hn,n14,n9,nf,nr⟩ := loadDigit_eval 14 9 (by decide) gamma (radixWords gs) m m14
  have nframe (i : Fin 15) (h14 : i ≠ 14) (h9 : i ≠ 9) (h13 : i ≠ 13) (h10 : i ≠ 10) :
      n.stacks i = c.stacks i := (nf i h14 h9).trans (mf i h13 h10)
  have nR (i : Fin 16) (h13 : i ≠ 13) (h14 : i ≠ 14) :
      n.regs i = a.regs i := (nr i h13 h14).trans
        ((mr i h13 h14).trans ((cr i h13 h14).trans (br i h13 h14)))
  have n0 : n.stacks 0 = L :=
    (nframe 0 (by decide) (by decide) (by decide) (by decide)).trans
      ((cf 0 (by decide) (by decide) (by decide)).trans b0)
  have n1 : n.stacks 1 = R :=
    (nframe 1 (by decide) (by decide) (by decide) (by decide)).trans c1
  have n10 : n.stacks 10 = List.replicate eta true := (nf 10 (by decide) (by decide)).trans m10
  have nz (i : Fin 15) (hi : i.val < 9) (h0 : i ≠ 0) (h1 : i ≠ 1) (h3 : i ≠ 3) :
      n.stacks i = [] := by
    have h9 : i ≠ 9 := by intro he; subst i; omega
    have h10 : i ≠ 10 := by intro he; subst i; omega
    have h11 : i ≠ 11 := by intro he; subst i; omega
    have h12 : i ≠ 12 := by intro he; subst i; omega
    have h13 : i ≠ 13 := by intro he; subst i; omega
    have h14 : i ≠ 14 := by intro he; subst i; omega
    exact (nframe i h14 h9 h13 h10).trans ((cframe i h11 h12 h0 h1).trans
      (h.workspace i (by omega) h3))
  have nx : n.stacks 3 = xs :=
    (nframe 3 (by decide) (by decide) (by decide) (by decide)).trans
      ((cframe 3 (by decide) (by decide) (by decide) (by decide)).trans h.assignment)
  have np : ProducerLocalCheckPair.Ready xs r.leftIds r.rightIds eta gamma
      (projectState pairRegs pairStacks n) :=
    ⟨n0,n1,nz 2 (by decide) (by decide) (by decide) (by decide),nx,
      nz 4 (by decide) (by decide) (by decide) (by decide),
      nz 5 (by decide) (by decide) (by decide) (by decide),
      nz 6 (by decide) (by decide) (by decide) (by decide),
      nz 7 (by decide) (by decide) (by decide) (by decide),
      nz 8 (by decide) (by decide) (by decide) (by decide),n9,n10⟩
  obtain ⟨u,q,hq,hu,qFlag,_,_,qx,q9,q10,qz⟩ :=
    ProducerLocalCheckPair.command_eval xs r.leftIds r.rightIds eta gamma
      (projectState pairRegs pairStacks n) hl hr np
  let z := embedState pairRegs pairStacks n q
  have hz : Eval pair (u+1) n z :=
    eval_liftCommand_from_state ProducerLocalCheckPair.command 0 3 pairRegs pairStacks n
      pairRegs_inj pairStacks_inj hq
  have zs (i : Fin 11) : z.stacks (pairStacks i) = q.stacks i :=
    embedState_stack pairRegs pairStacks n q pairStacks_inj i
  have zf (i : Fin 15) (hi : 11 ≤ i.val) : z.stacks i = n.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    have hh : (pairStacks j).val < 11 := j.isLt
    rw [hj] at hh
    omega
  have zFlag : z.regs 11 = (accepted && rowPass xs r eta gamma) := by
    have hreg := embedState_register pairRegs pairStacks n q pairRegs_inj 11
    change z.regs 11 = q.regs 11 at hreg
    rw [hreg,qFlag]
    change (n.regs 11 && ProducerLocalCheckPair.passed xs r.leftIds r.rightIds eta gamma
      (n.regs 9) (n.regs 10)) = _
    rw [nR 9 (by decide) (by decide),nR 10 (by decide) (by decide),a9,a10,
      nR 11 (by decide) (by decide),ar 11 (by decide) (by decide) (by decide) (by decide),
      h.accepted_eq]
    rfl
  let y : Data := ⟨readRegs z.regs 13 14 none,StackRoutines.clearStacks 9 z.stacks⟩
  let k : Data := ⟨readRegs y.regs 13 14 none,StackRoutines.clearStacks 10 y.stacks⟩
  have hy := clear_eval 9 z
  have hk := clear_eval 10 y
  have yf (i : Fin 15) (hi : i ≠ 9) : y.stacks i = z.stacks i :=
    StackRoutines.clearStacks_frame 9 i z.stacks hi
  have kf (i : Fin 15) (h9 : i ≠ 9) (h10 : i ≠ 10) : k.stacks i = z.stacks i :=
    (StackRoutines.clearStacks_frame 10 i y.stacks h10).trans (yf i h9)
  have k11 : k.stacks 11 = rest :=
    (kf 11 (by decide) (by decide)).trans ((zf 11 (by decide)).trans
      ((nframe 11 (by decide) (by decide) (by decide) (by decide)).trans c11))
  let e := (StructuredProgram.Atom.peek (11 : Fin 15) (15 : Fin 16) 14).eval k
  have he : Eval peek 1 k e := .base (.atom _ _)
  have esk (i : Fin 15) : e.stacks i = k.stacks i := rfl
  have kreg : k.regs 11 = z.regs 11 :=
    (StackRoutines.readRegs_frame y.regs 13 14 11 none (by decide) (by decide)).trans
      (StackRoutines.readRegs_frame z.regs 13 14 11 none (by decide) (by decide))
  have ef : e.regs 11 = k.regs 11 := by
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs]
  have htrace := ha.seq (hb.seq (hc.seq (hm.seq (hn.seq (hz.seq (hy.seq (hk.seq
    (he.seq (.base (.skip _))))))))))
  refine ⟨_,e,?_,htrace,?_⟩
  · unfold rowCost
    have hz9 : z.stacks 9 = List.replicate gamma true := (zs 9).trans q9
    have hy10 : y.stacks 10 = List.replicate eta true := (yf 10 (by decide)).trans ((zs 10).trans q10)
    simp only [c10,m9,hz9,hy10,List.length_nil,List.length_replicate]
    omega
  · constructor
    · exact (esk 11).trans k11
    · exact (esk 13).trans ((kf 13 (by decide) (by decide)).trans
        ((zf 13 (by decide)).trans ((nf 13 (by decide) (by decide)).trans m13)))
    · exact (esk 14).trans ((kf 14 (by decide) (by decide)).trans ((zf 14 (by decide)).trans n14))
    · exact (esk 3).trans ((kf 3 (by decide) (by decide)).trans ((zs 3).trans qx))
    · exact (esk 12).trans ((kf 12 (by decide) (by decide)).trans ((zf 12 (by decide)).trans
        ((nframe 12 (by decide) (by decide) (by decide) (by decide)).trans c12)))
    · intro i hi h3
      rw [esk]
      by_cases h9 : i = 9
      · subst i
        exact (StackRoutines.clearStacks_frame 10 9 y.stacks (by decide)).trans
          (StackRoutines.clearStacks_src 9 z.stacks)
      by_cases h10 : i = 10
      · subst i
        exact StackRoutines.clearStacks_src 10 y.stacks
      have hi' : i.val < 9 := by
        fin_cases i <;> simp_all
      let j : Fin 11 := ⟨i.val,by omega⟩
      have hj : pairStacks j = i := Fin.ext rfl
      rw [kf i h9 h10,← hj,zs]
      exact qz j hi' (fun hh => h3 (by simpa [j] using congrArg pairStacks hh))
    · exact ef.trans (kreg.trans zFlag)
    · cases rs with
      | nil =>
        simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg,execInstr,readRegs,k11,rest,archive,Encoding.encodeList]
      | cons r rs =>
        simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg,execInstr,readRegs,k11,rest,archive_cons]

/-- A common allowance for the finite actual domains, not for all lists
or all natural numbers. -/
theorem rowContract_of_bound (xs : List Bool) (B : Nat)
    (rs : List CheckRow) (es gs : List Nat)
    (h : ∀ r ∈ rs, ∀ e ∈ es, ∀ g ∈ gs, rowCost xs r e g ≤ B) :
    RowContract xs B rs es gs := by
  intro r rest e g et gt accepted d hr he hg hl hv hd
  obtain ⟨t,next,ht,hEval,hReady⟩ := rowCommand_eval xs r rest e g et gt accepted d hl hv hd
  exact ⟨t,next,ht.trans (h r hr e he g hg),hEval,hReady⟩

#print axioms rowCommand_eval
#print axioms rowContract_of_bound
end GIR.Complexity.ProducerLocalCheckLoop
