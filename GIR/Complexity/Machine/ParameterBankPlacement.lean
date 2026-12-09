import GIR.Complexity.Machine.RawInputDFS
import GIR.Complexity.Parameters.PhysicalScheduleBank

/-! Load the measured schedule bank from the preserved binary ambient
word. The threshold and dimension are written directly to the native
DFS ports. The schedule scratch is physically cleared after the call. -/
namespace GIR.Complexity.ParameterBankPlacement
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSProgram SparseDFSRefinement DFSVisit
open GIR.Complexity.ScheduledDFS

def bankPorts : Fin 32 ↪ Fin 1220 where
  toFun i := if i = 1 then 259 else if i = 2 then 264 else ⟨i.val+32,by omega⟩
  inj' := by decide

private theorem bankRange (j : Fin 32) :
    (bankPorts j).val < 256 ∨ bankPorts j = 259 ∨ bankPorts j = 264 := by
  fin_cases j <;> decide

def copyAmbient : Code := .call (StackRoutines.copyProgram 267 32 0 0 1)

def runBank : Code :=
  .call (ProgramLinking.liftProgram
    (compiled PhysicalScheduleBank.command 0 1) (registers 8 (by decide)) bankPorts)

def clearScale : Code := .call (StackRoutines.clearProgram 32 0 1)

def command : Code := .seq copyAmbient (.seq runBank clearScale)

/-- Copy the real binary input, invoke the bank, and clean the scratch.
No host-generated parameter word enters this command. The same witness
supplies both physical output widths. -/
theorem execution :
    ∃ K : Nat, ∀ n (d : Data),
      BinaryArithmetic.toNat (d.stacks 267) = n →
      (d.stacks 267).length ≤ n →
      d.stacks 259 = [] → d.stacks 264 = [] →
      (∀ i, i.val < 256 → d.stacks i = []) →
      ∃ t e M B, Eval command t d e ∧ t ≤ K*(n+5)^3 ∧
        e.stacks 259 = M ∧ e.stacks 264 = B ∧
        BinaryArithmetic.toNat M = scheduleThreshold n ∧
        BinaryArithmetic.toNat B = 4*BinaryArithmetic.toNat M^2 ∧
        M.length ≤ K*(n+5)^3 ∧ B.length ≤ K*(n+5)^3 ∧
        (∀ i, i.val < 256 → e.stacks i = []) ∧
        (∀ i, 256 ≤ i.val → i ≠ 259 → i ≠ 264 → e.stacks i = d.stacks i) := by
  obtain ⟨K,hK⟩ := PhysicalScheduleBank.execution_widths
  refine ⟨3*K+20,?_⟩
  intro n d hn hw h259 h264 hlow
  let w := d.stacks 267
  let a : Data := ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 267 32 d.stacks⟩
  have hcopy : Eval copyAmbient (7*w.length+5) d a :=
    Eval.call _ (ListRegisterProgram.copy_run 267 32 0 0 1
      (by decide) (by decide) (by decide) (by decide) d.regs d.stacks (hlow 0 (by decide)))
  have ha32 : a.stacks 32 = w := by
    change StackRoutines.copyStacks 267 32 d.stacks 32 = w
    rw [StackRoutines.copyStacks_dst, hlow 32 (by decide), List.append_nil]
  have haframe (i : Fin 1220) (hi : i ≠ 32) : a.stacks i = d.stacks i :=
    StackRoutines.copyStacks_frame 267 32 i d.stacks hi
  let regs := registers 8 (by decide)
  let r := fun i => a.regs (regs i)
  have hproject : projectState regs bankPorts a =
      ParametersProgram.state r (PhysicalScheduleBank.inputWords w) := by
    apply CounterForPrograms.data_ext
    · rfl
    · funext j
      fin_cases j
      · exact ha32
      · exact (haframe 259 (by decide)).trans h259
      · exact (haframe 264 (by decide)).trans h264
      · exact (haframe 35 (by decide)).trans (hlow 35 (by decide))
      · exact (haframe 36 (by decide)).trans (hlow 36 (by decide))
      · exact (haframe 37 (by decide)).trans (hlow 37 (by decide))
      · exact (haframe 38 (by decide)).trans (hlow 38 (by decide))
      · exact (haframe 39 (by decide)).trans (hlow 39 (by decide))
      · exact (haframe 40 (by decide)).trans (hlow 40 (by decide))
      · exact (haframe 41 (by decide)).trans (hlow 41 (by decide))
      · exact (haframe 42 (by decide)).trans (hlow 42 (by decide))
      · exact (haframe 43 (by decide)).trans (hlow 43 (by decide))
      · exact (haframe 44 (by decide)).trans (hlow 44 (by decide))
      · exact (haframe 45 (by decide)).trans (hlow 45 (by decide))
      · exact (haframe 46 (by decide)).trans (hlow 46 (by decide))
      · exact (haframe 47 (by decide)).trans (hlow 47 (by decide))
      · exact (haframe 48 (by decide)).trans (hlow 48 (by decide))
      · exact (haframe 49 (by decide)).trans (hlow 49 (by decide))
      · exact (haframe 50 (by decide)).trans (hlow 50 (by decide))
      · exact (haframe 51 (by decide)).trans (hlow 51 (by decide))
      · exact (haframe 52 (by decide)).trans (hlow 52 (by decide))
      · exact (haframe 53 (by decide)).trans (hlow 53 (by decide))
      · exact (haframe 54 (by decide)).trans (hlow 54 (by decide))
      · exact (haframe 55 (by decide)).trans (hlow 55 (by decide))
      · exact (haframe 56 (by decide)).trans (hlow 56 (by decide))
      · exact (haframe 57 (by decide)).trans (hlow 57 (by decide))
      · exact (haframe 58 (by decide)).trans (hlow 58 (by decide))
      · exact (haframe 59 (by decide)).trans (hlow 59 (by decide))
      · exact (haframe 60 (by decide)).trans (hlow 60 (by decide))
      · exact (haframe 61 (by decide)).trans (hlow 61 (by decide))
      · exact (haframe 62 (by decide)).trans (hlow 62 (by decide))
      · exact (haframe 63 (by decide)).trans (hlow 63 (by decide))
  obtain ⟨t,rf,s,M,B,hb,ht,hs,hm,hB,hsl,hml,hbl⟩ := hK n w r hn hw
  let out := ParametersProgram.state rf (SparseBudgetProgram.outputWords s M B)
  let b := embedState regs bankPorts a out
  have hrun : Eval runBank (t+1) a b :=
    eval_call_from_state (compiled PhysicalScheduleBank.command 0 1) regs bankPorts a
      regs.injective bankPorts.injective (by rw [hproject]; exact compiled_halt_trace hb 0 1)
  have hb32 : b.stacks 32 = s :=
    embedState_stack regs bankPorts a out bankPorts.injective 0
  have hb259 : b.stacks 259 = M :=
    embedState_stack regs bankPorts a out bankPorts.injective 1
  have hb264 : b.stacks 264 = B :=
    embedState_stack regs bankPorts a out bankPorts.injective 2
  have hbframe (i : Fin 1220) (hi : 256 ≤ i.val) (h1 : i ≠ 259) (h2 : i ≠ 264) :
      b.stacks i = d.stacks i := by
    have hnot : ¬ ∃ j, bankPorts j = i := by
      rintro ⟨j,rfl⟩
      rcases bankRange j with h | h | h
      · omega
      · exact h1 h
      · exact h2 h
    exact (embedState_stack_frame regs bankPorts a out i hnot).trans
      (haframe i (by intro h; subst i; omega))
  have hblow (i : Fin 1220) (hi : i.val < 256) (h32 : i ≠ 32) : b.stacks i = [] := by
    by_cases h : ∃ j, bankPorts j = i
    · obtain ⟨j,rfl⟩ := h
      rw [show b.stacks (bankPorts j) = out.stacks j from
        embedState_stack regs bankPorts a out bankPorts.injective j]
      fin_cases j <;> first
        | exact False.elim (h32 rfl)
        | exact False.elim ((by decide : ¬ (259 : Fin 1220).val < 256) hi)
        | exact False.elim ((by decide : ¬ (264 : Fin 1220).val < 256) hi)
        | rfl
    · exact (embedState_stack_frame regs bankPorts a out i h).trans
        ((haframe i h32).trans (hlow i hi))
  let e : Data := ⟨readRegs b.regs 0 1 none, Function.update b.stacks 32 []⟩
  have hclear : Eval clearScale (2*s.length+3) b e := by
    have h := ListRegisterProgram.clear_run 32 0 1 b.regs b.stacks
    rw [hb32] at h
    exact Eval.call _ h
  have htime : 7*w.length+5+(t+1+(2*s.length+3)) ≤ (3*K+20)*(n+5)^3 := by
    have hw' : w.length ≤ n := hw
    have hpow : n+5 ≤ (n+5)^3 := Nat.le_self_pow (by decide) _
    rw [Nat.add_mul, show 3*K*(n+5)^3 = 3*(K*(n+5)^3) by ac_rfl]
    omega
  refine ⟨_,e,M,B,hcopy.seq (hrun.seq hclear),htime,?_,?_,hm,hB,?_,?_,?_,?_⟩
  · exact (Function.update_of_ne (by decide : (259 : Fin 1220) ≠ 32) [] b.stacks).trans hb259
  · exact (Function.update_of_ne (by decide : (264 : Fin 1220) ≠ 32) [] b.stacks).trans hb264
  · exact hml.trans (Nat.mul_le_mul_right _ (by omega))
  · exact hbl.trans (Nat.mul_le_mul_right _ (by omega))
  · intro i hi
    by_cases h : i = 32
    · subst i
      change Function.update b.stacks (32 : Fin 1220) [] 32 = []
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne h [] b.stacks).trans (hblow i hi h)
  · intro i hi h1 h2
    have h32 : i ≠ 32 := by intro h; subst i; omega
    exact (Function.update_of_ne h32 [] b.stacks).trans (hbframe i hi h1 h2)

def preparation : Code := .seq RawInputDFS.preparation command

def rawCommand (leaf : Code) : Code := .seq preparation (rawBodyCommand leaf)

/-- External raw input supplies the schedule and both DFS parameter
ports. Only the actual finite leaf contract remains to instantiate.
The output is the same canonical count and sharp DFS visit history. -/
theorem raw_execution :
    ∃ K : Nat, ∀ n (F : RawCNF n) (leaf : Code) (d : Data)
      (leafTime bound : Nat),
      (∀ C ∈ F, C.length ≤ 3) →
      d.stacks 256 = rawInputWord F →
      d.stacks 265 = [] → d.stacks 258 = [] → d.stacks 267 = [] →
      d.stacks 259 = [] → d.stacks 264 = [] →
      d.stacks 257 = [] → d.stacks 260 = [] →
      d.stacks 261 = [] → d.stacks 262 = [] → d.stacks 263 = [] →
      (∀ i, i.val < 256 → d.stacks i = []) →
      stackBits d.stacks + RawInputDFS.preparationTime F + K*(n+5)^3 +
        3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
        8 * SparseCountProgram.formulaBound n 3 + 16 ≤ bound →
      (∀ M : List Bool, M.length ≤ K*(n+5)^3 →
        outerSpace n F.length M.length ≤ bound) →
      (∀ M : List Bool, BinaryArithmetic.toNat M = scheduleThreshold n →
        M.length ≤ K*(n+5)^3 →
        LeafContract (n := n) 3 M (K*(n+5)^3) leaf leafTime bound) →
      ∃ (M : List Bool) (visits t : Nat) (e : Data), M.length ≤ K*(n+5)^3 ∧
        t ≤ RawInputDFS.preparationTime F + K*(n+5)^3 +
          (3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
            (8 * SparseCountProgram.formulaBound n 3 + 16 +
              (visits * (visitTime 3 n (SparseCountProgram.formulaBound n 3)
                M.length leafTime bound + 1) + 1) +
              (2 * bound + 7 * (n + 1) + 11))) ∧
        BoundedEval (rawCommand leaf) t d e (1224*bound+7*n+19) ∧
        e.stacks 256 = binaryNat (rawCount F) ∧
        Transitions 3 (scheduleThreshold n) visits
          ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩
          ⟨[], rawCount F⟩ ∧
        (visits : ℝ) ≤
          ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
          (2 : ℝ)^((n : ℝ) / scheduleScale n) := by
  obtain ⟨K,hK⟩ := execution
  refine ⟨K,?_⟩
  intro n F leaf d leafTime bound hwidth hsource hbody hheader hambient
    h259 h264 hpending htotal hleft hright hleafEmpty hlow hsetup houter hleaf
  obtain ⟨tp,a,htp,hp,habody,haheader,haambient,halen,halow,haframe⟩ :=
    RawInputDFS.preparation_execution F d hsource hbody hheader hambient hlow
  obtain ⟨tb,b,M,B,hb,htb,hbM,hbB,hm,hB,hml,hbl,hblow,hbframe⟩ :=
    hK n a haambient halen
      ((haframe 259 (by decide) (by decide) (by decide) (by decide)).trans h259)
      ((haframe 264 (by decide) (by decide) (by decide) (by decide)).trans h264)
      halow
  have hprep : Eval preparation (tp+tb) d b := hp.seq hb
  have hbits := trace_dataBits (compiled preparation 256 256)
    (compiled_trace hprep 256 256)
  change stackBits b.stacks ≤ stackBits d.stacks + (tp+tb) at hbits
  have hstart : stackBits b.stacks +
      3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
      8 * SparseCountProgram.formulaBound n 3 + 16 ≤ bound := by omega
  have hframe (i : Fin 1220) (hi : 256 ≤ i.val) (h1 : i ≠ 259) (h2 : i ≠ 264)
      (h3 : i ≠ 265) (h4 : i ≠ 258) (h5 : i ≠ 267) :
      b.stacks i = d.stacks i :=
    (hbframe i hi h1 h2).trans (haframe i hi h3 h4 h5)
  have hba := hbframe 267 (by decide) (by decide) (by decide)
  obtain ⟨visits,t,e,ht,he,hout,htrace,hsharp⟩ :=
    rawBody_execution F M leaf b leafTime (K*(n+5)^3) bound hwidth hm
      ((hbframe 265 (by decide) (by decide) (by decide)).trans habody)
      ((hbframe 258 (by decide) (by decide) (by decide)).trans haheader)
      hbM
      ((hframe 257 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpending)
      ((hframe 260 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans htotal)
      ((hframe 261 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hleft)
      ((hframe 262 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hright)
      ((hframe 263 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hleafEmpty)
      hblow (by rw [hbB]; simpa using hB) (by rw [hba]; exact haambient)
      (by rw [hbB]; exact hbl) (by rw [hba]; omega)
      hstart (houter M hml) (hleaf M hm hml)
  have hpreBound : BoundedEval preparation (tp+tb) d b (1224*bound+7*n+19) := by
    refine ⟨hprep,?_⟩
    intro p q hpq hq i
    have hg := trace_dataBits (compiled preparation 256 256) hq
    change stackBits q.stacks ≤ stackBits d.stacks + p at hg
    have hi : (q.stacks i).length ≤ stackBits q.stacks :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((q.stacks j).length))
        (Finset.mem_univ i)
    omega
  exact ⟨M,visits,tp+tb+t,e,hml,by omega,hpreBound.seq he,hout,htrace,hsharp⟩

#print axioms raw_execution
#print axioms execution
end GIR.Complexity.ParameterBankPlacement
