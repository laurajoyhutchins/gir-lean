import GIR.Complexity.Parameters.ReusedSchedulePrefix
import GIR.Complexity.Parameters.PhysicalParameterWidths
import GIR.Complexity.Parameters.ParameterSelection

/-! Reuse the actual finite parameter bank rather than compute a semantic
schedule word and preload it. A destructive comparison consumes only
a copy of the double-log word and a fixed two-bit constant. -/
namespace GIR.Complexity.PhysicalScheduleBank
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic ParametersProgram

abbrev inputWords := SparseBudgetProgram.inputWords

def replaceSmall : Cmd 8 32 := .seq (clearCmd 0) (loadCmd 0 [true,true])

def clamp : Cmd 8 32 :=
  .seq (copyCmd 0 1) (.seq (loadCmd 2 [true,true])
    (.seq (compareCmd 1 2) (.ite 0 replaceSmall (.base .skip))))

/-- The clamp runs on arbitrary binary words, including redundant high
zeroes and empty words. Its only output is the actual scale word. -/
theorem clamp_eval (r : Regs) (w : List Bool) :
    ∃ t rf s, Eval clamp t (state r (inputWords w)) (state rf (inputWords s)) ∧
      toNat s = max 3 (toNat w) ∧ s.length ≤ w.length+2 ∧
      t ≤ 20*(w.length+3) := by
  let W := inputWords w
  let W1 := Function.update W 1 w
  let W2 := Function.update W1 2 [true,true]
  obtain ⟨r1,h1⟩ := copy_eval r W 0 1 (by decide) (by simp [W,inputWords,SparseBudgetProgram.inputWords])
  have hW0 : W 0 = w := rfl
  have hW1 : W1 = Function.update W 1 (W 0) := by rw [hW0]
  rw [← hW1] at h1
  obtain ⟨r2,h2⟩ := load_eval r1 W1 2 [true,true]
    (by simp [W1,W,inputWords,SparseBudgetProgram.inputWords])
  obtain ⟨r3,h3,hcmp⟩ := compare_eval r2 W2 1 2 (by decide)
  have hframe : Function.update (Function.update W2 1 []) 2 [] = W := by
    funext i
    fin_cases i <;> simp [W2,W1,W,inputWords,SparseBudgetProgram.inputWords]
  rw [hframe] at h3
  have hL1 : W2 1 = w := by simp [W2,W1]
  have hL2 : W2 2 = [true,true] := by simp [W2]
  rw [hW0] at h1
  rw [hL1,hL2] at h3 hcmp
  have hval : r3 0 = true ↔ toNat w < 3 := by
    simpa [toNat,bitVal] using hcmp
  by_cases hsmall : toNat w < 3
  · have hflag := hval.mpr hsmall
    obtain ⟨r4,h4⟩ := clear_eval r3 W 0
    let W0 := Function.update W 0 []
    obtain ⟨rf,h5⟩ := load_eval r4 W0 0 [true,true] (by simp [W0])
    have hend : Function.update W0 0 [true,true] = inputWords [true,true] := by
      funext i
      fin_cases i <;> simp [W0,W,inputWords,SparseBudgetProgram.inputWords]
    rw [hend] at h5
    have hrep : Eval replaceSmall (2*w.length+3+4) (state r3 W)
        (state rf (inputWords [true,true])) := by
      simpa [replaceSmall,W0,hW0] using h4.seq h5
    refine ⟨7*w.length+5+(4+(10*max w.length 2+6+((2*w.length+3+4)+1))),rf,[true,true],?_,?_,by simp,?_⟩
    · have he := Eval.ite_true (no := .base .skip) hflag hrep
      exact h1.seq (h2.seq (h3.seq he))
    · rw [Nat.max_eq_left (by omega : toNat w ≤ 3)]
      decide
    · have hmax : max w.length 2 ≤ w.length+2 := max_le (by omega) (by omega)
      omega
  · have hflag : r3 0 = false := by
      cases h : r3 0
      · rfl
      · exact False.elim (hsmall (hval.mp h))
    refine ⟨7*w.length+5+(4+(10*max w.length 2+6+1)),r3,w,?_,?_,by omega,?_⟩
    · exact h1.seq (h2.seq (h3.seq (Eval.ite_false (yes := replaceSmall) hflag (Eval.base (StructuredProgram.Eval.skip _)))))
    · exact (Nat.max_eq_right (by omega : 3 ≤ toNat w)).symm
    · have hmax : max w.length 2 ≤ w.length+2 := max_le (by omega) (by omega)
      omega

/-- The actual double logarithm, using the bank's existing fixed logarithm
ports. Only the three local registers need to start at zero. -/
def prefixProgram := compiled reusedLogPrefix 0 0

def logPrefix : Cmd 8 32 :=
  .call (ProgramLinking.liftProgram prefixProgram logRegisters (logStacks 0))

theorem prefix_eval (r : Regs) (w : List Bool)
    (hr : ∀ i : Fin 3, r (logRegisters i) = false) :
    ∃ t l, Eval logPrefix t (state r (inputWords w)) (state r (inputWords l)) ∧
      toNat l = ((toNat w+2).log2).log2 ∧
      l.length ≤ w.length+2 ∧ t ≤ 32*(w.length+3)^2+1 := by
  obtain ⟨l,t,hval,hlen,ht,he⟩ := reusedLogPrefix_eval w
  let W := inputWords w
  have hproj : projectState logRegisters (logStacks 0) (state r W) =
      BinaryClogProgram.Setup.io w := by
    apply CounterForPrograms.data_ext
    · funext i
      exact hr i
    · funext i
      fin_cases i
      · exact state_port r W 0
      · change (state r W).stacks (work 2 (by decide) 0) = []
        exact state_work r W _ (work_lower_bound 2 (by decide) 0)
      · change (state r W).stacks (work 2 (by decide) 1) = []
        exact state_work r W _ (work_lower_bound 2 (by decide) 1)
  have htrace := compiled_halt_trace he 0 0
  have hc := eval_call_from_state prefixProgram logRegisters (logStacks 0)
      (state r W) logRegisters_injective (logStacks_injective 0)
      (b := BinaryClogProgram.Setup.io l) (by rw [hproj]; exact htrace)
  have hend : embedState logRegisters (logStacks 0) (state r W)
      (BinaryClogProgram.Setup.io l) =
      state r (Function.update W 0 l) := by
    rw [← state_update r r W 0 l]
    apply embedState_eq_of_ports _ _ _ _ _ logRegisters_injective (logStacks_injective 0)
    · intro i
      exact hr i
    · intro i _
      rfl
    · intro i
      fin_cases i
      · change Function.update (state r W).stacks (port 0) l (port 0) = l
        exact Function.update_self _ _ _
      · change Function.update (state r W).stacks (port 0) l (work 2 (by decide) 0) = []
        rw [Function.update_of_ne (work_ne_port 2 (by decide) 0 0)]
        exact state_work r W _ (by decide)
      · change Function.update (state r W).stacks (port 0) l (work 2 (by decide) 1) = []
        rw [Function.update_of_ne (work_ne_port 2 (by decide) 1 0)]
        exact state_work r W _ (by decide)
    · intro i hi
      have hne : i ≠ port 0 := by
        intro h
        exact hi ⟨0, h.symm⟩
      simp [hne]
  have hwords : Function.update W 0 l = inputWords l := by
    funext i
    fin_cases i <;> simp [W,inputWords,SparseBudgetProgram.inputWords]
  rw [hend,hwords] at hc
  exact ⟨t+1,l,hc,by simpa only [CounterPrograms.value_eq_toNat] using hval,hlen,by omega⟩

def command : Cmd 8 32 :=
  .seq resetLogRegisters (.seq logPrefix (.seq clamp (SparseBudgetProgram.command 3)))

/-- One fixed bank command from the binary ambient dimension to the actual
threshold and dimension words. A uniform cubic allowance includes the
double logarithm, measured comparison/clamp and actual threshold search. -/
theorem execution :
    ∃ K : Nat, ∀ n (w : List Bool) (r : Regs), toNat w = n → w.length ≤ n →
      ∃ t rf s M B, Eval command t (state r (inputWords w))
          (state rf (SparseBudgetProgram.outputWords s M B)) ∧
        t ≤ K*(n+5)^3 ∧ toNat s = scheduleScale n ∧
        toNat M = scheduleThreshold n ∧ toNat B = 4*toNat M^2 := by
  obtain ⟨K,hK⟩ := SparseBudgetProgram.commandCost_polynomial 3
  refine ⟨K+100,?_⟩
  intro n w r hn hw
  have hreset := resetLogRegisters_eval r (inputWords w)
  obtain ⟨tp,l,hp,hl,hll,htp⟩ := prefix_eval (zeroLogRegs r) w (zeroLogRegs_logRegisters r)
  obtain ⟨tc,r1,s,hc,hs,hsl,htc⟩ := clamp_eval (zeroLogRegs r) l
  have hscale : toNat s = scheduleScale n := by rw [hs,hl,hn,scheduleScale]
  have hpos : 0 < toNat s := by rw [hscale]; have := scheduleScale_ge n; omega
  obtain ⟨tb,rf,M,B,hb,hm,hB,htb⟩ := SparseBudgetProgram.command_eval 3 (by decide) r1 s
  have hbudget := htb.trans (hK s hpos)
  have hsl' : s.length+1 ≤ n+5 := by omega
  have hbudget' := hbudget.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hsl' 3))
  have hpre : tp ≤ 32*(n+5)^2+1 :=
    htp.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 32
      (Nat.pow_le_pow_left (show w.length+3 ≤ n+5 by omega) 2)) 1)
  have hcl : tc ≤ 20*(n+5) := htc.trans (Nat.mul_le_mul_left 20 (by omega))
  have htime : 3+(tp+(tc+tb)) ≤ (K+100)*(n+5)^3 := by
    have h2 : (n+5)^2 ≤ (n+5)^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have h1 : n+5 ≤ (n+5)^3 := Nat.le_self_pow (by decide) _
    have h0 : 1 ≤ (n+5)^3 := Nat.one_le_pow' 3 (n+4)
    have h2' := Nat.mul_le_mul_left 32 h2
    have h1' := Nat.mul_le_mul_left 20 h1
    rw [Nat.add_mul]
    omega
  refine ⟨_,rf,s,M,B,hreset.seq (hp.seq (hc.seq hb)),htime,hscale,?_,?_⟩
  · simpa [scheduleThreshold,hscale] using hm
  · simpa using hB

/-- Physical returned widths, obtained from the very same execution and
the source trace-growth theorem, not the value of either parameter. -/
theorem execution_widths :
    ∃ K : Nat, ∀ n (w : List Bool) (r : Regs), toNat w = n → w.length ≤ n →
      ∃ t rf s M B, Eval command t (state r (inputWords w))
          (state rf (SparseBudgetProgram.outputWords s M B)) ∧
        t ≤ K*(n+5)^3 ∧ toNat s = scheduleScale n ∧
        toNat M = scheduleThreshold n ∧ toNat B = 4*toNat M^2 ∧
        s.length ≤ K*(n+5)^3 ∧ M.length ≤ K*(n+5)^3 ∧ B.length ≤ K*(n+5)^3 := by
  obtain ⟨K,hK⟩ := execution
  refine ⟨K+1,?_⟩
  intro n w r hn hw
  obtain ⟨t,rf,s,M,B,he,ht,hs,hm,hB⟩ := hK n w r hn hw
  have hinit : stackBits (state r (inputWords w)).stacks = w.length := by
    classical
    unfold stackBits
    have h (i : Fin 32) : ((state r (inputWords w)).stacks i).length =
        if i = 0 then w.length else 0 := by
      fin_cases i <;> simp [state,inputWords,SparseBudgetProgram.inputWords]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hg := trace_dataBits (compiled command 0 1) (compiled_trace he 0 1)
  change stackBits (state rf (SparseBudgetProgram.outputWords s M B)).stacks ≤
    stackBits (state r (inputWords w)).stacks + t at hg
  rw [hinit] at hg
  have hn' : n ≤ (n+5)^3 :=
    (show n ≤ n+5 by omega).trans (Nat.le_self_pow (by decide) _)
  have hbound (i : Fin 32) :
      ((state rf (SparseBudgetProgram.outputWords s M B)).stacks i).length ≤ (K+1)*(n+5)^3 := by
    have hi : ((state rf (SparseBudgetProgram.outputWords s M B)).stacks i).length ≤
        stackBits (state rf (SparseBudgetProgram.outputWords s M B)).stacks :=
      Finset.single_le_sum (fun j _ => Nat.zero_le
        (((state rf (SparseBudgetProgram.outputWords s M B)).stacks j).length))
        (Finset.mem_univ i)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨t,rf,s,M,B,he,ht.trans (Nat.mul_le_mul_right _ (Nat.le_succ K)),hs,hm,hB,?_,?_,?_⟩
  · simpa [SparseBudgetProgram.outputWords] using hbound (port 0)
  · simpa [SparseBudgetProgram.outputWords] using hbound (port 1)
  · simpa [SparseBudgetProgram.outputWords] using hbound (port 2)

#print axioms execution_widths
#print axioms prefix_eval
#print axioms clamp_eval
#print axioms execution
end GIR.Complexity.PhysicalScheduleBank
