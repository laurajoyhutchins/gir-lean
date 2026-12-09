import GIR.Complexity.Machine.RegisterDFSCore

/-! A finite, compiled probe of the widened calling convention. It uses
local register 144, relocated to global 224, and leaves the marker and
pending frontier outside the callee's addressable stacks. -/
namespace GIRTests.RegisterDFSCore
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls GIR.Complexity.RegisterDFS

def reg : Fin 145 ↪ Fin 256 where
  toFun i := ⟨80+i.val,by have := i.isLt; omega⟩
  inj' := by intro i j h; apply Fin.ext; have hv := congrArg Fin.val h; change 80+i.val = 80+j.val at hv; omega

def ports : Fin 2 ↪ Fin 1220 where
  toFun := ![106,263]
  inj' := by decide

def caller : Data 256 :=
  ⟨fun _ => false, fun i => if i = 86 then [false,true] else if i = 257 then [true,false,true] else []⟩

def probe : Cmd 145 2 :=
  .base (.seq (.atom (.set 144 true)) (.atom (.push 1 144)))

def a : State 145 2 := projectState reg ports caller

def b : State 145 2 := (.push 1 144 : StructuredProgram.Atom 145 2).eval
  ((.set 144 true : StructuredProgram.Atom 145 2).eval a)

theorem probe_eval : Eval probe 2 a b :=
  .base ((StructuredProgram.Eval.atom (.set 144 true) a).seq
    (StructuredProgram.Eval.atom (.push 1 144) _))

theorem physical_probe : ∃ e,
    BoundedEval (.call (ProgramLinking.liftProgram (compiled probe 0 1) reg ports)) 3 caller e 3 ∧
    e.regs 224 = true ∧ e.stacks 263 = [true] ∧
    e.stacks 86 = [false,true] ∧ e.stacks 257 = [true,false,true] ∧
    (∀ i : Fin 256, i.val < 80 → e.regs i = caller.regs i) := by
  let p := compiled probe 0 1
  have ht := compiled_halt_trace probe_eval 0 1
  have hbits : dataBits (a.withPC (some p.entry)) = 0 := by
    simp [dataBits,stackBits,a,projectState,caller,ports,Fin.sum_univ_succ]
  have hlocal : ∀ j q, j ≤ 3 → Trace p j (a.withPC (some p.entry)) q →
      ∀ i, (q.stacks i).length ≤ 3 := by
    intro j q hj hq i
    have h := trace_dataBits p hq
    rw [hbits] at h
    have hs : (q.stacks i).length ≤ dataBits q :=
      Finset.single_le_sum (fun k _ => Nat.zero_le ((q.stacks k).length)) (Finset.mem_univ i)
    omega
  have hframe : ∀ i, (caller.stacks i).length ≤ 3 := by
    intro i
    by_cases h86 : i = 86 <;> by_cases h257 : i = 257 <;> simp [caller,h86,h257]
  let e := embedState reg ports caller b
  refine ⟨e,bounded_call p reg ports caller b ht hlocal hframe,?_,?_,?_,?_,?_⟩
  · rw [show (224 : Fin 256) = reg 144 from rfl,embedState_register reg ports caller b reg.injective 144]
    rfl
  · rw [show (263 : Fin 1220) = ports 1 from rfl,embedState_stack reg ports caller b ports.injective 1]
    rfl
  · exact (embedState_stack_frame reg ports caller b 86 (by decide)).trans rfl
  · exact (embedState_stack_frame reg ports caller b 257 (by decide)).trans rfl
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j,rfl⟩
    change 80+j.val < 80 at hi
    omega

#print axioms physical_probe
end GIRTests.RegisterDFSCore
