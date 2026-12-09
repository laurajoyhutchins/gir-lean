import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryClogProgram

/-! Reuse-first implementation of the double-logarithmic schedule prefix.
All four calls are existing measured finite programs. The clamp and handoff
to the threshold command are separate, explicitly outstanding boundaries. -/
namespace GIR.Complexity
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls CounterPrograms
open BinaryClogProgram

/-- Bound for two linear ripple calls and two quadratic logarithm calls. -/
theorem reusedLogPrefix_cost (L : Nat) :
    (8*L+8)+(8*(L+1)+8)+2*((L+2)*(8*(L+2)+16)+12) ≤ 32*(L+3)^2 := by
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul]
  rw [show L*(8*L) = 8*(L*L) by ac_rfl]
  omega

def reusedLogPrefix : Cmd 3 3 :=
  .seq Setup.increment (.seq Setup.increment
    (.seq Setup.logarithm Setup.logarithm))

/-- The pre-clamp schedule value comes from an actual composed evaluation,
not a source-level cost proxy. The endpoint is a clean word interface. -/
theorem reusedLogPrefix_eval (w : List Bool) :
    ∃ out t, value out = ((value w+2).log2).log2 ∧
      out.length ≤ w.length+2 ∧ t ≤ 32*(w.length+3)^2 ∧
      Eval reusedLogPrefix t (Setup.io w) (Setup.io out) := by
  let w1 := ripple true w
  let w2 := ripple true w1
  obtain ⟨l1,t1,hv1,hl1,ht1,he1⟩ := Setup.logarithm_eval w2
  obtain ⟨l2,t2,hv2,hl2,ht2,he2⟩ := Setup.logarithm_eval l1
  have hinc1 := Setup.increment_eval w
  have hinc2 := Setup.increment_eval w1
  have hlen1 : w1.length ≤ w.length+1 := ripple_length_le true w
  have hlen2 : w2.length ≤ w.length+2 := (ripple_length_le true w1).trans (by omega)
  have hvw2 : value w2 = value w+2 := by
    dsimp [w2,w1]
    rw [value_increment,value_increment]
  have hc1 := rippleCost_le true w
  have hc2 := rippleCost_le true w1
  have hb1 := ht1.trans (Floor.logBound_mono hlen2)
  have hb2 := ht2.trans (Floor.logBound_mono (hl1.trans hlen2))
  refine ⟨l2,rippleCost true w+1+(rippleCost true w1+1+(t1+t2)),?_,hl2.trans (hl1.trans hlen2),?_,?_⟩
  · rw [hv2,hv1,hvw2]
  · exact (show rippleCost true w+1+(rippleCost true w1+1+(t1+t2)) ≤
      (8*w.length+8)+(8*(w.length+1)+8)+2*((w.length+2)*(8*(w.length+2)+16)+12) by
      unfold Floor.logBound at hb1 hb2
      omega).trans (reusedLogPrefix_cost w.length)
  · exact hinc1.seq (hinc2.seq (he1.seq he2))

#print axioms reusedLogPrefix_cost
#print axioms reusedLogPrefix_eval
end GIR.Complexity
