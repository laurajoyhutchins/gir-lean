import GIR.Complexity.Composition.PolyTDenseTraversal

/-! Compiler closure for the actual nested prepared counter. The only
remaining instance is the single signed contraction body. -/
namespace GIR.Complexity.PolyTDenseTraversal
open Groundwork PolyTTraversal ProducerControl
set_option maxHeartbeats 500000

private theorem maskStart_poly : PolyT (fun p : Nat × Nat => maskStart p.1 p.2) := by
  unfold maskStart; fun_prop
private theorem choiceStart_poly : PolyT choiceStart := by unfold choiceStart; fun_prop
private theorem maskNextOption_poly : PolyT maskNextOption := by
  unfold maskNextOption cursorStart maskControlLive
  exact PolyT.comp (f := fun c : MaskControl => if c.2.2.2.2 then some c else none) (by fun_prop) maskControlNext_poly
private theorem choiceNextOption_poly : PolyT choiceNextOption := by
  unfold choiceNextOption cursorStart choiceControlLive
  exact PolyT.comp (f := fun c : ChoiceControl => if c.2.2.2.2 then some c else none) (by fun_prop) choiceControlNext_poly
private theorem maskPayload_poly : PolyT maskPayload := by unfold maskPayload; fun_prop
private theorem choicePayload_poly : PolyT choicePayload := by unfold choicePayload; fun_prop
private theorem axisStart_poly : PolyT axisStart := by unfold axisStart; fun_prop
private theorem axisNext_poly : PolyT (fun p : Nat × Nat => axisNext p.1 p.2) := by unfold axisNext; fun_prop

@[instance_reducible] noncomputable def masksPoly {α β : Type} [Enc α] [Enc β] [HasSize α] [Carried α]
    (n cap : α → Nat) (build : α → GIR.RobustRetrieval.Mask → β) (D : Stepped β Int) [IsPolyT D]
    (hn : PolyT n) (hc : PolyT cap) (hb : PolyT (fun p : α × GIR.RobustRetrieval.Mask => build p.1 p.2)) :
    IsPolyT (masks n cap build D) := by
  apply PolyTContextLoop.machinePoly
  · exact PolyT.comp (g := fun a : α => (n a,cap a)) maskStart_poly (PolyT.prodMk hn hc)
  · exact PolyT.comp maskNextOption_poly PolyT.id'.snd
  · exact PolyT.optionMap (f := fun (p : α × MaskControl) m => build p.1 m)
      (PolyT.comp hb (PolyT.prodMk PolyT.id'.fst.fst PolyT.id'.snd))
      (PolyT.comp maskPayload_poly PolyT.id'.snd)

@[instance_reducible] noncomputable def advicePoly {α β : Type} [Enc α] [Enc β] [HasSize α] [Carried α]
    (rad : α → List Nat) (build : α → List Nat → β) (D : Stepped β Int) [IsPolyT D]
    (hr : PolyT rad) (hb : PolyT (fun p : α × List Nat => build p.1 p.2)) :
    IsPolyT (advice rad build D) := by
  apply PolyTContextLoop.machinePoly
  · exact PolyT.comp choiceStart_poly hr
  · exact PolyT.comp choiceNextOption_poly PolyT.id'.snd
  · exact PolyT.optionMap (f := fun (p : α × ChoiceControl) d => build p.1 d)
      (PolyT.comp hb (PolyT.prodMk PolyT.id'.fst.fst PolyT.id'.snd))
      (PolyT.comp choicePayload_poly PolyT.id'.snd)

@[instance_reducible] noncomputable def axesPoly {α β : Type} [Enc α] [Enc β] [HasSize α] [Carried α]
    (w : α → Nat) (build : α → Nat → β) (D : Stepped β Int) [IsPolyT D]
    (hw : PolyT w) (hb : PolyT (fun p : α × Nat => build p.1 p.2)) :
    IsPolyT (axes w build D) := by
  apply PolyTContextLoop.machinePoly
  · exact PolyT.comp axisStart_poly hw
  · exact PolyT.comp axisNext_poly (PolyT.prodMk (PolyT.comp hw PolyT.id'.fst) PolyT.id'.snd)
  · exact PolyT.some' hb

open PolyTOccupiedCopies

theorem radices_poly : PolyT radices := by
  unfold radices
  have hm : PolyT (fun p : PreparedOutput × List SlotData => p.1.1.2.1.map fun _ => p.2.length+1) := by
    apply PolyT.map (f := fun (p : PreparedOutput × List SlotData) (_ : GIR.RobustRetrieval.Mask) => p.2.length+1)
    · exact PolyT.add (PolyT.length PolyT.id'.fst.snd) (PolyT.const 1)
    · exact PolyT.id'.fst.fst.snd.fst
  exact PolyT.flatMap hm (PolyT.id'.fst.snd.snd.fst)

theorem width_poly : PolyT width := by unfold width; fun_prop
theorem incidences_poly : PolyT incidences := by unfold incidences; fun_prop

@[instance_reducible] noncomputable def bodyIsPolyT (D : Contraction) [IsPolyT D] : IsPolyT (body D) := by
  letI hm : IsPolyT (maskBody D) := masksPoly _ _ _ D
    (PolyT.comp incidences_poly PolyT.id'.fst.fst.fst) (by fun_prop) PolyT.id'
  letI hg : IsPolyT (gammaBody D) := advicePoly _ _ (maskBody D)
    (PolyT.comp radices_poly PolyT.id'.fst.fst) PolyT.id'
  letI ha : IsPolyT (axisBody D) := axesPoly _ _ (gammaBody D)
    (PolyT.comp width_poly PolyT.id'.fst) PolyT.id'
  letI he : IsPolyT (signedBody D) := advicePoly _ _ (axisBody D) radices_poly PolyT.id'
  refine {
    enc := IsPolyT.enc (M := signedBody D)
    carried := IsPolyT.carried (M := signedBody D)
    init := IsPolyT.init (M := signedBody D)
    step := IsPolyT.step (M := signedBody D)
    out := ?_ }
  exact PolyT.optionMap (f:=fun (_ : (signedBody D).σ) z => z.toNat)
    (PolyT.toNat PolyT.id'.snd) (IsPolyT.out (M:=signedBody D))

#print axioms bodyIsPolyT
end GIR.Complexity.PolyTDenseTraversal
