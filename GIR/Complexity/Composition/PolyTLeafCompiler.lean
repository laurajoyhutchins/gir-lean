import GIR.Complexity.Composition.PolyTLeafRun

namespace GIR.Complexity.PolyTLeafRun
open Groundwork PolyTOccurrenceRun
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
/-- No hidden reduction or multiplicity oracle. The compiler only needs
the actual `IsPolyT` instance of the dense body. -/
local instance prepEnc : Enc Prep.σ := PolyTPreparationRun.preparationIsPolyT.enc
local instance prepCarried : Carried Prep.σ := PolyTPreparationRun.preparationIsPolyT.carried

section Compiler
variable (D : DenseBody) [IsPolyT D]
local instance denseEnc : Enc D.σ := IsPolyT.enc (M:=D)
local instance denseCarried : Carried D.σ := IsPolyT.carried (M:=D)

@[instance_reducible] def leafIsPolyT : IsPolyT (machine D) where
  enc := inferInstanceAs (Enc (State D))
  carried := inferInstanceAs (Carried (State D))
  init := by
    have hi := PolyTPreparationRun.preparationIsPolyT.init
    have hp := PolyT.comp (g := preparationInput) hi preparationInput_poly
    change PolyT (init D)
    unfold init
    exact PolyT.inl' (PolyT.prodMk PolyT.id' hp)
  step := by
    have hp := PolyTPreparationRun.preparationIsPolyT.step
    have ho := PolyTPreparationRun.preparationIsPolyT.out
    have hi := IsPolyT.init (M:=D)
    have hd := IsPolyT.step (M:=D)
    have hleft : PolyT (fun p : Input × Prep.σ => (Prep.out p.2).elim
        (.inl (p.1,Prep.step p.2) : State D) (fun b => .inr (p.1,D.init b))) := by
      have htest : PolyT (fun p : Input × Prep.σ => Prep.out p.2) := PolyT.comp (g := Prod.snd) ho PolyT.id'.snd
      have hno : PolyT (fun p : Input × Prep.σ => (.inl (p.1,Prep.step p.2) : State D)) :=
        PolyT.inl' (PolyT.prodMk PolyT.id'.fst (PolyT.comp (g := Prod.snd) hp PolyT.id'.snd))
      have hyes : PolyT (fun p : (Input × Prep.σ) × PreparedOutput => (.inr (p.1.1,D.init p.2) : State D)) :=
        PolyT.inr' (PolyT.prodMk PolyT.id'.fst.fst (PolyT.comp (g := Prod.snd) hi PolyT.id'.snd))
      have h := PolyT.optionElim (f := fun (p : Input × Prep.σ) (b : PreparedOutput) => (.inr (p.1,D.init b) : State D)) htest hno hyes
      exact h
    have hright : PolyT (fun p : Input × D.σ => (.inr (p.1,D.step p.2) : State D)) :=
      PolyT.inr' (PolyT.prodMk PolyT.id'.fst (PolyT.comp (g := Prod.snd) hd PolyT.id'.snd))
    change PolyT (advance D)
    unfold advance
    exact PolyT.sumCore hleft hright
  out := by
    have ho := IsPolyT.out (M:=D)
    have hyes : PolyT (fun p : (Input × D.σ) × Nat => some (finalize (p.1.1,p.2))) :=
      PolyT.some' (PolyT.comp (g := fun p : (Input × D.σ) × Nat => (p.1.1,p.2)) finalize_poly (by fun_prop))
    have hright : PolyT (fun p : Input × D.σ => (D.out p.2).map (fun c => finalize (p.1,c))) := by
      refine (PolyT.optionElim (f := fun (p : Input × D.σ) (c : Nat) => some (finalize (p.1,c))) (PolyT.comp (g := fun p : Input × D.σ => p.2) ho PolyT.id'.snd) (PolyT.const none) hyes).congr ?_
      intro p; cases D.out p.2 <;> rfl
    change PolyT (result D)
    unfold result
    exact PolyT.sumCore (PolyT.const (none : Option Nat) : PolyT (fun _ : Input × Prep.σ => none)) hright
end Compiler

#print axioms leafIsPolyT
end GIR.Complexity.PolyTLeafRun
