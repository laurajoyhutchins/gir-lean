/-
Host run bound adapted from vendor/anthropic/GIRHostResult.lean and
Anthropic formal-math ToTuring/Machine/Host.lean, revision
6bb031d7ecd6f25331359cd20e5d4333f389da9b.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Changes: retain the supplied fragments rather than existentially select
them; reuse terminalLoop_within, result reader and Boolean lowering.
-/
import GIR.Complexity.Composition.LabelCode
import GIR.Complexity.Composition.NumberedPolyTWitness
import GIR.Complexity.Composition.PolyTFrozenLowering
import GIR.Complexity.Composition.PolyTContractCounter

namespace GIR.Complexity.ConstructiveHost
open Groundwork Groundwork.TM Groundwork.Host Turing GIR.Contract.V1 Stepped
open PolyTContractCounter ContractAnswer

/-- Compiler output for an already named typed machine with word output.
Each of the four actual fragments carries an explicit label numbering.
No data is recovered from an existential proposition. -/
structure Witness (M : Stepped Word Word) where
  enc : Enc M.σ
  carried : @Carried M.σ enc M.sz
  init : @PolyTWitness Word M.σ _ enc M.init
  step : @PolyTWitness M.σ M.σ enc enc M.step
  marker : @PolyTWitness M.σ (Option Bool) enc _ (terminalMarker M).out
  result : @PolyTWitness M.σ (Option Word) enc _ M.out
  initLabels : LabelCode init.fragment.Λ
  stepLabels : LabelCode step.fragment.Λ
  markerLabels : LabelCode marker.fragment.Λ
  resultLabels : LabelCode result.fragment.Λ

/-- Derive the completion marker from the same numbered result witness.
The four-fragment host interface is assembled without another compiler proof. -/
def Witness.ofNumbered {M : Stepped Word Word} (w : NumberedStepped M) :
    Witness M := by
  letI : Enc M.σ := w.enc
  let marker : NumberedPolyTWitness (terminalMarker M).out :=
    NumberedPolyTWitness.optionElim w.out (NumberedPolyTWitness.const none)
      (NumberedPolyTWitness.const (some true))
  exact {
    enc := w.enc, carried := w.carried,
    init := w.init.witness, step := w.step.witness,
    marker := marker.witness, result := w.out.witness,
    initLabels := w.init.labels, stepLabels := w.step.labels,
    markerLabels := marker.labels, resultLabels := w.out.labels }

def host {M : Stepped Word Word} (w : Witness M) : FrIO := by
  letI : Enc M.σ := w.enc
  exact ResultHost.prog w.init.fragment w.step.fragment w.marker.fragment w.result.fragment

def hostLabels {M : Stepped Word Word} (w : Witness M) : LabelCode (host w).Λ :=
  LabelCode.resultHost w.initLabels w.stepLabels w.markerLabels w.resultLabels

/-- Data-only compilation: no evaluation of a resource coefficient is
needed to obtain the finite program. -/
def program {M : Stepped Word Word} (w : Witness M) : Program :=
  LabelCode.program ((host w).seq WordOutput.output)
    (LabelCode.sum (hostLabels w) LabelCode.output)

/-- The original host bound, now for the specific supplied fragments. -/
theorem host_within {M : Stepped Word Word} (w : Witness M) :
    ∃ c : Nat, ∀ (x : Word) (T S : Nat) (b : Word), M.Runs x T S b →
      (host w).Within (withIO x (st [] [] [] []))
        (c * (T + 1) * (x.length + S + 1) ^ c)
        (withIO [] (st (wd (some b)) [] [] [])) ∧
      (wd (some b)).length ≤ c * (T + 1) * (x.length + S + 1) ^ c := by
  let : Enc M.σ := w.enc
  let : Carried M.σ := w.carried
  let I := w.init.elim
  let Pi := I.deferred.force
  let tI := I.time
  have pI := I.polynomial.toPB
  have mI := I.monotone
  have hI := I.runs
  let Step := w.step.elim
  let Ps := Step.deferred.force
  let tS := Step.time
  have pS := Step.polynomial.toPB
  have mS := Step.monotone
  have hS := Step.runs
  let O := w.marker.elim
  let Po := O.deferred.force
  let tO := O.time
  have pO := O.polynomial.toPB
  have mO := O.monotone
  have hO := O.runs
  let R := w.result.elim
  let Pr := R.deferred.force
  let tR := R.time
  have pR := R.polynomial.toPB
  have mR := R.monotone
  have hR := R.runs
  have hlenR := R.lengthBound
  let L : ℕ → ℕ := fun n => 7 * (n + 2)
  let K : ℕ → ℕ := fun n => 3 * L n + 3 + tO (L n)
  let G : ℕ → ℕ := fun n => 1 + (tS (L n) + K n)
  let Q : ℕ → ℕ := fun n => 4*n+3 + (tI (3*n+2) + K n) + 1 +
    tR (L n) + 1 + G n
  have pL : PB L := (PB.const 7).mul (PB.id'.add (PB.const 2))
  have pK : PB K := (((PB.const 3).mul pL).add (PB.const 3)).add (pO.comp pL)
  have pG : PB G := (PB.const 1).add ((pS.comp pL).add pK)
  have pQ : PB Q :=
    let pA := (((PB.const 4).mul PB.id').add (PB.const 3)).add
      ((pI.comp (((PB.const 3).mul PB.id').add (PB.const 2))).add pK)
    (((pA.add (PB.const 1)).add (pR.comp pL)).add (PB.const 1)).add pG
  obtain ⟨c,hc⟩ := pQ
  refine ⟨c, fun x T S b hr => ?_⟩
  · let n := x.length + S
    have hL : ∀ s : M.σ, size s ≤ S → len s ≤ L n := by
      intro s hs
      have h := Carried.le s
      dsimp [L,n]
      omega
    obtain ⟨s',hs',hout,hloop⟩ :=
      terminalLoop_within M hS hO mS mO hL hr
    let : Enc (terminalMarker M).σ := inferInstanceAs (Enc M.σ)
    have h1 := prologue_within x
    have h2 := within_io ((hI x [] [] [] []).seq
      (look_within (M := terminalMarker M) hO (M.init x) [] [] [] [])) []
    simp only [List.append_nil] at h2
    have h3 := within_io (hR s' [] [] [] []) [true]
    rw [hout] at h3
    simp only [List.append_nil] at h3 hloop
    change Frag.Within (mainLoop Ps Po)
      (withIO [] (st (wd ((terminalMarker M).out (M.init x)) ++ wd (M.init x)) [] [] []))
      (T * (1 + (tS (L n) + (3 * L n + 3 + tO (L n)))) + 1)
      (withIO [true] (st (wd s') [] [] [])) at hloop
    have h4 := ResultHost.clearMarker_within (wd (some b))
    have h := (((h1.seq h2).seq hloop).seq h3).seq h4
    have hi : size (M.init x) ≤ S := by
      cases hr with
      | halt _ hs => exact hs
      | step _ hs _ => exact hs
    have hinit := hL _ hi
    have hfin := hL s' hs'
    have gi := mI (show len x ≤ 3*n+2 by rw [len_bools]; dsimp [n]; omega)
    have go := mO hinit
    have gr := mR hfin
    change tI (len x) ≤ tI (3*n+2) at gi
    change tO (len (M.init x)) ≤ tO (L n) at go
    change tR (len s') ≤ tR (L n) at gr
    have hq := hc n
    change Q n ≤ c*(n+1)^c at hq
    have hG : G n ≤ c*(n+1)^c := by
      dsimp [Q] at hq
      omega
    have hm := Nat.mul_le_mul_left T hG
    have he : c*(T+1)*(n+1)^c = T*(c*(n+1)^c)+c*(n+1)^c := by ring
    change (ResultHost.prog Pi Ps Po Pr).Within _ (c*(T+1)*(n+1)^c) _ ∧
      (wd (some b)).length ≤ c*(T+1)*(n+1)^c
    refine ⟨h.mono ?_, ?_⟩
    · change 4*x.length+3 + (tI (len x) + (3*len (M.init x)+3+tO (len (M.init x)))) +
        (T * (1 + (tS (L n) + (3 * L n + 3 + tO (L n)))) + 1) +
        tR (len s') + 1 ≤ c*(T+1)*(n+1)^c
      rw [he]
      dsimp [Q] at hq
      dsimp [G,K] at hG hm hq
      have hlen := len_bools x
      have hinit' := hL (M.init x) hi
      dsimp [tI, tS, tO, tR, n, L] at *
      omega
    · have hs := hlenR s'
      rw [hout] at hs
      have hz : (wd (some b)).length ≤ tR (L n) := hs.trans gr
      have hq' : tR (L n) ≤ c*(n+1)^c := by dsimp [Q] at hq; omega
      rw [he]
      exact (hz.trans hq').trans (Nat.le_add_left _ _)


/-- The very same executable program obeys the existing frozen operational
bound after canonical word readout and Boolean-stack numbering. -/
theorem program_within {M : Stepped Word Word} (w : Witness M) :
    ∃ c : Nat, ∀ (x : Word) (T S : Nat) (b : Word), M.Runs x T S b →
      HaltsWithin (program w) x b (c*(T+1)*(x.length+S+1)^c) := by
  obtain ⟨c, hc⟩ := host_within w
  refine ⟨5*c+2, ?_⟩
  intro x T S b h
  obtain ⟨hr, hlen⟩ := hc x T S b h
  have ho := WordOutput.output_within (wd (some b))
  rw [WordOutput.digits_some] at ho
  apply LabelCode.program_halts
  apply (hr.seq ho).mono
  let X := x.length+S+1
  have hx : 0 < X := by dsimp [X]; omega
  have hp : X^c ≤ X^(5*c+2) := Nat.pow_le_pow_right hx (by omega)
  have hb : 1 ≤ (T+1)*X^(5*c+2) := Nat.mul_pos (by omega) (Nat.pow_pos hx)
  change c*(T+1)*X^c + (4*(wd (some b)).length+2) ≤ (5*c+2)*(T+1)*X^(5*c+2)
  change (wd (some b)).length ≤ c*(T+1)*X^c at hlen
  have hle : c*(T+1)*X^c ≤ c*(T+1)*X^(5*c+2) := Nat.mul_le_mul_left _ hp
  rw [Nat.add_mul, Nat.add_mul]
  have he : 5*c*(T+1)*X^(5*c+2) = 5*(c*(T+1)*X^(5*c+2)) := by ring
  rw [he]
  have hh : 2*(T+1)*X^(5*c+2) = 2*((T+1)*X^(5*c+2)) := by ring
  rw [hh]
  omega

/-- No new counting or complexity proof is required once the four
data-valued fragments for the actual GIR machine are supplied. -/
theorem wordCounter_accepts (w : Witness (wordCounter.mapOut answer)) :
    Accepts (program w) := by
  obtain ⟨c, hc⟩ := program_within w
  obtain ⟨K,d,H,G,hH,hG,hwidth⟩ := wordCounter_exact_subexponential_on_width3
  apply GIR.Complexity.FinalAcceptance.accepts_of_runs wordCounter (program w)
    K d c c H G hH hG hwidth wordCounter_exact_above_width3
  intro F T S b h
  have hr := hc (encodeCNF F) T S (answer b) (mapOut_runs h)
  rwa [answer_eq] at hr

/-- The final acceptance theorem for a numbered certificate of the original
Nat-valued typed counter and a numbered certificate of canonical readout. -/
theorem accepts_numbered_counter (w : NumberedStepped wordCounter)
    (out : NumberedPolyTWitness answer) :
    Accepts (program (Witness.ofNumbered (w.mapOut out))) :=
  wordCounter_accepts (Witness.ofNumbered (w.mapOut out))

section Dispatch

open GIR.Complexity.ContractInput GIR.Complexity.RawCounter PolyTDFS
open NumberedPolyTWitness

/-- The existing wordCounter dispatch, with data-valued branch certificates.
This is the same input parser, state sum, transition and output as the
original wordCounterCompiler, not a second counter. -/
def wordCounterNumbered
    (concrete : NumberedStepped sparsifiedCounter) (fallback : NumberedStepped wide)
    (entryW : NumberedPolyTWitness entry) (parseW : NumberedPolyTWitness parse)
    (narrowW : NumberedPolyTWitness narrow) : NumberedStepped wordCounter := by
  letI : Enc sparsifiedCounter.σ := concrete.enc
  letI : Carried sparsifiedCounter.σ := concrete.carried
  letI : Enc wide.σ := fallback.enc
  letI : Carried wide.σ := fallback.carried
  letI : Enc WideState := fallback.enc
  letI : Carried WideState := fallback.carried
  letI : Enc wordCounter.σ := inferInstanceAs (Enc (sparsifiedCounter.σ ⊕ WideState))
  letI : Carried wordCounter.σ := inferInstanceAs (Carried (sparsifiedCounter.σ ⊕ WideState))
  refine { enc := inferInstance, carried := inferInstance, init := ?_, step := ?_, out := ?_ }
  · let hi := comp concrete.init entryW
    let hw : NumberedPolyTWitness (fun w : Word => (wide.init (parse w) : WideState)) :=
      comp fallback.init parseW
    let hn : NumberedPolyTWitness (fun w : Word => narrow (parse w)) := comp narrowW parseW
    change NumberedPolyTWitness (fun w : Word =>
      if narrow (parse w) then (Sum.inl (sparsifiedCounter.init (entry w)) : sparsifiedCounter.σ ⊕ WideState)
      else .inr (wide.init (parse w)))
    exact (cond' hn (inl' hi) (inr' hw)).congr
      (fun w => by cases narrow (parse w) <;> rfl)
  · change NumberedPolyTWitness (fun s : sparsifiedCounter.σ ⊕ WideState =>
      s.elim (fun a => (Sum.inl (sparsifiedCounter.step a) : sparsifiedCounter.σ ⊕ WideState))
        (fun b => .inr (wide.step b)))
    exact sumCore (inl' concrete.step) (inr' fallback.step)
  · change NumberedPolyTWitness (fun s : sparsifiedCounter.σ ⊕ WideState =>
      s.elim sparsifiedCounter.out wide.out)
    exact sumCore concrete.out fallback.out

end Dispatch

#print axioms host_within
#print axioms program_within
#print axioms wordCounter_accepts
end GIR.Complexity.ConstructiveHost
