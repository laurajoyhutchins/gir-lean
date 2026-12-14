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

/-- Resource functions for the actual host fragments. The fixed cost
includes initialization and result extraction, but not final word readout.
The output-length bound does not multiply by the number of typed steps. -/
structure HostResources where
  fixed : Nat → Nat
  perStep : Nat → Nat
  resultLength : Nat → Nat

def HostResources.hostTime (r : HostResources) (T n : Nat) : Nat :=
  r.fixed n + T*r.perStep n

def HostResources.programTime (r : HostResources) (T n : Nat) : Nat :=
  r.hostTime T n + 4*r.resultLength n+2

/-- Read the resource functions from the compiler's data-valued witnesses,
without materializing the finite transition table or selecting a PB witness. -/
def Witness.resources {M : Stepped Word Word} (w : Witness M) : HostResources := by
  letI : Enc M.σ := w.enc
  let tI := w.init.timeBound
  let tS := w.step.timeBound
  let tO := w.marker.timeBound
  let tR := w.result.timeBound
  let L := fun n : Nat => 7*(n+2)
  let K := fun n => 3*L n+3+tO (L n)
  exact {
    fixed := fun n => 4*n+3+(tI (3*n+2)+K n)+1+tR (L n)+1
    perStep := fun n => 1+(tS (L n)+K n)
    resultLength := fun n => w.result.outputBound (L n) }

/-- Data-valued polynomial profile of each phase, with independent degree
and coefficient. The computed functions remain tied to the same witnesses. -/
def Witness.fixedPolynomial {M : Stepped Word Word} (w : Witness M) :
    PBWitness w.resources.fixed := by
  letI : Enc M.σ := w.enc
  let pL := (PBWitness.const 7).mul (PBWitness.id'.add (PBWitness.const 2))
  let pK := (((PBWitness.const 3).mul pL).add (PBWitness.const 3)).add
    (w.marker.timePolynomial.comp pL)
  let pI := w.init.timePolynomial.comp (((PBWitness.const 3).mul PBWitness.id').add (PBWitness.const 2))
  let pR := w.result.timePolynomial.comp pL
  let pA := (((PBWitness.const 4).mul PBWitness.id').add (PBWitness.const 3)).add (pI.add pK)
  exact ((pA.add (PBWitness.const 1)).add pR).add (PBWitness.const 1)

def Witness.perStepPolynomial {M : Stepped Word Word} (w : Witness M) :
    PBWitness w.resources.perStep := by
  letI : Enc M.σ := w.enc
  let pL := (PBWitness.const 7).mul (PBWitness.id'.add (PBWitness.const 2))
  let pK := (((PBWitness.const 3).mul pL).add (PBWitness.const 3)).add
    (w.marker.timePolynomial.comp pL)
  exact (PBWitness.const 1).add ((w.step.timePolynomial.comp pL).add pK)

def Witness.resultPolynomial {M : Stepped Word Word} (w : Witness M) :
    PBWitness w.resources.resultLength := by
  letI : Enc M.σ := w.enc
  exact w.result.outputPolynomial.comp
    ((PBWitness.const 7).mul (PBWitness.id'.add (PBWitness.const 2)))

theorem resources_poly {M : Stepped Word Word} (w : Witness M) :
    PB w.resources.fixed ∧ PB w.resources.perStep ∧ PB w.resources.resultLength :=
  ⟨w.fixedPolynomial.toPB,w.perStepPolynomial.toPB,w.resultPolynomial.toPB⟩

/-- Normalize the complete fixed and per-transition allowances using the
same polynomial algebra. The degree is independent of coefficient size. -/
def Witness.overheadPolynomial {M : Stepped Word Word} (w : Witness M) :
    PBWitness (fun n => w.resources.fixed n+w.resources.perStep n+
      4*w.resources.resultLength n+2) :=
  (((w.fixedPolynomial.add w.perStepPolynomial).add
    ((PBWitness.const 4).mul w.resultPolynomial)).add (PBWitness.const 2))

theorem programTime_polynomial_le {M : Stepped Word Word} (w : Witness M) (T n : Nat) :
    w.resources.programTime T n ≤
      w.overheadPolynomial.scale*(T+1)*(n+1)^w.overheadPolynomial.degree := by
  let C := w.overheadPolynomial.scale*(n+1)^w.overheadPolynomial.degree
  have h : w.resources.fixed n+w.resources.perStep n+4*w.resources.resultLength n+2 ≤ C :=
    w.overheadPolynomial.le_separate n
  have hstep := Nat.mul_le_mul_left T (show w.resources.perStep n ≤ C by omega)
  have he : w.overheadPolynomial.scale*(T+1)*(n+1)^w.overheadPolynomial.degree = C+T*C := by
    dsimp [C]
    ring
  rw [he]
  unfold HostResources.programTime HostResources.hostTime
  omega

/-- Apply the generated coefficient and degree, without merging them into
an existential common exponent. The resulting exponent is still sublinear
whenever the supplied typed time and workspace exponents are sublinear. -/
theorem programTime_uniform_le {M : Stepped Word Word} (w : Witness M)
    (K d n L T S f g : Nat)
    (hT : T ≤ K*(n+L+3)^d*2^f) (hS : S ≤ K*(n+L+3)^d*2^g) :
    w.resources.programTime T (L+S) ≤
      w.overheadPolynomial.scale*(K+1)^(w.overheadPolynomial.degree+1)*
        (n+L+3)^((d+1)*(w.overheadPolynomial.degree+1))*
        2^(f+w.overheadPolynomial.degree*g) :=
  (programTime_polynomial_le w T (L+S)).trans
    (PolyTUniformHost.host_cost_le K d w.overheadPolynomial.scale
      w.overheadPolynomial.degree n L T S f g hT hS)

/-- Machine-readable phase coefficients and degrees, computed from the
compiler witnesses. These are upper envelopes, not tight complexity claims. -/
def Witness.polynomialProfile {M : Stepped Word Word} (w : Witness M) :
    List (String × Nat × Nat) :=
  [("fixed",w.fixedPolynomial.scale,w.fixedPolynomial.degree),
   ("per_transition",w.perStepPolynomial.scale,w.perStepPolynomial.degree),
   ("output_length",w.resultPolynomial.scale,w.resultPolynomial.degree),
   ("combined_overhead",w.overheadPolynomial.scale,w.overheadPolynomial.degree)]

/-- A directly evaluable bound for the supplied host, with separate fixed,
per-transition and output costs. The certificate uses the actual fragment
run, not benchmark measurements or a new execution model. -/
theorem host_within_derived {M : Stepped Word Word} (w : Witness M)
    (x : Word) (T S : Nat) (b : Word) (hr : M.Runs x T S b) :
    (host w).Within (withIO x (st [] [] [] []))
      (w.resources.hostTime T (x.length+S))
      (withIO [] (st (wd (some b)) [] [] [])) ∧
    (wd (some b)).length ≤ w.resources.resultLength (x.length+S) := by
  let : Enc M.σ := w.enc
  let : Carried M.σ := w.carried
  let Pi := w.init.deferred.force
  let tI := w.init.timeBound
  have mI := resourceMonomial_mono w.init.timeParameters
  have hI := w.init.runsSeparate
  let Ps := w.step.deferred.force
  let tS := w.step.timeBound
  have mS := resourceMonomial_mono w.step.timeParameters
  have hS := w.step.runsSeparate
  let Po := w.marker.deferred.force
  let tO := w.marker.timeBound
  have mO := resourceMonomial_mono w.marker.timeParameters
  have hO := w.marker.runsSeparate
  let Pr := w.result.deferred.force
  let tR := w.result.timeBound
  have mR := resourceMonomial_mono w.result.timeParameters
  have hR := w.result.runsSeparate
  have hlenR := w.result.lengthSeparate
  let L : ℕ → ℕ := fun n => 7 * (n + 2)
  let K : ℕ → ℕ := fun n => 3 * L n + 3 + tO (L n)
  let G : ℕ → ℕ := fun n => 1 + (tS (L n) + K n)
  let n := x.length + S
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
  change (ResultHost.prog Pi Ps Po Pr).Within _ (w.resources.hostTime T n) _ ∧
    (wd (some b)).length ≤ w.resources.resultLength n
  refine ⟨h.mono ?_,?_⟩
  · change 4*x.length+3 + (tI (len x) + (3*len (M.init x)+3+tO (len (M.init x)))) +
      (T * G n + 1) + tR (len s') + 1 ≤
      (4*n+3+(tI (3*n+2)+K n)+1+tR (L n)+1)+T*G n
    dsimp only [K,tI,tO,tR,PolyTWitness.timeBound] at gi go gr ⊢
    omega
  · have hs := hlenR s'
    rw [hout] at hs
    exact hs.trans (resourceMonomial_mono w.result.outputParameters hfin)

/-- Compatibility envelope for existing users. The explicit resource
functions above are the source of its polynomial witness. -/
theorem host_within {M : Stepped Word Word} (w : Witness M) :
    ∃ c : Nat, ∀ (x : Word) (T S : Nat) (b : Word), M.Runs x T S b →
      (host w).Within (withIO x (st [] [] [] []))
        (c * (T + 1) * (x.length + S + 1) ^ c)
        (withIO [] (st (wd (some b)) [] [] [])) ∧
      (wd (some b)).length ≤ c * (T + 1) * (x.length + S + 1) ^ c := by
  obtain ⟨hf,hp,ho⟩ := resources_poly w
  let r := w.resources
  obtain ⟨c,hc⟩ := (hf.add hp).add ho
  refine ⟨c,?_⟩
  intro x T S b h
  obtain ⟨hr,hl⟩ := host_within_derived w x T S b h
  let n := x.length+S
  let B := c*(n+1)^c
  have hB : r.fixed n+r.perStep n+r.resultLength n ≤ B := hc n
  have hstep := Nat.mul_le_mul_left T (show r.perStep n ≤ B by omega)
  have he : c*(T+1)*(n+1)^c = B+T*B := by dsimp [B]; ring
  rw [he]
  refine ⟨hr.mono ?_,?_⟩
  · change r.fixed n+T*r.perStep n ≤ B+T*B
    omega
  · change (wd (some b)).length ≤ r.resultLength n at hl
    omega

/-- The actual numbered program's derived step bound, including output
readout at its own length bound rather than at total host running time. -/
theorem program_within_derived {M : Stepped Word Word} (w : Witness M)
    (x : Word) (T S : Nat) (b : Word) (h : M.Runs x T S b) :
    HaltsWithin (program w) x b (w.resources.programTime T (x.length+S)) := by
  obtain ⟨hr,hlen⟩ := host_within_derived w x T S b h
  have ho := WordOutput.output_within (wd (some b))
  rw [WordOutput.digits_some] at ho
  apply LabelCode.program_halts
  apply (hr.seq ho).mono
  unfold HostResources.programTime
  omega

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

/-- Compose the generated compiler bound with the typed GIR resource
certificate. This is the actual supplied numbered program, conditional
only on its data-valued compiler witness, not the classically chosen
program from the separate frozen acceptance construction. -/
theorem wordCounter_within_derived_of_typed (w : Witness (wordCounter.mapOut answer))
    (bound : ExactSubexponentialTimeSpaceOn wordCounter width3 encodeCNF cnfCount
      CNF.n (fun F => F.n + (encodeCNF F).length + 3)) :
    ∃ (K d : Nat) (H G : Nat → Nat),
      SublinearExponent H ∧ SublinearExponent G ∧
      ∀ F : CNF, width3 F →
        HaltsWithin (program w) (encodeCNF F) (encodeAnswer (cnfCount F))
          (w.resources.programTime
            (K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n))
            ((encodeCNF F).length+K*(F.n+(encodeCNF F).length+3)^d*2^(G F.n))) := by
  obtain ⟨K,d,H,G,hH,hG,hwidth⟩ := bound
  refine ⟨K,d,H,G,hH,hG,?_⟩
  intro F hw
  obtain ⟨T,S,hr,hT,hS⟩ := hwidth F hw
  have h := program_within_derived w (encodeCNF F) _ _ (answer (cnfCount F))
    (mapOut_runs (hr.mono hT hS))
  rwa [answer_eq] at h

theorem wordCounter_within_derived (w : Witness (wordCounter.mapOut answer)) :
    ∃ (K d : Nat) (H G : Nat → Nat),
      SublinearExponent H ∧ SublinearExponent G ∧
      ∀ F : CNF, width3 F →
        HaltsWithin (program w) (encodeCNF F) (encodeAnswer (cnfCount F))
          (w.resources.programTime
            (K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n))
            ((encodeCNF F).length+K*(F.n+(encodeCNF F).length+3)^d*2^(G F.n))) :=
  wordCounter_within_derived_of_typed w wordCounter_exact_subexponential_on_width3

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

#print axioms resources_poly
#print axioms programTime_uniform_le
#print axioms host_within_derived
#print axioms program_within_derived
#print axioms host_within
#print axioms program_within
#print axioms wordCounter_within_derived
#print axioms wordCounter_accepts
end GIR.Complexity.ConstructiveHost
