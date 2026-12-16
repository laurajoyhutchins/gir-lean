import GIR.Complexity.Composition.PeakRuns

/-! One live workspace allowance for every host round. The existing
terminal marker loop restores its stack frame at the end of each round.
The certificate below uses this restoration, not the number of rounds,
to bound peak stack lengths. -/
namespace GIR.Complexity.HostRoundSpace
open Groundwork Groundwork.TM Groundwork.Host Groundwork.Stepped Turing
open GIR.Contract.V1 ConstructiveHost PeakRuns

private theorem frame_bound (W : List Bool) (M : List Sym) (B : Nat)
    (hw : W.length ≤ B) (hm : M.length ≤ B) :
    ∀ k, (withIO W (st M [] [] []) k).length ≤ B := by
  intro k
  rcases k with _ | k
  · exact hw
  · cases k <;> simp [withIO,st,hm]

/-- The input-independent allowance for one transition of the actual
host loop, starting with the current state's encoding on the main stack. -/
def roundTime (tS tO : Nat → Nat) (L : Nat) : Nat :=
  tS L+(3*L+3+tO L)

def roundSpace (Ps Po : Fr) (tS tO : Nat → Nat) (L : Nat) : Nat :=
  L+5+roundTime tS tO L*fragPushBudget (body Ps Po)

/-- Strengthen terminalLoop_within to retain a trace-wide space bound.
The temporary memory of the body is charged once, even for an arbitrarily
long execution of the typed machine. -/
theorem terminalLoop_peak {β : Type} (M : Stepped Word β)
    [Enc M.σ] {Ps Po : Fr} {tS tO : Nat → Nat}
    (hS : ∀ (s : M.σ) (R A B N : List Sym),
      Ps.Within (st (wd s ++ R) A B N) (tS (len s))
        (st (wd (M.step s) ++ R) A B N))
    (hO : ∀ (s : M.σ) (R A B N : List Sym),
      Po.Within (st (wd s ++ R) A B N) (tO (len s))
        (st (wd ((terminalMarker M).out s) ++ R) A B N))
    (mS : Monotone tS) (mO : Monotone tO) {S L : Nat}
    (hL : ∀ s : M.σ, size s ≤ S → len s ≤ L) {b : β}
    {s : M.σ} {t : Nat} (h : M.Reaches S b s t) :
    ∃ s' : M.σ, size s' ≤ S ∧ M.out s' = some b ∧
      WithinPeak (mainLoop Ps Po)
        (withIO [] (st (wd ((terminalMarker M).out s) ++ (wd s ++ [])) [] [] []))
        (t*(1+roundTime tS tO L)+1) (roundSpace Ps Po tS tO L)
        (withIO [true] (st (wd s' ++ []) [] [] [])) := by
  induction h with
  | @halt s t ho hs =>
    refine ⟨s,hs,ho,?_⟩
    have hm : (terminalMarker M).out s = some true := by simp [terminalMarker,ho]
    have hlen := hL s hs
    rw [hm]
    apply WithinPeak.mono (loop_exit (chkQ_some _ _ _ _ _ true) ?_ ?_) (by omega)
    · apply frame_bound
      · simp
      · have hmark : (wd (some true : Option Bool)).length = 5 := rfl
        simp only [List.length_append,List.length_nil,Nat.add_zero,hmark]
        change 5+len s ≤ _
        unfold roundSpace
        omega
    · apply frame_bound
      · unfold roundSpace
        simp
      · simp only [List.append_nil]
        change len s ≤ _
        unfold roundSpace
        omega
  | @step s t ho hs hr ih =>
    obtain ⟨s',hs',hout,hrest⟩ := ih
    have hstep : size (M.step s) ≤ S := by
      cases hr with
      | halt _ hs => exact hs
      | step _ hs _ => exact hs
    have hs0 := hL s hs
    have hs1 := hL (M.step s) hstep
    have htS := mS hs0
    have htO := mO hs1
    have hlook := look_within (M := terminalMarker M) hO (M.step s) [] [] [] []
    have hbody := within_io ((hS s [] [] [] []).seq hlook) []
    have htime : tS (len s)+(3*len (M.step s)+3+tO (len (M.step s))) ≤
        roundTime tS tO L := by unfold roundTime; omega
    have hb : WithinPeak (body Ps Po)
        (withIO [] (st (wd s ++ []) [] [] []))
        (roundTime tS tO L) (roundSpace Ps Po tS tO L)
        (withIO [] (st (wd ((terminalMarker M).out (M.step s)) ++ (wd (M.step s) ++ [])) [] [] [])) := by
      apply WithinPeak.ofWithin (hbody.mono htime) (A := L+5)
      · apply frame_bound
        · simp
        · simp only [List.append_nil]
          change len s ≤ L+5
          omega
      · rfl
    have hnone : (terminalMarker M).out s = none := by simp [terminalMarker,ho]
    refine ⟨s',hs',hout,?_⟩
    rw [hnone]
    have hstart : ∀ k, (withIO [] (st (wd (none : Option Bool) ++ (wd s ++ [])) [] [] []) k).length ≤
        roundSpace Ps Po tS tO L := by
      apply frame_bound
      · simp
      · have hmark : (wd (none : Option Bool)).length = 2 := rfl
        simp only [List.length_append,List.length_nil,Nat.add_zero,hmark]
        change 2+len s ≤ _
        unfold roundSpace
        omega
    have hnext : ∀ k, (withIO [] (st (wd s ++ []) [] [] []) k).length ≤
        roundSpace Ps Po tS tO L := by
      apply frame_bound
      · simp
      · simp only [List.append_nil]
        change len s ≤ _
        unfold roundSpace
        omega
    have hh := loop_iter (chkQ_none _ _ _ _ _) hstart hnext hb hrest
    apply hh.mono
    rw [Nat.succ_mul]
    omega

/-- Sum only the per-phase peak allowances. The loop body contributes
once, not once per iteration. Each local fragment's push allowance is
derived from its own actual statement table. -/
def workspace {M : Stepped Word Word} (w : Witness M) (n : Nat) : Nat := by
  letI : Enc M.σ := w.enc
  let L := 7*(n+2)
  let Pi := w.init.fragment
  let Ps := w.step.fragment
  let Po := w.marker.fragment
  let Pr := w.result.fragment
  let B := w.result.outputBound L
  exact
    (n+(4*n+3)*fragPushBudget prologue) +
    (3*n+2+(w.init.timeBound (3*n+2)+3*L+3+w.marker.timeBound L)*
      fragPushBudget (Pi.seq (look Po)).io) +
    roundSpace Ps Po w.step.timeBound w.marker.timeBound L +
    (L+1+w.result.timeBound L*fragPushBudget Pr.io) +
    (B+1+fragPushBudget ResultHost.clearMarker) +
    (B+(4*B+2)*fragPushBudget WordOutput.output)

/-- Certify the entire existing symbolic host/output fragment, with one
workspace bound depending only on encoded input and typed state size. -/
theorem host_output_peak {M : Stepped Word Word} (w : Witness M)
    (x : Word) (T S : Nat) (b : Word) (hr : M.Runs x T S b) :
    WithinPeak ((host w).seq WordOutput.output)
      (withIO x (st [] [] [] []))
      (w.resources.programTime T (x.length+S)) (workspace w (x.length+S))
      (withIO b (st [] [] [] [])) := by
  let : Enc M.σ := w.enc
  let : Carried M.σ := w.carried
  let Pi := w.init.fragment
  let Ps := w.step.fragment
  let Po := w.marker.fragment
  let Pr := w.result.fragment
  let tI := w.init.timeBound
  let tS := w.step.timeBound
  let tO := w.marker.timeBound
  let tR := w.result.timeBound
  let n := x.length+S
  let L := 7*(n+2)
  let B := w.result.outputBound L
  let W := workspace w n
  have hW : W =
      (n+(4*n+3)*fragPushBudget prologue) +
      (3*n+2+(tI (3*n+2)+3*L+3+tO L)*fragPushBudget (Pi.seq (look Po)).io) +
      roundSpace Ps Po tS tO L +
      (L+1+tR L*fragPushBudget Pr.io) +
      (B+1+fragPushBudget ResultHost.clearMarker) +
      (B+(4*B+2)*fragPushBudget WordOutput.output) := rfl
  have hL : ∀ s : M.σ, size s ≤ S → len s ≤ L := by
    intro s hs
    have h := Carried.le s
    dsimp [L,n]
    omega
  have hi : size (M.init x) ≤ S := by
    cases hr with
    | halt _ hs => exact hs
    | step _ hs _ => exact hs
  have hinit := hL _ hi
  have hx : len x ≤ 3*n+2 := by rw [len_bools]; dsimp [n]; omega
  have hnx : x.length ≤ n := Nat.le_add_right _ _
  have hn4 : 4*x.length+3 ≤ 4*n+3 := by omega
  have h1 : WithinPeak prologue (withIO x (st [] [] [] []))
      (4*n+3) W (withIO [] (st (wd x) [] [] [])) := by
    apply WithinPeak.ofWithin ((prologue_within x).mono hn4) (A := n)
    · exact frame_bound _ _ _ hnx (by simp)
    · rw [hW]
      omega
  have h2r := within_io ((w.init.runsSeparate x [] [] [] []).seq
      (look_within (M := terminalMarker M) w.marker.runsSeparate (M.init x) [] [] [] [])) []
  simp only [List.append_nil] at h2r
  have h2t : tI (len x)+(3*len (M.init x)+3+tO (len (M.init x))) ≤
      tI (3*n+2)+3*L+3+tO L := by
    have ha := resourceMonomial_mono w.init.timeParameters hx
    have hb := resourceMonomial_mono w.marker.timeParameters hinit
    change tI (len x) ≤ tI (3*n+2) at ha
    change tO (len (M.init x)) ≤ tO L at hb
    omega
  have h2 : WithinPeak (Pi.seq (look Po)).io (withIO [] (st (wd x) [] [] []))
      (tI (3*n+2)+3*L+3+tO L) W
      (withIO [] (st (wd ((terminalMarker M).out (M.init x)) ++ wd (M.init x)) [] [] [])) := by
    apply WithinPeak.ofWithin (h2r.mono h2t) (A := 3*n+2)
    · exact frame_bound _ _ _ (by simp) hx
    · rw [hW]
      omega
  obtain ⟨s',hs',hout,hloop⟩ := terminalLoop_peak M w.step.runsSeparate w.marker.runsSeparate
    (resourceMonomial_mono w.step.timeParameters) (resourceMonomial_mono w.marker.timeParameters)
    hL hr
  simp only [List.append_nil] at hloop
  have hloop' := hloop.weakenSpace (show roundSpace Ps Po tS tO L ≤ W by rw [hW]; omega)
  have hfin := hL s' hs'
  have hR := within_io (w.result.runsSeparate s' [] [] [] []) [true]
  rw [hout] at hR
  simp only [List.append_nil] at hR
  have h3 : WithinPeak Pr.io (withIO [true] (st (wd s') [] [] []))
      (tR L) W (withIO [true] (st (wd (some b)) [] [] [])) := by
    apply WithinPeak.ofWithin (hR.mono (resourceMonomial_mono w.result.timeParameters hfin)) (A := L+1)
    · apply frame_bound
      · simp
      · change len s' ≤ L+1
        omega
    · rw [hW]
      omega
  have hb : (wd (some b)).length ≤ B := by
    have h := w.result.lengthSeparate s'
    rw [hout] at h
    exact h.trans (resourceMonomial_mono w.result.outputParameters hfin)
  have h4 : WithinPeak ResultHost.clearMarker (withIO [true] (st (wd (some b)) [] [] []))
      1 W (withIO [] (st (wd (some b)) [] [] [])) := by
    apply WithinPeak.ofWithin (ResultHost.clearMarker_within _) (A := B+1)
    · apply frame_bound
      · simp
      · omega
    · rw [hW]
      simp only [Nat.one_mul]
      omega
  have ho := WordOutput.output_within (wd (some b))
  rw [WordOutput.digits_some] at ho
  have h5 : WithinPeak WordOutput.output (withIO [] (st (wd (some b)) [] [] []))
      (4*B+2) W (withIO b (st [] [] [] [])) := by
    apply WithinPeak.ofWithin (ho.mono (by omega)) (A := B)
    · exact frame_bound _ _ _ (by simp) hb
    · rw [hW]
      omega
  have h := ((((h1.seq h2).seq hloop').seq h3).seq h4).seq h5
  change WithinPeak ((ResultHost.prog Pi Ps Po Pr).seq WordOutput.output) _ _ W _
  apply h.mono
  change _ ≤ (4*n+3+(tI (3*n+2)+(3*L+3+tO L))+1+tR L+1)+
    T*(1+(tS L+(3*L+3+tO L)))+4*B+2
  unfold roundTime
  ring_nf
  omega

section Lower
open BooleanStackLowering ContractMachine

/-- Transport every intermediate configuration through the exact Boolean
lowering and renumbering already used by the executable compiler. -/
theorem checked_numbered (H : Host.FrIO) {lm : Nat} (l : H.Λ ≃ Fin (lm+1))
    {a b : TM2.Cfg Γio H.Λ (Option Sym)} {t B : Nat}
    (h : CheckedRun (TM2.step H.m) (StackOK B) a t b) :
    CheckedRun (TM2.step (numberedConstructive H l).m)
      (StackOK B)
      (cfg portNumbering l stateNumbering (packCfg a)) t
      (cfg portNumbering l stateNumbering (packCfg b)) := by
  apply CheckedRun.map (fun c => cfg portNumbering l stateNumbering (packCfg c))
    (f := TM2.step H.m) (ok := StackOK B) (good := StackOK B) _ _ h
  · intro a b hs
    have h1 := run_lower (Run.one hs)
    have h2 := run_reindex portNumbering l stateNumbering h1
    obtain ⟨c,hc,he⟩ := h2
    change c = _ at he
    subst c
    exact hc
  · intro a ha k
    change (pack a.stk (portNumbering.symm k)).length ≤ B
    rcases portNumbering.symm k with ⟨_ | j, _ | _⟩
    · exact ha none
    · simp [pack]
    · simpa [pack] using ha (some j)
    · simpa [pack] using ha (some j)

/-- End-to-end execution and peak Boolean stack cells, independent of
the number of typed transitions. Includes input and output cells. -/
theorem program_peak {M : Stepped Word Word} (w : Witness M)
    (x : Word) (T S : Nat) (b : Word) (hr : M.Runs x T S b) :
    ∃ t ≤ w.resources.programTime T (x.length+S),
      CheckedRun (TM2.step (program w).m)
        (StackOK (workspace w (x.length+S)))
        (initList (program w).toFinTM2 x) t
        (haltList (program w).toFinTM2 b) := by
  obtain ⟨t,ht,h⟩ := host_output_peak w x T S b hr
  let H := (host w).seq WordOutput.output
  let l := (LabelCode.sum (hostLabels w) LabelCode.output).positive H.entry
  have h' := checked_numbered H l h
  refine ⟨t,ht,?_⟩
  change CheckedRun (TM2.step (numberedWith H portNumbering l stateNumbering).m)
    (StackOK (workspace w (x.length+S)))
    (initList (numberedWith H portNumbering l stateNumbering).toFinTM2 x) t
    (haltList (numberedWith H portNumbering l stateNumbering).toFinTM2 b)
  rw [initial_cfg,halted_cfg]
  exact h'

theorem program_prefix_space {M : Stepped Word Word} (w : Witness M)
    (x : Word) (T S : Nat) (b : Word) (hr : M.Runs x T S b) :
    ∃ t ≤ w.resources.programTime T (x.length+S),
      Run (TM2.step (program w).m) (initList (program w).toFinTM2 x) t
        (haltList (program w).toFinTM2 b) ∧
      ∀ (j : Nat) (c : CompiledStackSpace.Configuration (program w)),
        j ≤ t → Run (TM2.step (program w).m) (initList (program w).toFinTM2 x) j c →
        (∑ k : Fin ((program w).stackMax+1), (c.stk k).length) ≤
          ((program w).stackMax+1)*workspace w (x.length+S) := by
  obtain ⟨t,ht,h⟩ := program_peak w x T S b hr
  refine ⟨t,ht,h.forget,?_⟩
  intro j c hj hc
  have hb := h.prefix_ok hc hj
  calc
    _ ≤ ∑ _k : Fin ((program w).stackMax+1), workspace w (x.length+S) :=
      Finset.sum_le_sum fun k _ => hb k
    _ = _ := by simp

end Lower

/-- Report both conservative whole-run and reusable workspace allowances.
The latter depends only on L and S. -/
def workspaceCells {M : Stepped Word Word} (w : Witness M) (L S : Nat) : Nat :=
  ((program w).stackMax+1)*workspace w (L+S)

def workspaceProfile {M : Stepped Word Word} (w : Witness M) (L T S : Nat) :
    CompiledStackSpace.ComplexityProfile × Nat :=
  (CompiledStackSpace.profile w L T S,workspaceCells w L S)

/-- The polynomial of the reusable workspace, derived from the exact
phase allowances. Each fragment's push budget is a machine constant. -/
def workspacePolynomial {M : Stepped Word Word} (w : Witness M) :
    PBWitness (workspace w) := by
  letI : Enc M.σ := w.enc
  let pL := (PBWitness.const 7).mul (PBWitness.id'.add (PBWitness.const 2))
  let pX := ((PBWitness.const 3).mul PBWitness.id').add (PBWitness.const 2)
  let pI := w.init.timePolynomial.comp pX
  let pS := w.step.timePolynomial.comp pL
  let pO := w.marker.timePolynomial.comp pL
  let pR := w.result.timePolynomial.comp pL
  let pB := w.result.outputPolynomial.comp pL
  let pK := (((PBWitness.const 3).mul pL).add (PBWitness.const 3)).add pO
  let pPro := PBWitness.id'.add
    ((((PBWitness.const 4).mul PBWitness.id').add (PBWitness.const 3)).mul
      (PBWitness.const (fragPushBudget prologue)))
  let pInit := pX.add
    ((((pI.add ((PBWitness.const 3).mul pL)).add (PBWitness.const 3)).add pO).mul
      (PBWitness.const (fragPushBudget (w.init.fragment.seq (look w.marker.fragment)).io)))
  let pLoop := (pL.add (PBWitness.const 5)).add
    ((pS.add pK).mul (PBWitness.const (fragPushBudget (body w.step.fragment w.marker.fragment))))
  let pResult := (pL.add (PBWitness.const 1)).add
    (pR.mul (PBWitness.const (fragPushBudget w.result.fragment.io)))
  let pClear := (pB.add (PBWitness.const 1)).add
    (PBWitness.const (fragPushBudget ResultHost.clearMarker))
  let pOutput := pB.add
    ((((PBWitness.const 4).mul pB).add (PBWitness.const 2)).mul
      (PBWitness.const (fragPushBudget WordOutput.output)))
  exact (((((pPro.add pInit).add pLoop).add pResult).add pClear).add pOutput)

/-- The compiled space allowance in Boolean cells has its own polynomial
coefficient and degree, independent of the number of typed transitions. -/
def workspaceCellsPolynomial {M : Stepped Word Word} (w : Witness M) :
    PBWitness (fun n => ((program w).stackMax+1)*workspace w n) :=
  (PBWitness.const ((program w).stackMax+1)).mul (workspacePolynomial w)

theorem workspaceCells_le {M : Stepped Word Word} (w : Witness M) (L S : Nat) :
    workspaceCells w L S ≤
      (workspaceCellsPolynomial w).scale*(L+S+1)^(workspaceCellsPolynomial w).degree :=
  (workspaceCellsPolynomial w).le_separate (L+S)

/-- Use the same uniform growth lemma as the compiler time bound, with
zero typed steps and zero time exponent. No H term enters this bound. -/
theorem workspaceCells_uniform_le {M : Stepped Word Word} (w : Witness M)
    (K d n L S g : Nat) (hS : S ≤ K*(n+L+3)^d*2^g) :
    workspaceCells w L S ≤
      (workspaceCellsPolynomial w).scale*(K+1)^((workspaceCellsPolynomial w).degree+1)*
        (n+L+3)^((d+1)*((workspaceCellsPolynomial w).degree+1))*
        2^((workspaceCellsPolynomial w).degree*g) := by
  have h := PolyTUniformHost.host_cost_le K d (workspaceCellsPolynomial w).scale
    (workspaceCellsPolynomial w).degree n L 0 S 0 g (Nat.zero_le _) hS
  simp only [Nat.zero_add,Nat.mul_one] at h
  exact (workspaceCells_le w L S).trans h

/-- The normalized bound profile includes the workspace polynomial, in
addition to the time phases. It reports upper bounds, not optimal degrees. -/
def normalizedProfile {M : Stepped Word Word} (w : Witness M) : List (String × Nat × Nat) :=
  w.polynomialProfile ++
    [("compiled_workspace_cells",(workspaceCellsPolynomial w).scale,
      (workspaceCellsPolynomial w).degree)]

#print axioms workspaceCells_uniform_le

#print axioms program_prefix_space

#print axioms host_output_peak
#print axioms terminalLoop_peak
end GIR.Complexity.HostRoundSpace
