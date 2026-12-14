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

private theorem marker_length {β : Type} (M : Stepped Word β) (s : M.σ) :
    len ((terminalMarker M).out s) ≤ 5 := by
  cases h : M.out s with
  | none => simp [terminalMarker,h,len_none]
  | some b => simp [terminalMarker,h,len_some,len_bool]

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
    rw [hnone]
    refine ⟨s',hs',hout,?_⟩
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

#print axioms terminalLoop_peak
end GIR.Complexity.HostRoundSpace
