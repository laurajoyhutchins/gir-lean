import GIR.Complexity.Composition.CompiledStackSpace

/-! Trace-wide resource certificates for the existing TM2 execution.
Unlike an aggregate time-derived space allowance, these certificates compose
by a common bound on live storage at every configuration. -/
namespace GIR.Complexity.PeakRuns
open Groundwork Groundwork.TM Turing
open CompiledStackSpace

/-- The exact run with a predicate on every configuration, including both
endpoints. No change to the transition function or step count. -/
def CheckedRun {C : Type} (f : C → Option C) (ok : C → Prop) :
    C → Nat → C → Prop
  | a, 0, b => a = b ∧ ok a
  | a, n+1, b => ok a ∧ ∃ c, f a = some c ∧ CheckedRun f ok c n b

namespace CheckedRun
variable {C D : Type} {f : C → Option C} {g : D → Option D}
    {ok : C → Prop} {good : D → Prop}

theorem forget : ∀ {a b : C} {n : Nat}, CheckedRun f ok a n b → Run f a n b
  | _, _, 0, h => h.1
  | _, _, _+1, ⟨_,c,hc,h⟩ => ⟨c,hc,forget h⟩

theorem one {a b : C} (h : Run f a 1 b) (ha : ok a) (hb : ok b) :
    CheckedRun f ok a 1 b := by
  obtain ⟨c,hc,he⟩ := h
  change c=b at he
  subst c
  exact ⟨ha,b,hc,rfl,hb⟩

theorem trans : ∀ {a b c : C} {n m : Nat},
    CheckedRun f ok a n b → CheckedRun f ok b m c →
      CheckedRun f ok a (n+m) c
  | _, _, _, 0, _, ⟨e,_⟩, h => by cases e; simpa using h
  | _, _, _, n+1, m, ⟨ha,d,hd,h⟩, h' => by
    rw [Nat.add_right_comm]
    exact ⟨ha,d,hd,trans h h'⟩

theorem map (u : C → D)
    (hs : ∀ a b, f a = some b → g (u a) = some (u b))
    (hp : ∀ a, ok a → good (u a)) :
    ∀ {a b : C} {n : Nat}, CheckedRun f ok a n b → CheckedRun g good (u a) n (u b)
  | _, _, 0, ⟨e,h⟩ => ⟨congrArg u e,hp _ h⟩
  | _, _, _+1, ⟨ha,c,hc,h⟩ => ⟨hp _ ha,u c,hs _ _ hc,map u hs hp h⟩

theorem start {a b : C} {n : Nat} (h : CheckedRun f ok a n b) : ok a := by
  cases n with
  | zero => exact h.2
  | succ _ => exact h.1

/-- Determinism ensures any execution prefix is a prefix of the certified
complete run (provided that it has not passed the certified endpoint). -/
theorem prefix_ok : ∀ {a b c : C} {n m : Nat},
    CheckedRun f ok a n b → Run f a m c → m ≤ n → ok c
  | a, _, c, _, 0, h, e, _ => by
    change a = c at e
    subst c
    exact h.start
  | _, _, _, 0, _+1, _, _, h => by omega
  | _, _, _, _+1, _+1, ⟨_,d,hd,h⟩, ⟨e,he,hr⟩, hn => by
    have hde : d=e := Option.some.inj (hd.symm.trans he)
    subst e
    exact prefix_ok h hr (by omega)

end CheckedRun

section Stack
variable {K Λ Λ' σ : Type} [DecidableEq K] {Γ : K → Type}

def StackOK (B : Nat) (a : TM2.Cfg Γ Λ σ) : Prop :=
  ∀ k, (a.stk k).length ≤ B

def fragPushBudget (P : Frag Γ σ) : Nat :=
  FiniteResources.maximum P.code.count (fun i => pushes (P.m (P.code.equiv.symm i)))

theorem fragment_step_bound (P : Frag Γ σ)
    {a b : TM2.Cfg Γ P.Λ σ} {B : Nat}
    (h : TM2.step P.m a = some b) (ha : StackOK B a) :
    StackOK (B+fragPushBudget P) b := by
  rcases a with ⟨l,v,S⟩
  cases l with
  | none => simp [TM2.step] at h
  | some i =>
    simp only [TM2.step,Option.some.injEq] at h
    rw [← h]
    intro k
    exact (stepAux_stack_bound (P.m i) v S B ha k).trans
      (Nat.add_le_add_left (by
        simpa only [Equiv.symm_apply_apply] using
          FiniteResources.le_maximum (fun j => pushes (P.m (P.code.equiv.symm j))) (P.code.equiv i)) _)

/-- A single short phase may be bounded by its time allowance. This bound
will be restarted at each loop round rather than accumulated globally. -/
theorem checked_of_run (P : Frag Γ σ) :
    ∀ {a b : TM2.Cfg Γ P.Λ σ} {t A B : Nat},
      Run (TM2.step P.m) a t b → StackOK A a →
      A+t*fragPushBudget P ≤ B →
      CheckedRun (TM2.step P.m) (StackOK B) a t b
  | _, _, 0, _, _, h, ha, hb => by
    exact ⟨h,fun k => (ha k).trans (by simpa using hb)⟩
  | _, _, t+1, A, B, ⟨c,hc,h⟩, ha, hb => by
    have he : A+fragPushBudget P+t*fragPushBudget P = A+(t+1)*fragPushBudget P := by
      rw [Nat.add_mul,Nat.one_mul]
      ac_rfl
    exact ⟨fun k => (ha k).trans (by omega),c,hc,
      checked_of_run P h (fragment_step_bound P hc ha) (he.symm ▸ hb)⟩

/-- Label placement preserves stack lengths and every intermediate
configuration predicate. -/
theorem checked_place {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ' → TM2.Stmt Γ Λ' σ}
    (i : Λ → Λ') (e : Option Λ') (hM : ∀ l, M' (i l) = place i e (M l))
    {a b : TM2.Cfg Γ Λ σ} {n B : Nat}
    (h : CheckedRun (TM2.step M) (StackOK B) a n b) :
    CheckedRun (TM2.step M') (StackOK B) (placeCfg i e a) n (placeCfg i e b) := by
  apply CheckedRun.map (placeCfg i e) (f := TM2.step M) (ok := StackOK B) (good := StackOK B) _ _ h
  · intro a b hs
    rcases a with ⟨l,v,S⟩
    cases l with
    | none => simp [TM2.step] at hs
    | some l =>
      simp only [TM2.step,Option.some.injEq] at hs
      simp only [placeCfg,Option.elim,Function.comp,TM2.step,hM,stepAux_place,hs]
  · exact fun _ h => h

end Stack

section Fragment
variable {K : Type} [DecidableEq K] {Γ : K → Type} {τ : Type}

def WithinPeak (P : Frag Γ (Option τ)) (S : ∀ k, List (Γ k)) (t B : Nat)
    (S' : ∀ k, List (Γ k)) : Prop :=
  ∃ n ≤ t, CheckedRun (TM2.step P.m) (StackOK B)
    ⟨some P.entry,none,S⟩ n ⟨none,none,S'⟩

theorem WithinPeak.ofWithin {P : Frag Γ (Option τ)} {S S' : ∀ k, List (Γ k)}
    {t A B : Nat} (h : P.Within S t S') (ha : ∀ k, (S k).length ≤ A)
    (hb : A+t*fragPushBudget P ≤ B) : WithinPeak P S t B S' := by
  obtain ⟨n,hn,hr⟩ := h
  exact ⟨n,hn,checked_of_run P hr ha
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _).trans hb)⟩

theorem WithinPeak.seq {P Q : Frag Γ (Option τ)} {S S' S'' : ∀ k, List (Γ k)}
    {t u B : Nat} (h : WithinPeak P S t B S') (h' : WithinPeak Q S' u B S'') :
    WithinPeak (P.seq Q) S (t+u) B S'' := by
  obtain ⟨n,hn,hr⟩ := h
  obtain ⟨m,hm,hs⟩ := h'
  exact ⟨n+m,Nat.add_le_add hn hm,
    (checked_place Sum.inl (some (.inr Q.entry)) (M' := (P.seq Q).m)
      (fun _ => rfl) hr).trans
    (checked_place Sum.inr none (M' := (P.seq Q).m) (fun _ => rfl) hs)⟩

theorem WithinPeak.mono {P : Frag Γ (Option τ)} {S S' : ∀ k, List (Γ k)}
    {t u B : Nat} (h : WithinPeak P S t B S') (ht : t ≤ u) :
    WithinPeak P S u B S' := by
  obtain ⟨n,hn,hr⟩ := h
  exact ⟨n,hn.trans ht,hr⟩

/-- Widen only the storage allowance; no additional time is charged. -/
theorem WithinPeak.weakenSpace {P : Frag Γ (Option τ)} {S S' : ∀ k, List (Γ k)}
    {t B C : Nat} (h : WithinPeak P S t B S') (hB : B ≤ C) :
    WithinPeak P S t C S' := by
  obtain ⟨n,hn,hr⟩ := h
  exact ⟨n,hn,CheckedRun.map id (fun _ _ h => h)
    (fun _ h k => (h k).trans hB) hr⟩

theorem loop_exit {q : TM2.Stmt Γ Unit (Option τ)} {P : Frag Γ (Option τ)}
    {S S' : ∀ k, List (Γ k)} {B : Nat}
    (h : TM2.stepAux q none S = ⟨none,none,S'⟩)
    (ha : ∀ k, (S k).length ≤ B) (hb : ∀ k, (S' k).length ≤ B) :
    WithinPeak (Frag.loop q P) S 1 B S' :=
  ⟨1,le_rfl,CheckedRun.one (Frag.loop_runs_exit h) ha hb⟩

theorem loop_iter {q : TM2.Stmt Γ Unit (Option τ)} {P : Frag Γ (Option τ)}
    {S S₁ S₂ S' : ∀ k, List (Γ k)} {t u B : Nat}
    (h : TM2.stepAux q none S = ⟨some (),none,S₁⟩)
    (ha : ∀ k, (S k).length ≤ B) (hb : ∀ k, (S₁ k).length ≤ B)
    (hP : WithinPeak P S₁ t B S₂) (hL : WithinPeak (Frag.loop q P) S₂ u B S') :
    WithinPeak (Frag.loop q P) S (1+t+u) B S' := by
  obtain ⟨n,hn,hr⟩ := hP
  obtain ⟨m,hm,hs⟩ := hL
  have hhead : CheckedRun (TM2.step (Frag.loop q P).m) (StackOK B)
      ⟨some (.inl ()),none,S⟩ 1 ⟨some (.inr P.entry),none,S₁⟩ :=
    CheckedRun.one (run_head (M' := (Frag.loop q P).m) (l' := Sum.inl ())
      (fun _ => Sum.inr P.entry) none rfl h) ha hb
  exact ⟨1+n+m,by omega,
    (hhead.trans (checked_place Sum.inr (some (.inl ())) (M' := (Frag.loop q P).m)
      (fun _ => rfl) hr)).trans hs⟩

end Fragment

#print axioms CheckedRun.prefix_ok
#print axioms checked_of_run
#print axioms loop_iter
end GIR.Complexity.PeakRuns
