import OAI.Algorithms.SubexponentialSAT.StructuredCalls
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-! The shared finite iteration proof does not depend on any GIR traversal,
polynomial representation, or particular producer ports. -/
namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls

/-- A finite, ordered walk of any deterministic guarded cursor. The
same constructors, concatenation and elimination rule serve both DFS
controllers; their different traversal orders are proved separately. -/
inductive FiniteCursorWalk {α : Sort*} (step : α → α) (running : α → Bool) :
    Nat → α → α → Prop
  | nil (c) : FiniteCursorWalk step running 0 c c
  | cons {n c d} : running c = true → FiniteCursorWalk step running n (step c) d →
      FiniteCursorWalk step running (n+1) c d

theorem FiniteCursorWalk.trans {α : Sort*} {step : α → α} {running : α → Bool}
    {n m : Nat} {a b c : α}
    (h : FiniteCursorWalk step running n a b)
    (k : FiniteCursorWalk step running m b c) :
    FiniteCursorWalk step running (n+m) a c := by
  induction h with
  | nil => simpa using k
  | @cons n a b hg ht ih =>
    simpa only [Nat.succ_add] using FiniteCursorWalk.cons hg (ih k)

theorem FiniteCursorWalk.inductFrom {α : Sort*} {step : α → α} {running : α → Bool}
    {n : Nat} {a b : α} (h : FiniteCursorWalk step running n a b)
    (P : Nat → α → Prop) (h0 : P 0 b)
    (hs : ∀ k c, running c = true → P k (step c) → P (k+1) c) : P n a := by
  induction h with
  | nil => exact h0
  | cons hg _ ih => exact hs _ _ hg (ih h0)

/-- Single finite composition induction. Body and loop certificates may
carry time alone, or time together with a prefix-space invariant. The
only semantic loop rules used here are supplied by finish and prepend. -/
theorem measuredWalkCertificate {α : Sort*} {r s : Nat}
    (step : α → α) (running : α → Bool) (budget : Nat → α → Nat)
    (R : α → State r s → Prop)
    (Body Loop : Nat → State r s → State r s → Prop)
    (advance : ∀ k c d, running c = true → R c d →
      ∃ t next, t + budget k (step c) + 1 ≤ budget (k+1) c ∧
        Body t d next ∧ R (step c) next)
    (n : Nat) (a b : α) (d : State r s)
    (walk : FiniteCursorWalk step running n a b)
    (finish : ∀ e, R b e → Loop 1 e e)
    (prepend : ∀ c e u m v next, running c = true → R c e →
      Body u e m → Loop v m next → Loop (u+v+1) e next)
    (baseBudget : 1 ≤ budget 0 b) (initial : R a d) :
    ∃ t next, t ≤ budget n a ∧ Loop t d next ∧ R b next := by
  apply walk.inductFrom (fun k c => ∀ d, R c d → ∃ t next,
      t ≤ budget k c ∧ Loop t d next ∧ R b next) _ _ d initial
  · intro e he
    exact ⟨1,e,baseBudget,finish e he,he⟩
  · intro k c hc ih e he
    obtain ⟨u,m,hu,hm,hr⟩ := advance k c e hc he
    obtain ⟨v,next,hv,hn,hfinal⟩ := ih m hr
    exact ⟨u+v+1,next,by omega,prepend c e u m v next hc he hm hn,hfinal⟩

/-- Time-only specialization. The callback pays for the actual body and
guard from a residual budget, with the final false guard charged once. -/
theorem measuredWalkBudget {α : Sort*} {r s : Nat}
    (step : α → α) (running : α → Bool)
    (test : Fin r) (body : Cmd r s) (budget : Nat → α → Nat)
    (R : α → State r s → Prop)
    (guard : ∀ c d, R c d → d.regs test = running c)
    (advance : ∀ k c d, running c = true → R c d →
      ∃ t next, t + budget k (step c) + 1 ≤ budget (k+1) c ∧
        Eval body t d next ∧ R (step c) next)
    (n : Nat) (a b : α) (d : State r s)
    (walk : FiniteCursorWalk step running n a b)
    (stop : running b = false) (baseBudget : 1 ≤ budget 0 b)
    (initial : R a d) :
    ∃ t next, t ≤ budget n a ∧ Eval (.while test body) t d next ∧ R b next :=
  measuredWalkCertificate step running budget R (Eval body) (Eval (.while test body))
    advance n a b d walk
    (fun e he => .while_false ((guard b e he).trans stop))
    (fun c e _ _ _ _ hc he hb hw => .while_true ((guard c e he).trans hc) hb hw)
    baseBudget initial

/-- Constant body cost is the existing special case of the budget theorem. -/
theorem measuredWalk {α : Sort*} {r s : Nat}
    (step : α → α) (running : α → Bool)
    (test : Fin r) (body : Cmd r s) (bound : Nat)
    (R : α → State r s → Prop)
    (guard : ∀ c d, R c d → d.regs test = running c)
    (advance : ∀ c d, running c = true → R c d →
      ∃ t next, t ≤ bound ∧ Eval body t d next ∧ R (step c) next)
    (n : Nat) (a b : α) (d : State r s)
    (walk : FiniteCursorWalk step running n a b)
    (stop : running b = false) (initial : R a d) :
    ∃ t next, t ≤ n*(bound+1)+1 ∧ Eval (.while test body) t d next ∧ R b next := by
  apply measuredWalkBudget step running test body (fun k _ => k*(bound+1)+1)
    R guard _ n a b d walk stop (by simp) initial
  intro k c e hc he
  obtain ⟨u,m,hu,hm,hr⟩ := advance c e hc he
  refine ⟨u,m,?_,hm,hr⟩
  rw [Nat.succ_mul]
  omega


/-- The ordered tail cursor has one finite walk, shared by time-only and
peak-space list specializations. -/
theorem listCursorWalk {α : Type u} (xs : List α) :
    FiniteCursorWalk List.tail (fun ys => !ys.isEmpty) xs.length xs [] := by
  induction xs with
  | nil => exact .nil []
  | cons x xs ih => exact .cons rfl ih

/-- Common specialization for an ordered, non-short-circuiting list scan.
The list is a mathematical cursor, not an executable allocation. -/
theorem measuredList {α : Type*} {r s : Nat}
    (test : Fin r) (body : Cmd r s) (budget : List α → Nat)
    (R : List α → State r s → Prop)
    (guard : ∀ xs d, R xs d → d.regs test = !xs.isEmpty)
    (advance : ∀ x xs d, R (x::xs) d →
      ∃ t next, t + budget xs + 1 ≤ budget (x::xs) ∧
        Eval body t d next ∧ R xs next)
    (baseBudget : 1 ≤ budget []) (xs : List α) (d : State r s)
    (initial : R xs d) :
    ∃ t next, t ≤ budget xs ∧ Eval (.while test body) t d next ∧ R [] next := by
  refine measuredWalkBudget List.tail (fun ys => !ys.isEmpty) test body
    (fun _ ys => budget ys) R guard ?_ xs.length xs [] d (listCursorWalk xs) rfl baseBudget initial
  intro k ys e hrun hR
  cases ys with
  | nil => simp at hrun
  | cons y ys => exact advance y ys e hR

/-- The residual fold invariant is independent of the physical cursor
representation. The callback supplies admission and the one-step
observation; no algebraic assumptions on the fold are needed. -/
def FoldInvariant (admitted : List α → σ → Prop) (observe : σ → β)
    (update : β → α → β) (target : β) (xs : List α) (a : σ) : Prop :=
  admitted xs a ∧ xs.foldl update (observe a) = target

theorem FoldInvariant.advance (admitted : List α → σ → Prop) (observe : σ → β)
    (update : β → α → β) (target : β) (x : α) (xs : List α) (a next : σ)
    (h : FoldInvariant admitted observe update target (x::xs) a)
    (hnext : admitted xs next) (hvalue : observe next = update (observe a) x) :
    FoldInvariant admitted observe update target xs next := by
  refine ⟨hnext,?_⟩
  change xs.foldl update (observe next) = target
  rw [hvalue]
  exact h.2

/-- Measured ordered fold of actual loop-body executions. The cost is
the residual allowance; the fold itself is proof-side only. -/
theorem measuredListFold {α β : Type*} {r s : Nat}
    (test : Fin r) (body : Cmd r s) (budget : List α → Nat)
    (admitted : List α → State r s → Prop) (observe : State r s → β)
    (update : β → α → β)
    (guard : ∀ xs d, admitted xs d → d.regs test = !xs.isEmpty)
    (advance : ∀ x xs d, admitted (x::xs) d →
      ∃ t next, t + budget xs + 1 ≤ budget (x::xs) ∧
        Eval body t d next ∧ admitted xs next ∧
        observe next = update (observe d) x)
    (baseBudget : 1 ≤ budget []) (xs : List α) (d : State r s)
    (initial : admitted xs d) :
    ∃ t next, t ≤ budget xs ∧ Eval (.while test body) t d next ∧
      admitted [] next ∧ observe next = xs.foldl update (observe d) := by
  let target := xs.foldl update (observe d)
  let R := FoldInvariant admitted observe update target
  have hstep : ∀ x ys a, R (x::ys) a →
      ∃ t next, t + budget ys + 1 ≤ budget (x::ys) ∧
        Eval body t a next ∧ R ys next := by
    intro x ys a h
    obtain ⟨t,next,ht,he,ha,hv⟩ := advance x ys a h.1
    exact ⟨t,next,ht,he,FoldInvariant.advance admitted observe update target x ys a next h ha hv⟩
  obtain ⟨t,next,ht,he,hfinal⟩ :=
    measuredList test body budget R (fun ys a h => guard ys a h.1)
      hstep baseBudget xs d ⟨initial,rfl⟩
  exact ⟨t,next,ht,he,hfinal.1,hfinal.2⟩

/-- An aligned triple scan recovers every input exactly, not a truncated
prefix. The length equalities are required before any scan is admitted. -/
theorem alignedZip3 {α : Type u} {β : Type v} {γ : Type w}
    (xs : List α) (ys : List β) (zs : List γ)
    (hy : ys.length = xs.length) (hz : zs.length = xs.length) :
    let ts := xs.zip (ys.zip zs)
    ts.map Prod.fst = xs ∧ ts.map (fun t => t.2.1) = ys ∧ ts.map (fun t => t.2.2) = zs := by
  induction xs generalizing ys zs with
  | nil =>
    have hy' : ys = [] := List.length_eq_zero_iff.mp (by simpa using hy)
    have hz' : zs = [] := List.length_eq_zero_iff.mp (by simpa using hz)
    subst ys; subst zs
    exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases zs with
      | nil => simp at hz
      | cons z zs =>
        obtain ⟨h₁,h₂,h₃⟩ := ih ys zs (by simpa using hy) (by simpa using hz)
        exact ⟨congrArg (List.cons x) h₁,congrArg (List.cons y) h₂,congrArg (List.cons z) h₃⟩

theorem foldl_and_all {α : Type u} (p : α → Bool) (xs : List α) (b : Bool) :
    xs.foldl (fun a x => a && p x) b = (b && xs.all p) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons,ih,Bool.and_assoc]

/-- A physical instruction trace in which every visited configuration,
including both endpoints, fits the SAME live stack-bit allowance. -/
inductive SpaceTrace {r s l : Nat} (p : BitProgram.Program r s l) (S : Nat) :
    Nat → BitProgram.Cfg r s l → BitProgram.Cfg r s l → Prop
  | refl (a : BitProgram.Cfg r s l) (ha : BitProgram.dataBits a ≤ S) :
      SpaceTrace p S 0 a a
  | cons {n a b c} (ha : BitProgram.dataBits a ≤ S)
      (hs : BitProgram.step p a = some b) (ht : SpaceTrace p S n b c) :
      SpaceTrace p S (n+1) a c

/-- Forget only the resource annotation, retaining the identical trace. -/
theorem SpaceTrace.trace {r s l : Nat} {p : BitProgram.Program r s l} {S n : Nat}
    {a b : BitProgram.Cfg r s l} (h : SpaceTrace p S n a b) :
    BitProgram.Trace p n a b := by
  induction h with
  | refl a _ => exact .refl a
  | cons _ hs _ ih => exact .cons hs ih

theorem SpaceTrace.end_le {r s l : Nat} {p : BitProgram.Program r s l} {S n : Nat}
    {a b : BitProgram.Cfg r s l} (h : SpaceTrace p S n a b) :
    BitProgram.dataBits b ≤ S := by
  induction h with
  | refl _ hb => exact hb
  | cons _ _ _ ih => exact ih

theorem SpaceTrace.trans {r s l : Nat} {p : BitProgram.Program r s l} {S n m : Nat}
    {a b c : BitProgram.Cfg r s l}
    (h : SpaceTrace p S n a b) (g : SpaceTrace p S m b c) :
    SpaceTrace p S (n+m) a c := by
  induction h with
  | refl _ _ => simpa using g
  | @cons n a b c ha hs ht ih =>
    simpa only [Nat.add_right_comm n 1 m] using SpaceTrace.cons ha hs (ih g)

theorem SpaceTrace.of_trace {r s l : Nat} {p : BitProgram.Program r s l} {S n : Nat}
    {a b : BitProgram.Cfg r s l} (h : BitProgram.Trace p n a b)
    (bound : BitProgram.dataBits a+n ≤ S) : SpaceTrace p S n a b := by
  induction h with
  | refl a => exact .refl a (by omega)
  | cons hs ht ih =>
    have hstep := BitProgram.step_dataBits p hs
    exact .cons (by omega) hs (ih (by omega))

/-- Determinism identifies every actual execution prefix with the
corresponding prefix of the bounded physical trace. -/
theorem SpaceTrace.prefix_le {r s l : Nat} {p : BitProgram.Program r s l} {S n k : Nat}
    {a b c : BitProgram.Cfg r s l} (h : SpaceTrace p S n a b)
    (pre : BitProgram.Trace p k a c) (hk : k ≤ n) :
    BitProgram.dataBits c ≤ S := by
  induction pre generalizing n b with
  | refl a =>
    cases h with
    | refl _ ha => exact ha
    | cons ha _ _ => exact ha
  | @cons k a x c hs ht ih =>
    cases h with
    | refl _ _ => omega
    | @cons n a y b ha hs' ht' =>
      have eq : x = y := Option.some.inj (hs.symm.trans hs')
      subst y
      exact ih ht' (by omega)

/-- The bound concerns actual linked instructions, including instructions
inside calls. Quantifying over a correct link allows nested commands to
compose without charging a fresh full-program allocation. -/
def PeakEval {r s : Nat} (S : Nat) (cmd : Cmd r s) (n : Nat)
    (a b : State r s) : Prop :=
  Eval cmd n a b ∧
    ∀ {l : Nat} (p : BitProgram.Program r s l) (embed : Site cmd → Fin l)
      (exit : Fin l), (∀ q, p.code (embed q) = code cmd embed exit q) →
      SpaceTrace p S n (a.withPC (some (entry cmd embed exit))) (b.withPC (some exit))

/-- Convenient conservative local certificate: the actual body may add
at most one bit per physical instruction. Stronger service-specific
certificates can prove PeakEval directly. -/
theorem PeakEval.of_eval {r s : Nat} {S n : Nat} {cmd : Cmd r s}
    {a b : State r s} (h : Eval cmd n a b)
    (bound : BitProgram.stackBits a.stacks+n ≤ S) : PeakEval S cmd n a b := by
  refine ⟨h,?_⟩
  intro l p embed exit hcode
  apply SpaceTrace.of_trace (eval_trace h p embed exit hcode)
  exact bound

theorem PeakEval.while_false {r s : Nat} {S : Nat} {test : Fin r} {body : Cmd r s}
    {a : State r s} (ht : a.regs test = false)
    (ha : BitProgram.stackBits a.stacks ≤ S) :
    PeakEval S (.while test body) 1 a a := by
  refine ⟨.while_false ht,?_⟩
  intro l p embed exit hcode
  refine .cons ha ?_ (.refl _ ha)
  simp [BitProgram.step, StructuredProgram.State.withPC, entry, hcode none, code,
    BitProgram.execInstr, ht]

theorem PeakEval.while_true {r s : Nat} {S n m : Nat} {test : Fin r} {body : Cmd r s}
    {a b c : State r s} (ht : a.regs test = true)
    (ha : BitProgram.stackBits a.stacks ≤ S)
    (hb : PeakEval S body n a b) (hw : PeakEval S (.while test body) m b c) :
    PeakEval S (.while test body) (n+m+1) a c := by
  refine ⟨.while_true ht hb.1 hw.1,?_⟩
  intro l p embed exit hcode
  apply SpaceTrace.cons ha ?_
    ((hb.2 p (embed ∘ some) (embed none) (fun q => hcode (some q))).trans
      (hw.2 p embed exit hcode))
  simp [BitProgram.step, StructuredProgram.State.withPC, entry, hcode none, code,
    BitProgram.execInstr, ht]

/-- Sequencing preserves a common live-space budget. -/
theorem PeakEval.seq {r s : Nat} {S n m : Nat} {first second : Cmd r s}
    {a b c : State r s} (hf : PeakEval S first n a b)
    (hs : PeakEval S second m b c) : PeakEval S (.seq first second) (n+m) a c := by
  refine ⟨.seq hf.1 hs.1,?_⟩
  intro l p embed exit hcode
  exact (hf.2 p (embed ∘ Sum.inl) (entry second (embed ∘ Sum.inr) exit)
    (fun q => hcode (.inl q))).trans
    (hs.2 p (embed ∘ Sum.inr) exit (fun q => hcode (.inr q)))

theorem PeakEval.ite_true {r s : Nat} {S n : Nat} {test : Fin r} {yes no : Cmd r s}
    {a b : State r s} (ht : a.regs test = true)
    (ha : BitProgram.stackBits a.stacks ≤ S) (he : PeakEval S yes n a b) :
    PeakEval S (.ite test yes no) (n+1) a b := by
  refine ⟨.ite_true ht he.1,?_⟩
  intro l p embed exit hcode
  apply SpaceTrace.cons ha ?_
    (he.2 p (fun q => embed (some (.inl q))) exit (fun q => hcode (some (.inl q))))
  simp [BitProgram.step, StructuredProgram.State.withPC, entry, hcode none, code,
    BitProgram.execInstr, ht]

theorem PeakEval.ite_false {r s : Nat} {S n : Nat} {test : Fin r} {yes no : Cmd r s}
    {a b : State r s} (ht : a.regs test = false)
    (ha : BitProgram.stackBits a.stacks ≤ S) (he : PeakEval S no n a b) :
    PeakEval S (.ite test yes no) (n+1) a b := by
  refine ⟨.ite_false ht he.1,?_⟩
  intro l p embed exit hcode
  apply SpaceTrace.cons ha ?_
    (he.2 p (fun q => embed (some (.inr q))) exit (fun q => hcode (some (.inr q))))
  simp [BitProgram.step, StructuredProgram.State.withPC, entry, hcode none, code,
    BitProgram.execInstr, ht]

theorem SpaceTrace.mono {r s l : Nat} {p : BitProgram.Program r s l} {S T n : Nat}
    {a b : BitProgram.Cfg r s l} (h : SpaceTrace p S n a b) (hle : S ≤ T) :
    SpaceTrace p T n a b := by
  induction h with
  | refl a ha => exact .refl a (ha.trans hle)
  | cons ha hs _ ih => exact .cons (ha.trans hle) hs ih

theorem PeakEval.mono {r s : Nat} {S T n : Nat} {cmd : Cmd r s}
    {a b : State r s} (h : PeakEval S cmd n a b) (hle : S ≤ T) :
    PeakEval T cmd n a b := by
  refine ⟨h.1,?_⟩
  intro l p embed exit hcode
  exact (h.2 p embed exit hcode).mono hle

theorem PeakEval.seq_max {r s : Nat} {S T n m : Nat} {first second : Cmd r s}
    {a b c : State r s} (hf : PeakEval S first n a b)
    (hs : PeakEval T second m b c) :
    PeakEval (max S T) (.seq first second) (n+m) a c :=
  (hf.mono (Nat.le_max_left _ _)).seq (hs.mono (Nat.le_max_right _ _))

/-- Lift a bounded physical trace through the same instruction relocation
used by StructuredCalls. The caller must account for its live frame;
relabeling alone cannot justify a larger-port space bound. -/
theorem SpaceTrace.relocate {r s l R S L : Nat}
    (p : BitProgram.Program r s l) (q : BitProgram.Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L))
    (frame : BitProgram.Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hcode : ProgramLinking.CodeEmbedding p q register stack label returnPc)
    {B T n : Nat} {a b : BitProgram.Cfg r s l}
    (h : SpaceTrace p B n a b)
    (bound : ∀ c : BitProgram.Cfg r s l, BitProgram.dataBits c ≤ B →
      BitProgram.dataBits (ProgramLinking.embedCfg register stack label returnPc frame c) ≤ T) :
    SpaceTrace q T n
      (ProgramLinking.embedCfg register stack label returnPc frame a)
      (ProgramLinking.embedCfg register stack label returnPc frame b) := by
  induction h with
  | refl a ha => exact .refl _ (bound a ha)
  | cons ha hs _ ih =>
    exact .cons (bound _ ha)
      (ProgramLinking.relocate_step p q register stack label returnPc frame hregister hstack hcode hs) ih

/-- A same-port call preserves the callee's measured peak, including its
return instruction. Larger-port calls must additionally charge the frame. -/
theorem PeakEval.call {r s l : Nat} {routine : BitProgram.Program r s l}
    {S n : Nat} {a b : State r s}
    (h : BitProgram.Trace routine n (a.withPC (some routine.entry)) (b.withPC none))
    (hs : SpaceTrace routine S n (a.withPC (some routine.entry)) (b.withPC none)) :
    PeakEval S (.call routine) n a b := by
  refine ⟨.call _ h,?_⟩
  intro L p embed exit hcode
  have hr := hs.relocate routine p id id embed (some exit)
    (a.withPC (some (embed routine.entry))) Function.injective_id Function.injective_id hcode
    (T := S) (fun c hc => by
      simpa [BitProgram.dataBits,ProgramLinking.embedCfg] using hc)
  simpa [ProgramLinking.embedCfg,ProgramLinking.relocatePc,
    StructuredProgram.State.withPC,entry] using hr

/-- Time AND live space through the same finite composition theorem.
Space is a shared maximum, not a sum over the number of iterations. -/
theorem measuredWalkBudgetPeak {α : Sort*} {r s : Nat}
    (step : α → α) (running : α → Bool)
    (test : Fin r) (body : Cmd r s) (budget : Nat → α → Nat) (S : Nat)
    (R : α → State r s → Prop)
    (guard : ∀ c d, R c d → d.regs test = running c)
    (safe : ∀ c d, R c d → BitProgram.stackBits d.stacks ≤ S)
    (advance : ∀ k c d, running c = true → R c d →
      ∃ t next, t + budget k (step c) + 1 ≤ budget (k+1) c ∧
        PeakEval S body t d next ∧ R (step c) next)
    (n : Nat) (a b : α) (d : State r s)
    (walk : FiniteCursorWalk step running n a b)
    (stop : running b = false) (baseBudget : 1 ≤ budget 0 b)
    (initial : R a d) :
    ∃ t next, t ≤ budget n a ∧ PeakEval S (.while test body) t d next ∧ R b next :=
  measuredWalkCertificate step running budget R (PeakEval S body) (PeakEval S (.while test body))
    advance n a b d walk
    (fun e he => PeakEval.while_false ((guard b e he).trans stop) (safe b e he))
    (fun c e _ _ _ _ hc he hb hw =>
      PeakEval.while_true ((guard c e he).trans hc) (safe c e he) hb hw)
    baseBudget initial

/-- Ordered list scan with the same time accounting and one peak
allowance for every actual callback and guard. -/
theorem measuredListPeak {α : Type u} {r s : Nat}
    (test : Fin r) (body : Cmd r s) (budget : List α → Nat) (S : Nat)
    (R : List α → State r s → Prop)
    (guard : ∀ xs d, R xs d → d.regs test = !xs.isEmpty)
    (safe : ∀ xs d, R xs d → BitProgram.stackBits d.stacks ≤ S)
    (advance : ∀ x xs d, R (x::xs) d →
      ∃ t next, t + budget xs + 1 ≤ budget (x::xs) ∧
        PeakEval S body t d next ∧ R xs next)
    (baseBudget : 1 ≤ budget []) (xs : List α) (d : State r s)
    (initial : R xs d) :
    ∃ t next, t ≤ budget xs ∧ PeakEval S (.while test body) t d next ∧ R [] next := by
  refine measuredWalkBudgetPeak List.tail (fun ys => !ys.isEmpty) test body
    (fun _ ys => budget ys) S R guard safe ?_ xs.length xs [] d
    (listCursorWalk xs) rfl baseBudget initial
  intro k ys e hrun hR
  cases ys with
  | nil => simp at hrun
  | cons y ys => exact advance y ys e hR

/-- Preserve the bounded trace itself, including the return/halt
instruction, so a caller can relocate it with explicit frame accounting. -/
theorem PeakEval.compiled_space {r s : Nat} {cmd : Cmd r s} {S n : Nat}
    {a b : State r s} (h : PeakEval S cmd n a b)
    (input output : Fin s) :
    let p := compiled cmd input output
    SpaceTrace p S (n+1) (a.withPC (some p.entry)) (b.withPC none) := by
  dsimp only
  let p := compiled cmd input output
  have tr := h.2 p (siteAddress cmd) (exitAddress cmd) (compiled_site cmd input output)
  have hb := tr.prefix_le (compiled_trace h.1 input output) le_rfl
  have hhalt : SpaceTrace p S 1 (b.withPC (some (exitAddress cmd))) (b.withPC none) := by
    refine .cons hb ?_ (.refl _ hb)
    rw [BitProgram.step]
    simp only [StructuredProgram.State.withPC, Option.map_some]
    rw [compiled_exit]
    rfl
  exact tr.trans hhalt

/-- Link the bounded command to its standalone instruction table and
retain the peak bound through the final physical halt. -/
theorem PeakEval.compiled_halt {r s : Nat} {cmd : Cmd r s} {S n : Nat}
    {a b : State r s} (h : PeakEval S cmd n a b)
    (input output : Fin s) :
    let p := compiled cmd input output
    BitProgram.Trace p (n+1) (a.withPC (some p.entry)) (b.withPC none) ∧
      ∀ k c, k ≤ n+1 → BitProgram.Trace p k (a.withPC (some p.entry)) c →
        BitProgram.dataBits c ≤ S := by
  dsimp only
  have hall := h.compiled_space input output
  exact ⟨compiled_halt_trace h.1 input output, fun k c hk hc => hall.prefix_le hc hk⟩

/-- The endpoint bound avoids re-elaborating a large compiled instruction table. -/
theorem PeakEval.end_le {r s : Nat} {cmd : Cmd r s} {S n : Nat}
    {a b : State r s} (h : PeakEval S cmd n a b) (input output : Fin s) :
    BitProgram.stackBits b.stacks ≤ S :=
  (h.compiled_space input output).end_le

/-- Every prefix of a compiled terminating run has a concrete stack-bit
bound. This is a conservative bound (total elapsed instruction allowance);
it counts the actual intermediate stack states, not only endpoints. -/
theorem eval_halt_prefix_space {r s : Nat} {cmd : Cmd r s} {n T : Nat}
    {a b : State r s} (h : Eval cmd n a b) (ht : n ≤ T)
    (input output : Fin s) :
    let p := compiled cmd input output
    BitProgram.Trace p (n+1) (a.withPC (some p.entry)) (b.withPC none) ∧
      ∀ k c, k ≤ n+1 → BitProgram.Trace p k (a.withPC (some p.entry)) c →
        BitProgram.dataBits c ≤ BitProgram.stackBits a.stacks + T+1 := by
  have hp : PeakEval (BitProgram.stackBits a.stacks + T+1) cmd n a b :=
    PeakEval.of_eval h (by omega)
  exact hp.compiled_halt input output

#print axioms measuredWalkCertificate
#print axioms measuredWalkBudgetPeak
#print axioms measuredListPeak
#print axioms PeakEval.seq_max
#print axioms PeakEval.ite_true
#print axioms PeakEval.ite_false
#print axioms PeakEval.call
#print axioms SpaceTrace.relocate
#print axioms PeakEval.compiled_halt
#print axioms SpaceTrace.prefix_le
#print axioms measuredWalkBudget
#print axioms measuredWalk
#print axioms measuredList
#print axioms eval_halt_prefix_space
end GIR.Complexity.ProducerControl
