import GIR.Complexity.Composition.NumberedContractFrontend
import ToTuring.Poly.IsPoly

/-! Data-valued forms of the existing stepped-machine compiler combinators.
Use the same state types and original transition functions. -/
namespace Groundwork.NumberedStepped
open NumberedPolyTWitness Stepped
variable {α β γ τ : Type} [Enc α] [Enc β] [Enc γ] [Enc τ]

def ofFun [HasSize α] [HasSize β] [Carried α] [Carried β]
    {f : α → β} (w : NumberedPolyTWitness f) : NumberedStepped (Stepped.ofFun f) where
  enc := inferInstanceAs (Enc (α ⊕ β))
  carried := inferInstanceAs (Carried (α ⊕ β))
  init := inl' id'
  step := (sumCore (inr' w) (inr' id')).congr (fun s => by cases s <;> rfl)
  out := (sumCore (const none) (some' id')).congr (fun s => by cases s <;> rfl)

def mapIn {M : Stepped β γ} (w : NumberedStepped M)
    {f : α → β} (wf : NumberedPolyTWitness f) : NumberedStepped (Stepped.mapIn f M) := by
  letI : Enc M.σ := w.enc
  refine {
    enc := w.enc
    carried := w.carried
    init := ?_
    step := w.step
    out := w.out }
  change NumberedPolyTWitness (fun a : α => M.init (f a))
  exact comp (g := f) w.init wf

def foldWhile [HasSize τ] [HasSize γ] [Carried τ] [Carried γ]
    {start : α → Option τ} {nxt : τ → Option τ} {M : Stepped τ β}
    {g : γ → τ → β → γ} {c₀ : α → γ}
    (w : NumberedStepped M) (hs : NumberedPolyTWitness start)
    (hn : NumberedPolyTWitness nxt)
    (hg : NumberedPolyTWitness fun p : γ × τ × β => g p.1 p.2.1 p.2.2)
    (hc : NumberedPolyTWitness c₀) :
    NumberedStepped (Stepped.foldWhile start nxt M g c₀) := by
  letI : Enc M.σ := w.enc
  letI : Carried M.σ := w.carried
  let go : NumberedPolyTWitness (fun p : γ × Option τ => foldGo M p.1 p.2) :=
    (optionElim (f := fun (p : γ × Option τ) x => (Sum.inl (x,p.1,M.init x) : (τ × γ × M.σ) ⊕ γ)) (snd id') (inr' (fst id'))
      (inl' (prodMk (snd id') (prodMk (fst (fst id')) (comp (g := fun p : (γ × Option τ) × τ => p.2) w.init (snd id')))))).congr
      (fun p => by rcases p with ⟨c, _ | x⟩ <;> rfl)
  refine {
    enc := inferInstanceAs (Enc ((τ × γ × M.σ) ⊕ γ))
    carried := inferInstanceAs (Carried ((τ × γ × M.σ) ⊕ γ))
    init := ?_
    step := ?_
    out := ?_ }
  · change NumberedPolyTWitness (fun a : α => foldGo M (c₀ a) (start a))
    exact comp (g := fun a : α => (c₀ a, start a)) go (prodMk hc hs)
  · change NumberedPolyTWitness (fun s : (τ × γ × M.σ) ⊕ γ =>
      match s with
      | .inl p => match M.out p.2.2 with
        | some b => foldGo M (g p.2.1 p.1 b) (nxt p.1)
        | none => .inl (p.1, p.2.1, M.step p.2.2)
      | .inr c => .inr c)
    let next : NumberedPolyTWitness (fun q : (τ × γ × M.σ) × β =>
        foldGo M (g q.1.2.1 q.1.1 q.2) (nxt q.1.1)) :=
      comp go (prodMk (comp hg (prodMk (fst (snd (fst id')))
        (prodMk (fst (fst id')) (snd id')))) (comp hn (fst (fst id'))))
    let left : NumberedPolyTWitness (fun p : τ × γ × M.σ =>
        (M.out p.2.2).elim
          (.inl (p.1, p.2.1, M.step p.2.2) : (τ × γ × M.σ) ⊕ γ)
          (fun b => foldGo M (g p.2.1 p.1 b) (nxt p.1))) :=
      optionElim (comp w.out (snd (snd id')))
        (inl' (prodMk (fst id') (prodMk (fst (snd id')) (comp w.step (snd (snd id')))))) next
    exact (sumCore left (inr' id')).congr (fun s => by
      rcases s with p | c
      · simp only [Sum.elim_inl]
        cases M.out p.2.2 <;> rfl
      · rfl)
  · change NumberedPolyTWitness (fun s : (τ × γ × M.σ) ⊕ γ =>
      match s with | .inl _ => none | .inr c => some c)
    exact (sumCore (const none) (some' id')).congr (fun s => by cases s <;> rfl)

end Groundwork.NumberedStepped

namespace GIR.Complexity.PolyTDFS
open Groundwork GIR.CNF PolyTScheduledWidth PolyTSparsificationSyntax NumberedPolyTWitness

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def fromFrontier_numbered : NumberedPolyTWitness fromFrontier := by
  unfold fromFrontier
  exact optionElim (head? (snd (snd id'))) (const none)
    (some' (prodMk (fst (fst id')) (prodMk (fst (snd (fst id')))
      (prodMk (snd id') (tail (snd (snd (fst id'))))))))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def start_numbered
    (threshold : NumberedPolyTWitness (fun a : Ambient => sparsificationThreshold a.length))
    (norm : NumberedPolyTWitness normalize) : NumberedPolyTWitness start :=
  some' (prodMk (fst id') (prodMk (comp (g := fun x : Input => x.1) threshold (fst id'))
    (prodMk (comp norm (snd id')) (const []))))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def choice_numbered (priorityW : NumberedPolyTWitness priority) :
    NumberedPolyTWitness choice :=
  comp (g := fun x : Visit => (x.2.2.1,x.2.1)) priorityW (prodMk (fst (snd (snd id'))) (fst (snd id')))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def branchFrontier_numbered
    (splitW : NumberedPolyTWitness (fun p : Formula × Candidate => split p.1 p.2.1 p.2.2)) :
    NumberedPolyTWitness branchFrontier := by
  let h := comp (g := fun p : Visit × Candidate => (p.1.2.2.1,p.2)) splitW (prodMk (fst (snd (snd (fst id')))) (snd id'))
  exact prodMk (fst (fst id')) (prodMk (fst (snd (fst id')))
    (cons' (fst h) (cons' (snd h) (snd (snd (snd (fst id')))))))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def next_numbered (choose : NumberedPolyTWitness choice)
    (branch : NumberedPolyTWitness branchFrontier) : NumberedPolyTWitness next :=
  comp (g := fun x : Visit => (choice x).elim (x.1,x.2.1,x.2.2.2) (fun h => branchFrontier (x,h))) fromFrontier_numbered
    (optionElim (f := fun x h => branchFrontier (x,h)) choose
      (prodMk (fst id') (prodMk (fst (snd id')) (snd (snd (snd id'))))) branch)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def visit_numbered (D : Stepped Input Nat) (w : NumberedStepped D)
    (choose : NumberedPolyTWitness choice) : NumberedStepped (visitMachine D) := by
  letI : Enc D.σ := w.enc
  letI : Carried D.σ := w.carried
  refine {
    enc := inferInstanceAs (Enc (Unit ⊕ D.σ))
    carried := inferInstanceAs (Carried (Unit ⊕ D.σ))
    init := ?_
    step := ?_
    out := ?_ }
  · change NumberedPolyTWitness (fun x : Visit =>
      (choice x).elim (.inr (D.init (leafInput x)) : Unit ⊕ D.σ) (fun _ => .inl ()))
    exact optionElim choose
      (inr' (comp (g := leafInput) w.init (prodMk (fst id') (fst (snd (snd id'))))))
      (const (Sum.inl () : Unit ⊕ D.σ))
  · change NumberedPolyTWitness (fun s : Unit ⊕ D.σ =>
      s.elim (fun _ => (.inl () : Unit ⊕ D.σ)) (fun d => .inr (D.step d)))
    exact sumCore (const (Sum.inl () : Unit ⊕ D.σ)) (inr' w.step)
  · change NumberedPolyTWitness (fun s : Unit ⊕ D.σ => s.elim (fun _ => some 0) D.out)
    exact sumCore (const (some 0)) w.out

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def counter_numbered (D : Stepped Input Nat) (w : NumberedStepped D)
    (hs : NumberedPolyTWitness start) (hn : NumberedPolyTWitness next)
    (choose : NumberedPolyTWitness choice) : NumberedStepped (counter D) :=
  NumberedStepped.foldWhile (visit_numbered D w choose) hs hn
    (add (fst id') (snd (snd id'))) (const 0)

end GIR.Complexity.PolyTDFS

namespace GIR.Complexity.PolyTLeafRun
open Groundwork PolyTOccurrenceRun NumberedPolyTWitness

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- The two original leaf phases, with their actual numbered compilers. -/
def leaf_numbered (D : DenseBody) (prep : NumberedStepped Prep)
    (dense : NumberedStepped D)
    (inputW : NumberedPolyTWitness preparationInput)
    (finishW : NumberedPolyTWitness finalize) :
    NumberedStepped (machine D) := by
  letI : Enc Prep.σ := prep.enc
  letI : Carried Prep.σ := prep.carried
  letI : Enc D.σ := dense.enc
  letI : Carried D.σ := dense.carried
  refine {
    enc := inferInstanceAs (Enc (State D))
    carried := inferInstanceAs (Carried (State D))
    init := ?_
    step := ?_
    out := ?_ }
  · exact inl' (prodMk id' (comp prep.init inputW))
  · let left : NumberedPolyTWitness (fun p : Input × Prep.σ =>
        (Prep.out p.2).elim (.inl (p.1, Prep.step p.2) : State D)
          (fun b => .inr (p.1, D.init b))) :=
      optionElim (comp prep.out (snd id'))
        (inl' (prodMk (fst id') (comp prep.step (snd id'))))
        (inr' (prodMk (fst (fst id')) (comp dense.init (snd id'))))
    let right : NumberedPolyTWitness (fun p : Input × D.σ =>
        (.inr (p.1,D.step p.2) : State D)) :=
      inr' (prodMk (fst id') (comp dense.step (snd id')))
    exact sumCore left right
  · let right : NumberedPolyTWitness (fun p : Input × D.σ =>
        (D.out p.2).map (fun c => finalize (p.1,c))) :=
      optionMap (comp finishW (prodMk (fst (fst id')) (snd id'))) (comp dense.out (snd id'))
    exact sumCore (const none) right

end GIR.Complexity.PolyTLeafRun

namespace GIR.Complexity.ConstructiveHost
open Groundwork GIR.Contract.V1 PolyTContractCounter ContractInput RawCounter ContractAnswer

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- The only remaining input is the numbered compiler of the actual
width-three counter. The parser, dispatch, wide path and answer are closed
data-valued certificates, rather than new hypotheses on correctness. -/
def assembleWordCounter (w : NumberedStepped PolyTDFS.sparsifiedCounter) :
    NumberedStepped wordCounter :=
  wordCounterNumbered w wide_numbered entry_numbered parse_numbered narrow_numbered

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def assembleMachine (w : NumberedStepped PolyTDFS.sparsifiedCounter) : Program :=
  program (Witness.ofNumbered ((assembleWordCounter w).mapOut answer_numbered))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem assembleMachine_accepts (w : NumberedStepped PolyTDFS.sparsifiedCounter) :
    Accepts (assembleMachine w) :=
  accepts_numbered_counter (assembleWordCounter w) answer_numbered

end GIR.Complexity.ConstructiveHost
