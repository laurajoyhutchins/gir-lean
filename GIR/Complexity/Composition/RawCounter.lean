import GIR.Contract.Encoding
import GIR.Complexity.Composition.Acceptance
import StepMachines.Prog.Stepped

/-! The raw-input entry point and wider-CNF branch of the acceptance counter.
The dispatcher is parameterized by the stepped width-three GIR body.
The wider branch expands one assignment coordinate per step; it is never
entered for width-three formulas, and receives no subexponential claim. -/
namespace GIR.Complexity.RawCounter
open Groundwork GIR.Contract.V1 ContractInput

-- Exact evaluation of the actual parsed data, including repeated literals.
def evalRaw (r : Raw) (bits : Word) : Bool :=
  r.2.all fun c => c.any fun l => (bits[l.1]?).getD false == l.2

theorem evalRaw_eq (F : CNF) (bits : Word) : evalRaw (raw F) bits = satisfies F bits := by
  simp [evalRaw,raw,satisfies,List.all_map,List.any_map,Function.comp_def]

def tally (r : Raw) (xs : List Word) : Nat := (xs.filter (evalRaw r)).length

theorem tally_exact (F : CNF) : tally (raw F) (assignments F.n) = cnfCount F := by
  unfold tally cnfCount
  congr 1
  apply congrArg (fun f : Word → Bool => (assignments F.n).filter f)
  funext bits
  exact evalRaw_eq F bits

theorem evalRaw_poly : PolyT (fun p : Raw × Word => evalRaw p.1 p.2) := by
  unfold evalRaw
  fun_prop

theorem tally_poly : PolyT (fun p : Raw × List Word => tally p.1 p.2) := by
  unfold tally
  have h : PolyT (fun p : (Raw × List Word) × Word => evalRaw p.1.1 p.2) :=
    PolyT.comp (g := fun p : (Raw × List Word) × Word => (p.1.1,p.2)) evalRaw_poly (by fun_prop)
  exact PolyT.length (PolyT.filter h (by fun_prop))

abbrev WideState := Raw × Nat × List Word

def expand (xs : List Word) : List Word := xs.flatMap fun x => [false::x,true::x]

def wideInit (r : Raw) : WideState := (r,r.1,[[]])
def wideStep (s : WideState) : WideState := (s.1,s.2.1-1,expand s.2.2)
def wideOut (s : WideState) : Option Nat := if s.2.1 = 0 then some (tally s.1 s.2.2) else none

def wide : Stepped Raw Nat where
  σ := WideState
  init := wideInit
  step := wideStep
  out := wideOut

theorem expand_poly : PolyT expand := by unfold expand; fun_prop

@[instance_reducible] def widePoly : IsPolyT wide where
  enc := inferInstanceAs (Enc WideState)
  carried := inferInstanceAs (Carried WideState)
  init := by change PolyT wideInit; unfold wideInit; fun_prop
  step := by
    change PolyT wideStep
    have h : PolyT (fun s : WideState => expand s.2.2) :=
      PolyT.comp (g := fun s : WideState => s.2.2) expand_poly (by fun_prop)
    unfold wideStep
    fun_prop
  out := by
    change PolyT wideOut
    have h : PolyT (fun s : WideState => tally s.1 s.2.2) :=
      PolyT.comp (g := fun s : WideState => (s.1,s.2.2)) tally_poly (by fun_prop)
    unfold wideOut
    fun_prop

-- The actual expansion loop reaches the assignment enumeration after k steps.
-- Existence of a finite bound follows by reserving the maximum of each
-- concrete state size and the bound for the remainder of the run.
theorem wide_reaches (r : Raw) (k j : Nat) :
    ∃ S, wide.Reaches S (tally r (assignments (j+k))) (r,k,assignments j) k := by
  induction k generalizing j with
  | zero =>
    refine ⟨size ((r,0,assignments j) : WideState), .halt ?_ le_rfl⟩
    rfl
  | succ k ih =>
    obtain ⟨S,h⟩ := ih (j+1)
    have harg : j+1+k = j+(k+1) := by omega
    rw [harg] at h
    let z : WideState := (r,k+1,assignments j)
    have he : wide.step z = (r,k,assignments (j+1)) := by rfl
    have ho : wide.out z = none := by simp [wide,wideOut,z]
    let S' := max (size z) S
    refine ⟨S', .step ho (le_max_left _ _) ?_⟩
    rw [he]
    exact h.mono le_rfl (le_max_right _ _)

theorem wide_runs (F : CNF) : ∃ S, wide.Runs (raw F) F.n S (cnfCount F) := by
  obtain ⟨S,h⟩ := wide_reaches (raw F) F.n 0
  refine ⟨S,?_⟩
  change wide.Reaches S (cnfCount F) (raw F,F.n,assignments 0) F.n
  simpa only [Nat.zero_add,tally_exact] using h

-- The dispatcher uses one shared state routing implementation, with a
-- caller-supplied input preparation for the width-three branch.
def counter {α : Type} (body : Stepped α Nat) (entry : Word → α) : Stepped Word Nat where
  σ := body.σ ⊕ WideState
  init w := if narrow (parse w) then .inl (body.init (entry w)) else .inr (wide.init (parse w))
  step s := s.elim (fun a => .inl (body.step a)) (fun b => .inr (wide.step b))
  out s := s.elim body.out wide.out

theorem narrow_poly : PolyT narrow := by unfold narrow; fun_prop

@[instance_reducible] def counterPoly {α : Type} [Enc α] (body : Stepped α Nat)
    [IsPolyT body] (entry : Word → α) (entry_poly : PolyT entry) : IsPolyT (counter body entry) := by
  letI : IsPolyT wide := widePoly
  letI : Enc (counter body entry).σ := inferInstanceAs (Enc (body.σ ⊕ WideState))
  letI : Carried (counter body entry).σ := inferInstanceAs (Carried (body.σ ⊕ WideState))
  refine { enc := inferInstance, carried := inferInstance, init := ?_, step := ?_, out := ?_ }
  · have hi := PolyT.comp (IsPolyT.init (M := body)) entry_poly
    have hw := PolyT.comp widePoly.init parse_poly
    have hn := PolyT.comp narrow_poly parse_poly
    change PolyT (fun w : Word => if narrow (parse w) then
      (Sum.inl (body.init (entry w)) : body.σ ⊕ WideState) else .inr (wide.init (parse w)))
    exact (PolyT.cond' hn (PolyT.inl' hi) (PolyT.inr' hw)).congr
      (fun w => by cases narrow (parse w) <;> rfl)
  · change PolyT (fun s : body.σ ⊕ WideState => s.elim
      (fun a => (Sum.inl (body.step a) : body.σ ⊕ WideState)) (fun b => .inr (wide.step b)))
    exact PolyT.sumCore (PolyT.inl' (IsPolyT.step (M := body))) (PolyT.inr' widePoly.step)
  · change PolyT (fun s : body.σ ⊕ WideState => s.elim body.out wide.out)
    exact PolyT.sumCore (IsPolyT.out (M := body)) widePoly.out

theorem left_reaches {α : Type} (body : Stepped α Nat) (entry : Word → α)
    {s : body.σ} {T S b : Nat} (h : body.Reaches S b s T) :
    (counter body entry).Reaches (S+1) b (.inl s) T := by
  induction h with
  | halt ho hs => exact .halt ho (Nat.succ_le_succ hs)
  | step ho hs _ ih => exact .step ho (Nat.succ_le_succ hs) ih

theorem right_reaches {α : Type} (body : Stepped α Nat) (entry : Word → α)
    {s : wide.σ} {T S b : Nat} (h : wide.Reaches S b s T) :
    (counter body entry).Reaches (S+1) b (.inr s) T := by
  induction h with
  | halt ho hs => exact .halt ho (Nat.succ_le_succ hs)
  | step ho hs _ ih => exact .step ho (Nat.succ_le_succ hs) ih

#print axioms evalRaw_eq
#print axioms widePoly
#print axioms counterPoly
#print axioms left_reaches
#print axioms right_reaches
end GIR.Complexity.RawCounter
