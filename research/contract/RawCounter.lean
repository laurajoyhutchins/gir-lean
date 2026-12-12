import ContractInput
import FinalAcceptance
import StepMachines.Prog.Stepped

/-! The raw-input entry point and wider-CNF branch of the acceptance counter.
The sole missing computational argument is the stepped width-three GIR body.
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

-- Only the width-three computation is a parameter. Parsing, branch selection,
-- the wide-input implementation and the state transition routing are fixed.
def counter (body : Stepped Raw Nat) : Stepped Word Nat where
  σ := body.σ ⊕ WideState
  init w := let r := parse w; if narrow r then .inl (body.init r) else .inr (wide.init r)
  step s := s.elim (fun a => .inl (body.step a)) (fun b => .inr (wide.step b))
  out s := s.elim body.out wide.out

theorem narrow_poly : PolyT narrow := by unfold narrow; fun_prop

@[instance_reducible] def counterPoly (body : Stepped Raw Nat) [IsPolyT body] : IsPolyT (counter body) where
  enc := inferInstanceAs (Enc (body.σ ⊕ WideState))
  carried := inferInstanceAs (Carried (body.σ ⊕ WideState))
  init := by
    have hi := IsPolyT.init (M := body)
    have hw := widePoly.init
    have hn := narrow_poly
    have h : PolyT (fun r : Raw => if narrow r then
        (Sum.inl (body.init r) : body.σ ⊕ WideState) else .inr (wide.init r)) := by fun_prop
    exact PolyT.comp (g := parse) h parse_poly
  step := by
    have h := IsPolyT.step (M := body)
    have hw := widePoly.step
    change PolyT (fun s : body.σ ⊕ WideState => s.elim (fun a => (Sum.inl (body.step a) : body.σ ⊕ WideState)) (fun b => .inr (wide.step b)))
    fun_prop
  out := by
    have h := IsPolyT.out (M := body)
    have hw := widePoly.out
    change PolyT (fun s : body.σ ⊕ WideState => s.elim body.out wide.out)
    fun_prop

theorem left_reaches (body : Stepped Raw Nat) {s : body.σ} {T S b : Nat}
    (h : body.Reaches S b s T) : (counter body).Reaches (S+1) b (.inl s) T := by
  induction h with
  | halt ho hs => exact .halt ho (Nat.succ_le_succ hs)
  | step ho hs _ ih => exact .step ho (Nat.succ_le_succ hs) ih

theorem right_reaches (body : Stepped Raw Nat) {s : wide.σ} {T S b : Nat}
    (h : wide.Reaches S b s T) : (counter body).Reaches (S+1) b (.inr s) T := by
  induction h with
  | halt ho hs => exact .halt ho (Nat.succ_le_succ hs)
  | step ho hs _ ih => exact .step ho (Nat.succ_le_succ hs) ih

theorem counter_narrow_runs (body : Stepped Raw Nat) (F : CNF) (hw : width3 F)
    {T S b : Nat} (h : body.Runs (raw F) T S b) :
    (counter body).Runs (encodeCNF F) T (S+1) b := by
  unfold Stepped.Runs
  change (counter body).Reaches (S+1) b (if narrow (parse (encodeCNF F)) then .inl (body.init (parse (encodeCNF F))) else .inr (wide.init (parse (encodeCNF F)))) T
  rw [parse_exact, (narrow_exact F).mpr hw]
  exact left_reaches body h

theorem counter_wide_runs (body : Stepped Raw Nat) (F : CNF) (hw : ¬ width3 F) :
    ∃ T S, (counter body).Runs (encodeCNF F) T S (cnfCount F) := by
  obtain ⟨S,h⟩ := wide_runs F
  have hn : narrow (raw F) = false := by
    cases he : narrow (raw F)
    · rfl
    · exact False.elim (hw ((narrow_exact F).mp he))
  refine ⟨F.n,S+1,?_⟩
  unfold Stepped.Runs
  change (counter body).Reaches (S+1) (cnfCount F) (if narrow (parse (encodeCNF F)) then .inl (body.init (parse (encodeCNF F))) else .inr (wide.init (parse (encodeCNF F)))) F.n
  rw [parse_exact, hn]
  exact right_reaches body h

-- Direct specialization of the acceptance root. The raw-input and
-- wide-input run premises are now discharged by the implementation above.
-- The remaining width-three premise concerns only the actual GIR body;
-- the lowering premise still requires canonical Bool-stack output.
theorem accepts_of_body_runs
    (body : Stepped Raw Nat) (theMachine : Program)
    (K d c : Nat) (f g : Nat → Nat)
    (hf : SublinearExponent f) (hg : SublinearExponent g)
    (bodyRuns : ∀ F : CNF, width3 F →
      ∃ T S : Nat, body.Runs (raw F) T S (cnfCount F) ∧
        T ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(f F.n) ∧
        S ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(g F.n))
    (lower : ∀ (F : CNF) (T S b : Nat),
      (counter body).Runs (encodeCNF F) T S b →
      HaltsWithin theMachine (encodeCNF F) (encodeAnswer b)
        (c*(T+1)*((encodeCNF F).length+S+1)^c)) :
    Accepts theMachine := by
  refine GIR.Complexity.FinalAcceptance.accepts_of_runs
    (counter body) theMachine (K+1) d c c f g hf hg ?_ (counter_wide_runs body) lower
  intro F hw
  obtain ⟨T,S,hRun,hT,hS⟩ := bodyRuns F hw
  let X := F.n+(encodeCNF F).length+3
  have hx : 0 < X := by dsimp [X]; omega
  have hpos : 1 ≤ X^d*2^(g F.n) := Nat.mul_pos (Nat.pow_pos hx) (Nat.two_pow_pos _)
  refine ⟨T,S+1,counter_narrow_runs body F hw hRun,?_,?_⟩
  · exact hT.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  · change S+1 ≤ (K+1)*X^d*2^(g F.n)
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
    change S ≤ K*X^d*2^(g F.n) at hS
    omega

#print axioms evalRaw_eq
#print axioms widePoly
#print axioms counterPoly
#print axioms counter_narrow_runs
#print axioms counter_wide_runs
#print axioms accepts_of_body_runs
end GIR.Complexity.RawCounter
