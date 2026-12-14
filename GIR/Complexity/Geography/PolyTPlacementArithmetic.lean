import GIR.Complexity.Geography.PolyTIncidenceProduction
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Geography.PolyTRetrievalCoefficient

/-! Finite placement arithmetic. The width is carried as a list of unit
values; its construction is charged separately. No rank-sized enumeration
or bit-cost assumption on arbitrary binary exponents is used. -/
namespace GIR.Complexity.PolyTPlacementArithmetic
open Groundwork GIR.Geography GIR.RobustRetrieval
open PolyTRetrievalCoefficient

abbrev BinomInput := List Unit × Nat

def binomFromWidth (p : BinomInput) : Nat :=
  (statsRun p.1.length (min p.2 (p.1.length+1))).1

theorem binomFromWidth_eq (p : BinomInput) :
    binomFromWidth p = (statsRun p.1.length p.2).1 := by
  unfold binomFromWidth
  rw [statsRun_correct,statsRun_correct]
  dsimp only
  by_cases h : p.2 ≤ p.1.length+1
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega),binom_gt _ _ (by omega),binom_gt _ _ (by omega)]

/-- The existing consecutive-binomial fold, with at most width+1 rounds.
Both the retained coefficient and its prefix sum fit the proved bit bound. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def binomFromWidth_numbered : PolyTWitness binomFromWidth := by
  let cutoff : BinomInput → Nat := fun p => min p.2 (p.1.length+1)
  let hu : UnaryWitness cutoff := PolyTWitness.unary_of_le
    (PolyTWitness.unary_add (PolyTWitness.unary_of_length (PolyTWitness.id'.fst : PolyTWitness (fun p : BinomInput => p.1))) (PolyTWitness.unary_const 1))
    (by unfold cutoff; numbered_fun) (fun p => Nat.min_le_right _ _)
  let hr : PolyTWitness (fun p : BinomInput => List.range (cutoff p)) := PolyTWitness.range hu
  let hstep : PolyTWitness (fun p : BinomInput × (Nat × Nat) × Nat => statsStep p.1.1.length p.2.1 p.2.2) := by
    let h : PolyTWitness (fun p : Nat × (Nat × Nat) × Nat => statsStep p.1 p.2.1 p.2.2) := by
      unfold statsStep; numbered_fun
    exact PolyTWitness.comp (g := fun p : BinomInput × (Nat × Nat) × Nat => (p.1.1.length,p.2)) h (by numbered_fun)
  let hf : PolyTWitness (fun p : BinomInput =>
      (List.range (cutoff p)).foldl (statsStep p.1.length) (1,1)) := by
    refine PolyTWitness.foldlBound hr (PolyTWitness.const (1,1)) hstep
      ⟨fun n => 6*n+12, ((PBWitness.const 6).mul PBWitness.id').add (PBWitness.const 12), ?_⟩
    intro p k
    rw [List.take_range,statsFold_eq]
    have hb := statsRun_bounds p.1.length (min k (cutoff p))
    have he : statsRun p.1.length (min k (cutoff p)) = stats p.1.length (min k (cutoff p)) :=
      (statsRun_correct _ _).trans (stats_correct _ _).symm
    rw [he] at hb
    have hs : Nat.size (2^p.1.length) ≤ p.1.length+1 := by
      rw [Nat.size_le,pow_succ]
      have hp := Nat.two_pow_pos p.1.length
      omega
    have h1 := (Nat.size_le_size hb.1).trans hs
    have h2 := (Nat.size_le_size hb.2).trans hs
    have hl : p.1.length ≤ len p := by
      rcases p with ⟨w,j⟩
      rw [len_pair,len_units]
      dsimp only; omega
    rw [← Prod.eta (stats p.1.length (min k (cutoff p))),len_pair,len_nat,len_nat]
    dsimp only
    omega
  exact (PolyTWitness.fst hf).congr fun p => by
    unfold binomFromWidth cutoff
    rw [statsFold_eq,stats_correct,statsRun_correct]

theorem binomFromWidth_poly : PolyT binomFromWidth := binomFromWidth_numbered.toPolyT

abbrev UnrankState := List Unit × Nat × Nat × Mask
abbrev UnrankInput := List Unit × Nat × Nat

def unrankStep (s : UnrankState) : UnrankState :=
  let w := s.1.tail
  let z := binomFromWidth (w,s.2.1)
  if s.2.2.1 < z then (w,s.2.1,s.2.2.1,false :: s.2.2.2)
  else (w,s.2.1-1,s.2.2.1-z,true :: s.2.2.2)

attribute [local fun_prop] binomFromWidth_poly

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def unrankStep_numbered : PolyTWitness unrankStep := by
  let hz : PolyTWitness (fun s : UnrankState => binomFromWidth (s.1.tail,s.2.1)) :=
    PolyTWitness.comp (g := fun s : UnrankState => (s.1.tail,s.2.1)) binomFromWidth_numbered (by numbered_fun)
  let ht : PolyTWitness (fun s : UnrankState => decide (s.2.2.1 < binomFromWidth (s.1.tail,s.2.1))) :=
    PolyTWitness.decide_lt (by numbered_fun) hz
  let hy : PolyTWitness (fun s : UnrankState => (s.1.tail,s.2.1,s.2.2.1,false :: s.2.2.2)) := by numbered_fun
  let hn : PolyTWitness (fun s : UnrankState => (s.1.tail,s.2.1-1,s.2.2.1-binomFromWidth (s.1.tail,s.2.1),true :: s.2.2.2)) :=
    PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk (by numbered_fun)
      (PolyTWitness.prodMk (PolyTWitness.sub (by numbered_fun) hz) (by numbered_fun)))
  exact (PolyTWitness.cond' ht hy hn).congr (fun s => by unfold unrankStep; dsimp only; split <;> simp_all)

theorem unrankStep_poly : PolyT unrankStep := unrankStep_numbered.toPolyT

theorem unrankStep_len (s : UnrankState) : len (unrankStep s) ≤ len s + 3 := by
  rcases s with ⟨w,j,r,acc⟩
  have hw : len w.tail ≤ len w := by cases w <;> simp [len_units]
  have hj := len_nat_mono (Nat.sub_le j 1)
  have hr := len_nat_mono (Nat.sub_le r (binomFromWidth (w.tail,j)))
  unfold unrankStep
  dsimp only
  split <;> simp only [len_pair,len_bools,List.length_cons] <;> omega

def unrankFromWidth (p : UnrankInput) : Mask :=
  (p.1.foldl (fun s (_ : Unit) => unrankStep s) (p.1,p.2.1,p.2.2,[])).2.2.2.reverse

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def unrankFromWidth_numbered : PolyTWitness unrankFromWidth := by
  let h : PolyTWitness (fun p : UnrankInput =>
      p.1.foldl (fun s (_ : Unit) => unrankStep s) (p.1,p.2.1,p.2.2,[])) := by
    exact PolyTWitness.foldlAddBound (g := fun (_ : UnrankInput) s (_ : Unit) => unrankStep s)
      (by numbered_fun) (by numbered_fun)
      (PolyTWitness.comp (g := fun q : UnrankInput × UnrankState × Unit => q.2.1) unrankStep_numbered (by numbered_fun))
      ⟨fun _ => 3, PBWitness.const 3, fun _ s _ _ => unrankStep_len s⟩
  exact PolyTWitness.reverse h.snd.snd.snd

theorem unrankFromWidth_poly : PolyT unrankFromWidth := unrankFromWidth_numbered.toPolyT

private theorem unrankFold_eq (w : List Unit) (j r : Nat) (acc : Mask) :
    (w.foldl (fun s (_ : Unit) => unrankStep s) (w,j,r,acc)).2.2.2 =
      (unrank w.length j r).reverse ++ acc := by
  induction w generalizing j r acc with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldl_cons, List.length_cons, unrank]
    have hs : unrankStep (a::w,j,r,acc) =
        if r < (statsRun w.length j).1 then (w,j,r,false::acc)
        else (w,j-1,r-(statsRun w.length j).1,true::acc) := by
      unfold unrankStep
      simp only [List.tail_cons,binomFromWidth_eq]
    rw [hs]
    by_cases h : r < (statsRun w.length j).1
    · simp only [h,ite_true,List.reverse_cons,ih,List.append_assoc,List.singleton_append]
    · simp only [h,ite_false,List.reverse_cons,ih,List.append_assoc,List.singleton_append]

theorem unrankFromWidth_eq (p : UnrankInput) :
    unrankFromWidth p = unrank p.1.length p.2.1 p.2.2 := by
  unfold unrankFromWidth
  rw [unrankFold_eq,List.append_nil,List.reverse_reverse]

abbrev DigitsInput := Nat × List Unit × Nat

private theorem digits_range (g u j : Nat) :
    digits g u j = (List.range u).map (fun a => (j / g^a) % g) := by
  induction u generalizing j with
  | zero => rfl
  | succ u ih =>
    rw [digits,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [Nat.pow_zero,Nat.div_one]
    congr 1
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_def, Nat.div_div_eq_div_mul, Nat.pow_succ']

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def digitsFromWidth_numbered : PolyTWitness (fun p : DigitsInput => digits p.1 p.2.1.length p.2.2) := by
  let hr : PolyTWitness (fun p : DigitsInput => List.range p.2.1.length) :=
    PolyTWitness.range (PolyTWitness.unary_of_length PolyTWitness.id'.snd.fst)
  let hstep : PolyTWitness (fun p : DigitsInput × Nat => (p.1.2.2 / p.1.1^p.2) % p.1.1) :=
    PolyTWitness.mod (PolyTWitness.div_pow (by numbered_fun) (by numbered_fun) PolyTWitness.id'.snd) (by numbered_fun)
  exact (PolyTWitness.map (f := fun (p : DigitsInput) a => (p.2.2 / p.1^a) % p.1) hstep hr).congr
    (fun p => (digits_range p.1 p.2.1.length p.2.2).symm)

theorem digitsFromWidth_poly : PolyT (fun p : DigitsInput => digits p.1 p.2.1.length p.2.2) := digitsFromWidth_numbered.toPolyT

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def vertexColorFromWidth_numbered :
    PolyTWitness (fun p : DigitsInput => vertexColor p.1 p.2.1.length p.2.2) := by
  let hp : PolyTWitness (fun p : DigitsInput => p.1 ^ p.2.1.length) :=
    PolyTWitness.pow_unary PolyTWitness.id'.fst (PolyTWitness.unary_of_length PolyTWitness.id'.snd.fst)
  let hm : PolyTWitness (fun p : DigitsInput => p.2.2 % p.1^p.2.1.length) :=
    PolyTWitness.mod (by numbered_fun) hp
  exact PolyTWitness.comp (g := fun p : DigitsInput => (p.1,p.2.1,p.2.2 % p.1^p.2.1.length))
    digitsFromWidth_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst (PolyTWitness.prodMk PolyTWitness.id'.snd.fst hm))

theorem vertexColorFromWidth_poly :
    PolyT (fun p : DigitsInput => vertexColor p.1 p.2.1.length p.2.2) := vertexColorFromWidth_numbered.toPolyT

#print axioms digitsFromWidth_poly
#print axioms vertexColorFromWidth_poly
#print axioms binomFromWidth_poly
#print axioms binomFromWidth_eq
#print axioms unrankFromWidth_poly
#print axioms unrankFromWidth_eq
end GIR.Complexity.PolyTPlacementArithmetic
