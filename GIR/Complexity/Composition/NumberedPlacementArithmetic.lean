import GIR.Complexity.Geography.PolyTPlacementArithmetic
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Composition.NumberedRetrievalCoefficient

/-! Data-valued ports of the existing certified operations. Original algorithm and resource proofs are retained. -/
namespace GIR.Complexity.PolyTPlacementArithmetic
open Groundwork GIR.Geography GIR.RobustRetrieval
open PolyTRetrievalCoefficient
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def binomFromWidth_numbered : NumberedPolyTWitness binomFromWidth := by
  let cutoff : BinomInput → Nat := fun p => min p.2 (p.1.length+1)
  let hu : UnaryWitness cutoff := NumberedPolyTWitness.unary_of_le
    (NumberedPolyTWitness.unary_add (NumberedPolyTWitness.unary_of_length (NumberedPolyTWitness.id'.fst : NumberedPolyTWitness (fun p : BinomInput => p.1))) (NumberedPolyTWitness.unary_const 1))
    (by unfold cutoff; numbered_fun) (fun p => Nat.min_le_right _ _)
  let hr : NumberedPolyTWitness (fun p : BinomInput => List.range (cutoff p)) := NumberedPolyTWitness.range hu
  let hstep : NumberedPolyTWitness (fun p : BinomInput × (Nat × Nat) × Nat => statsStep p.1.1.length p.2.1 p.2.2) := by
    let h : NumberedPolyTWitness (fun p : Nat × (Nat × Nat) × Nat => statsStep p.1 p.2.1 p.2.2) := by
      unfold statsStep; numbered_fun
    exact NumberedPolyTWitness.comp (g := fun p : BinomInput × (Nat × Nat) × Nat => (p.1.1.length,p.2)) h (by numbered_fun)
  let hf : NumberedPolyTWitness (fun p : BinomInput =>
      (List.range (cutoff p)).foldl (statsStep p.1.length) (1,1)) := by
    refine NumberedPolyTWitness.foldlBound hr (NumberedPolyTWitness.const (1,1)) hstep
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
  exact (NumberedPolyTWitness.fst hf).congr fun p => by
    unfold binomFromWidth cutoff
    rw [statsFold_eq,stats_correct,statsRun_correct]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def unrankStep_numbered : NumberedPolyTWitness unrankStep := by
  let hz : NumberedPolyTWitness (fun s : UnrankState => binomFromWidth (s.1.tail,s.2.1)) :=
    NumberedPolyTWitness.comp (g := fun s : UnrankState => (s.1.tail,s.2.1)) binomFromWidth_numbered (by numbered_fun)
  let ht : NumberedPolyTWitness (fun s : UnrankState => decide (s.2.2.1 < binomFromWidth (s.1.tail,s.2.1))) :=
    NumberedPolyTWitness.decide_lt (by numbered_fun) hz
  let hy : NumberedPolyTWitness (fun s : UnrankState => (s.1.tail,s.2.1,s.2.2.1,false :: s.2.2.2)) := by numbered_fun
  let hn : NumberedPolyTWitness (fun s : UnrankState => (s.1.tail,s.2.1-1,s.2.2.1-binomFromWidth (s.1.tail,s.2.1),true :: s.2.2.2)) :=
    NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk (by numbered_fun)
      (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.sub (by numbered_fun) hz) (by numbered_fun)))
  exact (NumberedPolyTWitness.cond' ht hy hn).congr (fun s => by unfold unrankStep; dsimp only; split <;> simp_all)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def unrankFromWidth_numbered : NumberedPolyTWitness unrankFromWidth := by
  let h : NumberedPolyTWitness (fun p : UnrankInput =>
      p.1.foldl (fun s (_ : Unit) => unrankStep s) (p.1,p.2.1,p.2.2,[])) := by
    exact NumberedPolyTWitness.foldlAddBound (g := fun (_ : UnrankInput) s (_ : Unit) => unrankStep s)
      (by numbered_fun) (by numbered_fun)
      (NumberedPolyTWitness.comp (g := fun q : UnrankInput × UnrankState × Unit => q.2.1) unrankStep_numbered (by numbered_fun))
      ⟨fun _ => 3, PBWitness.const 3, fun _ s _ _ => unrankStep_len s⟩
  exact NumberedPolyTWitness.reverse h.snd.snd.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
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
def digitsFromWidth_numbered : NumberedPolyTWitness (fun p : DigitsInput => digits p.1 p.2.1.length p.2.2) := by
  let hr : NumberedPolyTWitness (fun p : DigitsInput => List.range p.2.1.length) :=
    NumberedPolyTWitness.range (NumberedPolyTWitness.unary_of_length NumberedPolyTWitness.id'.snd.fst)
  let hstep : NumberedPolyTWitness (fun p : DigitsInput × Nat => (p.1.2.2 / p.1.1^p.2) % p.1.1) :=
    NumberedPolyTWitness.mod (NumberedPolyTWitness.div_pow (by numbered_fun) (by numbered_fun) NumberedPolyTWitness.id'.snd) (by numbered_fun)
  exact (NumberedPolyTWitness.map (f := fun (p : DigitsInput) a => (p.2.2 / p.1^a) % p.1) hstep hr).congr
    (fun p => (digits_range p.1 p.2.1.length p.2.2).symm)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def vertexColorFromWidth_numbered :
    NumberedPolyTWitness (fun p : DigitsInput => vertexColor p.1 p.2.1.length p.2.2) := by
  let hp : NumberedPolyTWitness (fun p : DigitsInput => p.1 ^ p.2.1.length) :=
    NumberedPolyTWitness.pow_unary NumberedPolyTWitness.id'.fst (NumberedPolyTWitness.unary_of_length NumberedPolyTWitness.id'.snd.fst)
  let hm : NumberedPolyTWitness (fun p : DigitsInput => p.2.2 % p.1^p.2.1.length) :=
    NumberedPolyTWitness.mod (by numbered_fun) hp
  exact NumberedPolyTWitness.comp (g := fun p : DigitsInput => (p.1,p.2.1,p.2.2 % p.1^p.2.1.length))
    digitsFromWidth_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd.fst hm))

end GIR.Complexity.PolyTPlacementArithmetic
