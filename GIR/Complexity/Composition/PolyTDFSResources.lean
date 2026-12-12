import GIR.Complexity.Composition.PolyTDFSStateBounds

/-! Compose the charged orbit with the actual certified leaf. -/
namespace GIR.Complexity.PolyTDFS
open Groundwork Stepped GIR.CNF PolyTSparsificationSyntax PolyTScheduledWidth
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def visitPolynomial (n : Nat) := ((4+12*(256*(n+3)^2))*n+1)^2

theorem visitPolynomial_poly : PB visitPolynomial := by
  unfold visitPolynomial
  exact PB.pow (PB.add (PB.mul (PB.add (PB.const 4) (PB.mul (PB.const 12) (PB.mul (PB.const 256)
    (PB.pow (PB.add PB.id' (PB.const 3)) 2)))) PB.id') (PB.const 1)) 2

theorem scheduled_nodeCount_le {n : Nat} {f : Formula} {F : TFormula n} {t : BranchTree.Tree}
    (ht : ConcreteDerivation (sparsificationThreshold n) f F t) :
    t.nodeCount ≤ visitPolynomial n * 2^(sparseVisitExponent n) := by
  apply ht.scheduled_visit_bound.trans
  apply Nat.mul_le_mul_right
  unfold visitPolynomial
  apply Nat.pow_le_pow_left _ 2
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (scale_le n) 2)

private theorem foldl_score (xs : List Visit) (c : Nat) :
    xs.foldl (fun a x => a+score x) c = c+(xs.map score).sum := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

private theorem prefix_sum_le {xs ys : List Visit} (hp : ys <+: xs) :
    (ys.map score).sum ≤ (xs.map score).sum := by
  obtain ⟨zs,rfl⟩ := hp
  rw [List.map_append,List.sum_append]
  omega

private theorem countAccumulator_size_le {n : Nat} {F : TFormula n} {xs : List Visit}
    (hc : (xs.map score).sum = SAT.count F) {ys : List Visit} (hp : ys <+: xs) :
    size (ys.foldl (fun c x => c+score x) 0) ≤ n+2 := by
  rw [foldl_score,Nat.zero_add,size_nat]
  have hs := (prefix_sum_le hp).trans (hc ▸ SAT.count_le F)
  have ht : (ys.map score).sum < 2^(n+1) := by
    simp only [Fintype.card_fin] at hs
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos n
    omega
  have := Nat.size_le.mpr ht
  omega

/-- One actual executable counter, on represented width-three input, with
uniform integer sublinear exponent and all-reachable-state size bound. -/
theorem sparsifiedCounter_exact_subexponential :
    UniformSubexponentialTimeSpace fun time space =>
      ∀ (a : Ambient) (f : Formula) (F : TFormula a.length), represented f F → SAT.WidthAtMost 3 F →
        (counter PolyTLeafRun.geographicLeaf).Runs (a,f)
          (time a.length (a.length+2)) (space a.length (a.length+2)) (SAT.count F) := by
  obtain ⟨K,d,H,hH,hleaf⟩ := PolyTLeafRun.geographicLeaf_exact_subexponential (4*256^2)
  have hP : PB (fun n => visitPolynomial n + visitSizeBound n + (n+2)) :=
    PB.add (PB.add visitPolynomial_poly visitSizeBound_poly) (PB.add PB.id' (PB.const 2))
  obtain ⟨b,hb⟩ := hP
  let J := (K+2)*(b+2)^d
  let e := b*d
  refine ⟨(b+1)*(J+1),b+e,(fun n => sparseVisitExponent n+H n),H,
    sublinearExponent_add sparseVisitExponent_sublinear hH,hH,?_⟩
  intro a f F hr hw
  let n := a.length
  have hm : 2 ≤ sparsificationThreshold n := by have := sparsificationThreshold_ge n; omega
  obtain ⟨t,xs,ht,ho,hl,hc,hgood⟩ := sparsificationTraversal_preserves_modelCount hr hw hm
  let V := visitPolynomial n * 2^(sparseVisitExponent n)
  let P := visitSizeBound n
  let B := (K+2)*(P+2)^d*2^(H n)
  have hV : xs.length ≤ V := by rw [hl]; exact scheduled_nodeCount_le ht
  have hsize : ∀ x ∈ xs, size x ≤ P := by
    intro x hx
    obtain ⟨hg,hp⟩ := hgood x hx
    exact visitContext_size_le hg (hp.trans (normalized_mass_bound ht.normalized))
  have hM : ∀ x ∈ xs, (visitMachine PolyTLeafRun.geographicLeaf).Runs x B B (score x) := by
    intro x hx
    have hg := (hgood x hx).1
    have hxP := hsize x hx
    have hbase : 1 ≤ (P+2)^d*2^(H n) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
    have hB : K*(P+2)^d*2^(H n)+2 ≤ B := by
      unfold B
      rw [Nat.add_mul,Nat.add_mul]
      have := Nat.mul_le_mul_left 2 hbase
      exact Nat.add_le_add_left (by simpa only [Nat.mul_one, Nat.mul_assoc] using this) _
    cases hs : choice x with
    | some p =>
      have run := visit_branch_runs PolyTLeafRun.geographicLeaf x hs
      rw [show score x = 0 by simp [score,hs]]
      apply run.mono (by omega)
      change 2 ≤ B
      omega
    | none =>
      obtain ⟨ha,hth,⟨G,hG⟩,_⟩ := hg
      have ht' : priority (x.2.2.1,sparsificationThreshold a.length) = none := by
        simpa only [choice,hth] using hs
      have hA := hG.terminal_admits_geographicCounting (a := a) ht'
      have hh : (leafInput x).1 = a := ha
      have hA' : GIR.SAT.Occurrence.validInput (leafInput x).1.length (leafInput x).2 = true ∧
          PolyTLeafRun.TerminalSize (4*256^2) (leafInput x) := by
        change GIR.SAT.Occurrence.validInput x.1.length x.2.2.1 = true ∧
          PolyTLeafRun.TerminalSize (4*256^2) (x.1,x.2.2.1)
        rw [ha]
        exact hA
      obtain ⟨T,S,run,hT,hS⟩ := hleaf (leafInput x) hA'
      have hp : size (leafInput x) ≤ P := by
        unfold leafInput
        simp only [size_prod] at *
        omega
      change T ≤ K*(size (leafInput x)+2)^d*2^(H (leafInput x).1.length) at hT
      change S ≤ K*(size (leafInput x)+2)^d*2^(H (leafInput x).1.length) at hS
      -- Rewrite the exponent only, keeping the actual leaf input size.
      have hn : (leafInput x).1.length = n := congrArg List.length hh
      rw [hn] at hT hS
      have hE : K*(size (leafInput x)+2)^d*2^(H n) ≤ K*(P+2)^d*2^(H n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have run' := visit_leaf_runs PolyTLeafRun.geographicLeaf x hs run
      have he : PolyTLeafRun.leafModelCount (leafInput x) = score x := by
        change (GIR.SAT.Occurrence.models (leafInput x).1.length (leafInput x).2).length = score x
        rw [PolyTLeafRun.occurrence_models_eq_modelCount]
        simp [score,hs,leafInput]
      rw [he] at run'
      exact run'.mono (by omega) (by omega)
  have hpoly := hb n
  change visitPolynomial n + visitSizeBound n + (n+2) ≤ b*(n+1)^b at hpoly
  have hV' : V ≤ b*(n+2)^b*2^(sparseVisitExponent n) := by
    apply Nat.mul_le_mul_right
    have hv : visitPolynomial n ≤ b*(n+1)^b := by omega
    exact hv.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hS' : P+(n+2) ≤ b*(n+2)^b := by
    have hp : P+(n+2) ≤ b*(n+1)^b := by change visitSizeBound n + (n+2) ≤ b*(n+1)^b; omega
    exact hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hB' : B ≤ J*(n+2)^e*2^(H n) := by
    exact polynomial_input_envelope (K+2) d b n P (H n) B (by change visitSizeBound n ≤ b*(n+1)^b; omega) le_rfl
  have hacc : ∀ l, l <+: xs → size (l.foldl (fun c x => c+score x) 0) ≤ n+2 :=
    fun l hp => countAccumulator_size_le hc hp
  -- The orbit is proof-only: the actual machine keeps one frontier,
  -- one accumulator and one leaf workspace, not a list of all visits.
  have run := bounded_foldWhile_runs (M := visitMachine PolyTLeafRun.geographicLeaf)
    (g := fun c _ b => c+b) (c₀ := fun _ => 0) ho score V B P (n+2) B hV hM hsize hacc
  have hS0 : P+(n+2) ≤ b*(n+2)^b*2^0 := by simpa using hS'
  have hSwide : P+(n+2) ≤ b*(n+2)^b*2^(sparseVisitExponent n) :=
    hS'.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have ht := (visit_envelope b J b e n (sparseVisitExponent n) (H n)
    V B (P+(n+2)) hV' hB' hSwide).1
  have hs := (visit_envelope b J b e n 0 (H n)
    0 B (P+(n+2)) (Nat.zero_le _) hB' hS0).2
  rw [Nat.zero_add] at hs
  rw [foldl_score,Nat.zero_add,hc] at run
  exact run.mono ht hs

#print axioms visitPolynomial_poly
#print axioms scheduled_nodeCount_le
#print axioms sparsifiedCounter_exact_subexponential
end GIR.Complexity.PolyTDFS
