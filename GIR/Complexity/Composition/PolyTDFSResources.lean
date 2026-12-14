import GIR.Complexity.Composition.PolyTDFS
import ToTuring.Bound
import GIR.Complexity.Representation.EncodedSize
import GIR.SAT.Sparsification.Density
import GIR.SAT.Sparsification.TerminalAdmission
import GIR.Complexity.Parameters.SparsificationSchedule
import GIR.Complexity.Composition.PolyTConcreteLeafResources

/-! A normalized terminal reached by the actual selector satisfies the
concrete leaf's admission bounds. No terminal service is assumed. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.CNF (Formula)
open GIR.SAT.Occurrence

theorem Normalized.literal_width {n : Nat} {f : Formula} {F : TFormula n}
    (hv : Normalized f F) {c : Clause} (hc : c ∈ f) : c.length ≤ 3 := by
  have hm : ExecCNF.clauseSet c ∈ F.map (clauseEmbedding n) := by
    rw [← hv.repr]
    exact ExecCNF.mem_formulaSet.mpr ⟨c,hc,rfl⟩
  obtain ⟨C,hC,he⟩ := Finset.mem_map.mp hm
  have hcard : c.length = C.card := by
    rw [← List.toFinset_card_of_nodup (hv.literal_nodup c hc)]
    change (ExecCNF.clauseSet c).card = _
    rw [← he,clauseEmbedding_card]
  rw [hcard]
  exact hv.width C hC

theorem Normalized.literal_in_range {n : Nat} {f : Formula} {F : TFormula n}
    (hv : Normalized f F) {c : Clause} (hc : c ∈ f) {l : GIR.CNF.Literal} (hl : l ∈ c) : l.1 < n := by
  obtain ⟨a,rfl⟩ := flatten_preimage hv.repr (List.mem_flatten.mpr ⟨c,hc,hl⟩)
  exact a.variable.isLt

theorem Normalized.validInput {n : Nat} {f : Formula} {F : TFormula n}
    (hv : Normalized f F) : GIR.SAT.Occurrence.validInput n f = true := by
  apply List.all_eq_true.mpr
  intro c hc
  rw [Bool.and_eq_true]
  refine ⟨by simpa using hv.literal_width hc,?_⟩
  apply List.all_eq_true.mpr
  intro l hl
  simpa using hv.literal_in_range hc hl

theorem Normalized.clause_length {n : Nat} {f : Formula} {F : TFormula n}
    (hv : Normalized f F) : f.length = F.card := by
  have h : (ExecCNF.formulaSet f).card = f.length := by
    simpa only [ExecCNF.formulaSet,List.length_map] using List.toFinset_card_of_nodup hv.clause_nodup
  rw [hv.repr,Finset.card_map] at h
  exact h.symm

set_option maxHeartbeats 1000000 in
theorem Normalized.flatten_length {n : Nat} {f : Formula} {F : TFormula n}
    (hv : Normalized f F) : f.flatten.length = SunflowerBranch.literalMass F := by
  obtain ⟨g,hg,hF⟩ := represented_lift hv.repr
  have hg' : GIR.SAT.Sparsification.toGIR g = f := hg
  have hl : ∀ c ∈ g, c.Nodup := by
    intro c hc
    apply List.Nodup.of_map (literalEmbedding n)
    apply hv.literal_nodup
    rw [← hg]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  have hd : (g.map ExecCNF.clauseSet).Nodup := by
    apply List.Nodup.of_map (clauseEmbedding n)
    have he : (g.map ExecCNF.clauseSet).map (clauseEmbedding n) = f.map ExecCNF.clauseSet := by
      rw [← hg]
      simp [encodeRaw,List.map_map,Function.comp_def]
    rw [he]
    exact hv.clause_nodup
  rw [← hg',GIR.SAT.Sparsification.toGIR_flatten_length,GIR.SAT.Sparsification.raw_mass_eq g hl hd,hF]

set_option maxHeartbeats 1000000 in
/-- All physical terminal assumptions in the closed leaf theorem hold
for a terminal of the actual uniform sparsification scan. -/
theorem Normalized.terminal_admits_geographicCounting {a : PolyTScheduledWidth.Ambient} {f : Formula} {F : TFormula a.length}
    (hv : Normalized f F) (ht : priority (f,sparsificationThreshold a.length) = none) :
    PolyTLeafRun.AdmittedTerminal (4*256^2) (a,f) := by
  have hm : 2 ≤ sparsificationThreshold a.length := by have := sparsificationThreshold_ge a.length; omega
  have ht' := typed_priority_none hv.repr hv.width hv.literal_nodup hv.clause_nodup (by omega) ht
  have hmass := GIR.SAT.Sparsification.leaf_literalMass_le F _ hm hv.width ht'
  have hr : (reduce a.length f).n ≤ 4*(sparsificationThreshold a.length)^2*a.length := by
    change (f.flatten.map Prod.fst).length ≤ _
    rw [List.length_map,hv.flatten_length]
    exact hmass
  exact ⟨hv.validInput,GIR.SAT.Sparsification.scheduled_terminal_dimensions 256 _ _ f
    (List.Nodup.of_map ExecCNF.clauseSet hv.clause_nodup) le_rfl hr⟩

#print axioms Normalized.literal_width
#print axioms Normalized.literal_in_range
#print axioms Normalized.validInput
#print axioms Normalized.clause_length
#print axioms Normalized.flatten_length
#print axioms Normalized.terminal_admits_geographicCounting
end GIR.Complexity.PolyTSparsificationSyntax

/-! Compose the charged orbit with the actual certified leaf. -/
namespace GIR.Complexity.PolyTDFS
open Groundwork Stepped GIR.CNF PolyTSparsificationSyntax PolyTScheduledWidth
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def clauseCountBound (n : Nat) := 4*(2*n+1)^3
def formulaSizeBound (n : Nat) := clauseCountBound n*(3*(n+3)+2)+1
def frontierSizeBound (n : Nat) := 3*clauseCountBound n*(formulaSizeBound n+1)+1
def visitSizeBound (n : Nat) := (2*n+1)+(256*(n+3)^2+1)+formulaSizeBound n+frontierSizeBound n

theorem normalized_clause_count {n : Nat} {f : Formula} {F : TFormula n} (hv : Normalized f F) :
    f.length ≤ clauseCountBound n := by
  rw [hv.clause_length]
  exact SparsePriority.clause_card_le F 3 hv.width

theorem normalized_mass_bound {n : Nat} {f : Formula} {F : TFormula n} (hv : Normalized f F) :
    SunflowerBranch.literalMass F ≤ 3*clauseCountBound n := by
  unfold SunflowerBranch.literalMass
  calc
    _ ≤ ∑ C ∈ F, (3 : Nat) := Finset.sum_le_sum (fun C hc => hv.width C hc)
    _ = F.card*3 := by simp
    _ ≤ _ := by rw [← hv.clause_length,Nat.mul_comm 3]; exact Nat.mul_le_mul_right 3 (normalized_clause_count hv)

theorem normalized_formula_size {n : Nat} {f : Formula} {F : TFormula n} (hv : Normalized f F) :
    size f ≤ formulaSizeBound n := by
  have hcl : ∀ c ∈ f, size c ≤ 3*(n+3)+1 := by
    intro c hc
    have hli : ∀ l ∈ c, size l ≤ n+2 := by
      intro l hl
      have h := EncodedSize.size_nat_value l.1
      have hr := hv.literal_in_range hc hl
      rw [size_prod,size_bool]
      omega
    exact (EncodedSize.list_size_bound c (n+2) hli).trans (by
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hv.literal_width hc)) 1)
  exact (EncodedSize.list_size_bound f _ hcl).trans (by
    unfold formulaSizeBound
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (normalized_clause_count hv)) 1)

theorem scale_le (n : Nat) : scheduleScale n ≤ n+3 := by
  exact (scheduleScale_le_log n).trans
    (Nat.max_le.2 ⟨by omega, (Nat.log2_le_self _).trans (by omega)⟩)

theorem visitContext_size_le {a : Ambient} {x : Visit} (hg : GoodVisit a (sparsificationThreshold a.length) x)
    (hp : (Visit.pendingFormulas x).length ≤ 3*clauseCountBound a.length) : size x ≤ visitSizeBound a.length := by
  obtain ⟨ha,hm,⟨F,hF⟩,hrest⟩ := hg
  have hamb : size x.1 ≤ 2*a.length+1 := by
    rw [ha]
    exact (EncodedSize.size_units a).le
  have hth : size x.2.1 ≤ 256*(a.length+3)^2+1 := by
    rw [hm]
    exact (EncodedSize.size_nat_value _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (scale_le _) 2)) 1)
  have hf := normalized_formula_size hF
  have hpend : size x.2.2.2 ≤ frontierSizeBound a.length := by
    apply (EncodedSize.list_size_bound _ _ (fun f hf => by obtain ⟨G,hG⟩ := hrest f hf; exact normalized_formula_size hG)).trans
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hp) 1
  simp only [size_prod]
  unfold visitSizeBound
  omega

theorem visitSizeBound_poly : PB visitSizeBound := by
  have hc : PB clauseCountBound := (PB.const 4).mul (((PB.const 2).mul PB.id').add (PB.const 1) |>.pow 3)
  have hf : PB formulaSizeBound := (hc.mul (((PB.const 3).mul (PB.id'.add (PB.const 3))).add (PB.const 2))).add (PB.const 1)
  have hp : PB frontierSizeBound := (((PB.const 3).mul hc).mul (hf.add (PB.const 1))).add (PB.const 1)
  exact (((((PB.const 2).mul PB.id').add (PB.const 1)).add
    (((PB.const 256).mul ((PB.id'.add (PB.const 3)).pow 2)).add (PB.const 1))).add hf).add hp

#print axioms normalized_mass_bound
#print axioms normalized_formula_size
#print axioms visitContext_size_le
#print axioms visitSizeBound_poly

/-! Compose the charged orbit with the actual certified leaf. -/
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
  rw [← List.foldl_map, List.sum_eq_foldl]
  simpa only [Nat.add_zero] using (List.foldl_assoc (op := fun x y : Nat => x + y)
    (l := xs.map score) (a₁ := c) (a₂ := 0))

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
abbrev terminalDensityCoefficient : Nat := 4*256^2

/-- The same exponent witnesses used by the DFS proof, before compiler lowering.
The sparsification visit count contributes to time, not live workspace. -/
def counterExponentShapeAt (p m b : Nat) (H G : Nat → Nat) : Prop :=
  H = (fun n => sparseVisitExponent n +
    max (PolyTHintKeys.keyExponent n)
      (PolyTDenseTraversal.preparedTimeDegree*PolyTDenseTraversal.dimensionExponent terminalDensityCoefficient m n)) ∧
  G = (fun n => max (p*PolyTHintKeys.keyExponent n)
    (b*PolyTDenseTraversal.dimensionExponent terminalDensityCoefficient m n))

def counterExponentShape (H G : Nat → Nat) : Prop :=
  ∃ p m b : Nat, counterExponentShapeAt p m b H G

theorem sparsifiedCounter_exact_subexponential_profile_of
    (wp : PolyTPreparationRun.PreparationBudget)
    (wr : EncodedSize.SizeBound PolyTDenseTraversal.radices)
    (wi : PolyTContractionRun.IncrementBound) :
    UniformSubexponentialTimeSpaceWith
      (counterExponentShapeAt wp.polynomial.degree
        (PolyTDenseTraversal.dimensionBudgetPolynomial wp wr).degree
        (PolyTDenseTraversal.preparedSpacePolynomial wi).degree) fun time space =>
      ∀ (a : Ambient) (f : Formula) (F : TFormula a.length), represented f F → SAT.WidthAtMost 3 F →
        (counter PolyTLeafRun.geographicLeaf).Runs (a,f)
          (time a.length (a.length+2)) (space a.length (a.length+2)) (SAT.count F) := by
  obtain ⟨K,d,H,R,hH,hR,⟨hHt,hRt⟩,hleaf⟩ :=
    PolyTLeafRun.geographicLeaf_exact_subexponential_profile_of terminalDensityCoefficient wp wr wi
  have hP : PB (fun n => visitPolynomial n + visitSizeBound n + (n+2)) :=
    PB.add (PB.add visitPolynomial_poly visitSizeBound_poly) (PB.add PB.id' (PB.const 2))
  obtain ⟨b,hb⟩ := hP
  let J := (K+2)*(b+2)^d
  let e := b*d
  refine ⟨(b+1)*(J+1),b+e,(fun n => sparseVisitExponent n+H n),R,
    sublinearExponent_add sparseVisitExponent_sublinear hH,hR,
    ⟨by rw [hHt],hRt⟩,?_⟩
  intro a f F hr hw
  let n := a.length
  have hm : 2 ≤ sparsificationThreshold n := by have := sparsificationThreshold_ge n; omega
  obtain ⟨t,xs,ht,ho,hl,hc,hgood⟩ := sparsificationTraversal_preserves_modelCount hr hw hm
  let V := visitPolynomial n * 2^(sparseVisitExponent n)
  let P := visitSizeBound n
  let B := (K+2)*(P+2)^d*2^(H n)
  let W := (K+2)*(P+2)^d*2^(R n)
  have hV : xs.length ≤ V := by rw [hl]; exact scheduled_nodeCount_le ht
  have hsize : ∀ x ∈ xs, size x ≤ P := by
    intro x hx
    obtain ⟨hg,hp⟩ := hgood x hx
    exact visitContext_size_le hg (hp.trans (normalized_mass_bound ht.normalized))
  have hM : ∀ x ∈ xs, (visitMachine PolyTLeafRun.geographicLeaf).Runs x B W (score x) := by
    intro x hx
    have hg := (hgood x hx).1
    have hxP := hsize x hx
    have hbase : 1 ≤ (P+2)^d*2^(R n) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
    have hW : K*(P+2)^d*2^(R n)+2 ≤ W := by
      unfold W
      rw [Nat.add_mul,Nat.add_mul]
      have := Nat.mul_le_mul_left 2 hbase
      exact Nat.add_le_add_left (by simpa only [Nat.mul_one, Nat.mul_assoc] using this) _
    have hB : K*(P+2)^d*2^(H n) ≤ B :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    cases hs : choice x with
    | some p =>
      have run := visit_branch_runs PolyTLeafRun.geographicLeaf x hs
      rw [show score x = 0 by simp [score,hs]]
      apply run.mono (by omega)
      change 2 ≤ W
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
      change S ≤ K*(size (leafInput x)+2)^d*2^(R (leafInput x).1.length) at hS
      rw [hh] at hT hS
      change T ≤ K*(size (leafInput x)+2)^d*2^(H n) at hT
      change S ≤ K*(size (leafInput x)+2)^d*2^(R n) at hS
      have hE : K*(size (leafInput x)+2)^d*2^(H n) ≤ K*(P+2)^d*2^(H n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hES : K*(size (leafInput x)+2)^d*2^(R n) ≤ K*(P+2)^d*2^(R n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hTB := hT.trans hE
      have hSW := hS.trans hES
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
  have hW' : W ≤ J*(n+2)^e*2^(R n) := by
    exact polynomial_input_envelope (K+2) d b n P (R n) W (by change visitSizeBound n ≤ b*(n+1)^b; omega) le_rfl
  have hacc : ∀ l, l <+: xs → size (l.foldl (fun c x => c+score x) 0) ≤ n+2 :=
    fun l hp => countAccumulator_size_le hc hp
  -- The orbit is proof-only: the actual machine keeps one frontier,
  -- one accumulator and one leaf workspace, not a list of all visits.
  have run := bounded_foldWhile_runs (M := visitMachine PolyTLeafRun.geographicLeaf)
    (g := fun c _ b => c+b) (c₀ := fun _ => 0) ho score V B P (n+2) W hV hM hsize hacc
  have hS0 : P+(n+2) ≤ b*(n+2)^b*2^0 := by simpa using hS'
  have hSwide : P+(n+2) ≤ b*(n+2)^b*2^(sparseVisitExponent n) :=
    hS'.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have ht := (visit_envelope b J b e n (sparseVisitExponent n) (H n)
    V B (P+(n+2)) hV' hB' hSwide).1
  have hs := (visit_envelope b J b e n 0 (R n)
    0 W (P+(n+2)) (Nat.zero_le _) hW' hS0).2
  rw [Nat.zero_add] at hs
  rw [foldl_score,Nat.zero_add,hc] at run
  exact run.mono ht hs

theorem sparsifiedCounter_exact_subexponential_profile :
    UniformSubexponentialTimeSpaceWith counterExponentShape fun time space =>
      ∀ (a : Ambient) (f : Formula) (F : TFormula a.length), represented f F → SAT.WidthAtMost 3 F →
        (counter PolyTLeafRun.geographicLeaf).Runs (a,f)
          (time a.length (a.length+2)) (space a.length (a.length+2)) (SAT.count F) := by
  obtain ⟨wp⟩ := PolyTPreparationRun.preparationBudget_nonempty
  obtain ⟨wr⟩ := EncodedSize.sizeBound_nonempty PolyTDenseTraversal.radices_poly
  obtain ⟨wi⟩ := PolyTContractionRun.incrementBound_nonempty
  obtain ⟨K,d,H,G,hH,hG,hs,hr⟩ := sparsifiedCounter_exact_subexponential_profile_of wp wr wi
  exact ⟨K,d,H,G,hH,hG,⟨wp.polynomial.degree,
    (PolyTDenseTraversal.dimensionBudgetPolynomial wp wr).degree,
    (PolyTDenseTraversal.preparedSpacePolynomial wi).degree,hs⟩,hr⟩

theorem sparsifiedCounter_exact_subexponential :
    UniformSubexponentialTimeSpace fun time space =>
      ∀ (a : Ambient) (f : Formula) (F : TFormula a.length), represented f F → SAT.WidthAtMost 3 F →
        (counter PolyTLeafRun.geographicLeaf).Runs (a,f)
          (time a.length (a.length+2)) (space a.length (a.length+2)) (SAT.count F) := by
  obtain ⟨K,d,H,G,hH,hG,_,hr⟩ := sparsifiedCounter_exact_subexponential_profile
  exact ⟨K,d,H,G,hH,hG,hr⟩

#print axioms sparsifiedCounter_exact_subexponential_profile
#print axioms visitPolynomial_poly
#print axioms scheduled_nodeCount_le
#print axioms sparsifiedCounter_exact_subexponential

/-! Concrete counter and raw input certificate. -/

abbrev sparsifiedCounter : Stepped Input Nat := counter PolyTLeafRun.geographicLeaf

@[instance_reducible] noncomputable def sparsifiedCounterCompiler : IsPolyT sparsifiedCounter := by
  letI := PolyTLeafRun.geographicLeafCompiler
  exact counterCompiler PolyTLeafRun.geographicLeaf

theorem sparsifiedCounter_exact_subexponential_on_rawCNF_profile_from
    (shape : (Nat → Nat) → (Nat → Nat) → Prop)
    (h :
    UniformSubexponentialTimeSpaceWith shape fun time space =>
      ∀ (a : Ambient) (f : Formula) (F : TFormula a.length), represented f F → SAT.WidthAtMost 3 F →
        (counter PolyTLeafRun.geographicLeaf).Runs (a,f)
          (time a.length (a.length+2)) (space a.length (a.length+2)) (SAT.count F)) :
    UniformSubexponentialTimeSpaceWith shape fun time space =>
      ∀ (a : Ambient) (F : RawCNF a.length), (∀ C ∈ F, C.length ≤ 3) →
        sparsifiedCounter.Runs (a,GIR.SAT.Sparsification.toGIR F)
          (time a.length (a.length+2)) (space a.length (a.length+2)) (rawCount F) := by
  obtain ⟨K,d,H,G,hH,hG,hshape,hr⟩ := h
  refine ⟨K,d,H,G,hH,hG,hshape,?_⟩
  intro a F hw
  exact hr a (encodeRaw F) (ExecCNF.formulaSet F) (represented_encodeRaw F) (formulaSet_width_le F hw)

theorem sparsifiedCounter_exact_subexponential_on_rawCNF_profile :
    UniformSubexponentialTimeSpaceWith counterExponentShape fun time space =>
      ∀ (a : Ambient) (F : RawCNF a.length), (∀ C ∈ F, C.length ≤ 3) →
        sparsifiedCounter.Runs (a,GIR.SAT.Sparsification.toGIR F)
          (time a.length (a.length+2)) (space a.length (a.length+2)) (rawCount F) :=
  sparsifiedCounter_exact_subexponential_on_rawCNF_profile_from _
    sparsifiedCounter_exact_subexponential_profile

theorem sparsifiedCounter_exact_subexponential_on_rawCNF :
    UniformSubexponentialTimeSpace fun time space =>
      ∀ (a : Ambient) (F : RawCNF a.length), (∀ C ∈ F, C.length ≤ 3) →
        sparsifiedCounter.Runs (a,GIR.SAT.Sparsification.toGIR F)
          (time a.length (a.length+2)) (space a.length (a.length+2)) (rawCount F) := by
  obtain ⟨K,d,H,G,hH,hG,_,hr⟩ := sparsifiedCounter_exact_subexponential_on_rawCNF_profile
  exact ⟨K,d,H,G,hH,hG,hr⟩

#print axioms sparsifiedCounter_exact_subexponential_on_rawCNF_profile
#print axioms sparsifiedCounterCompiler
#print axioms sparsifiedCounter_exact_subexponential_on_rawCNF
end GIR.Complexity.PolyTDFS
