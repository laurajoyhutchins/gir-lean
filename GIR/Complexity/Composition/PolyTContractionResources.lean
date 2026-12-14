import GIR.Complexity.Composition.PolyTVisitComposition
import GIR.Complexity.Composition.PolyTAssignmentCompiler
import GIR.Complexity.Composition.PolyTContractionAllocation
import GIR.Foundations.ResourceFold
import GIR.Complexity.Representation.EncodedSize
import GIR.Complexity.Composition.PolyTWitness

/-! Resource accounting of the existing compiled contraction. No reference
count or proof-side orbit is evaluated by the machine. -/
namespace GIR.Complexity.PolyTContractionRun
open Groundwork Groundwork.Stepped GIR.Algebra GIR.Algebra.OwnershipQuotient
open GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTDenseTraversal PolyTContractionTable PolyTPreparationRun
open PolyTDensePair PolyTTraversal ProducerControl PolyTDenseProduct
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem mass_zero (n : Nat) : mass (List.replicate n (0:Int)) = 0 := by
  simp [mass]

/-- The increment charged by an assignment can be observed by running
that *same* transition on a fresh zero buffer. Even a truncated table is
covered, so this lemma needs no assumption about valid polynomial data. -/
private theorem mass_add_zero (xs ys : TableData) (n : Nat) (h : xs.length ≤ n) :
    mass (add xs ys) ≤ mass xs + mass (add (List.replicate n 0) ys) := by
  induction xs generalizing ys n with
  | nil => simp [PolyTContractionTable.add]
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      cases ys with
      | nil => simp [PolyTContractionTable.add]
      | cons y ys =>
        have ht := ih ys n (by simpa using h)
        have ha := Int.natAbs_add_le x y
        simp only [List.replicate_succ,PolyTContractionTable.add,List.zipWith_cons_cons,Int.zero_add] at ht ⊢
        simp only [mass_cons]
        omega

private theorem add_length_le (xs ys : TableData) : (add xs ys).length ≤ xs.length := by
  simp [PolyTContractionTable.add]

private theorem assignment_len_le (x : ClusterInput) (z : TableData) (b : Mask) :
    (assignmentStep x z b).length ≤ z.length := by
  unfold assignmentStep clusterStepWith tableAlgebra algebra
  dsimp only
  split
  · exact add_length_le _ _
  · exact le_rfl

private theorem assignment_mass (x : ClusterInput) (z : TableData) (b : Mask) (D : Nat)
    (hz : z.length ≤ D) :
    mass (assignmentStep x z b) ≤ mass z + mass (assignmentStep x (List.replicate D 0) b) := by
  unfold assignmentStep clusterStepWith tableAlgebra algebra
  dsimp only
  split
  · exact mass_add_zero _ _ _ hz
  · omega

private theorem payload_size (p : AssignmentCursor) (b : Mask)
    (hb : assignmentPayload p = some b) : size b ≤ size p := by
  unfold assignmentPayload maskPayload at hb
  split at hb
  · have he := Option.some.inj hb
    rw [← he]
    simp only [size_prod,size_list,List.map_reverse,List.sum_reverse]
    omega
  · contradiction

private theorem payload_option_size (p : AssignmentCursor) : size (assignmentPayload p) ≤ size p+1 := by
  cases h : assignmentPayload p with
  | none => simp
  | some b =>
    have hb := payload_size p b h
    change size (some b) ≤ _
    change size b+1 ≤ _
    omega

/-- The local resource interface, independent of any choice of polynomial. -/
def IncrementBound (P : Nat → Nat) : Prop :=
  ∀ (x : ClusterInput) (b : Mask) D E,
    size x + size b + size (List.replicate D (0:Int)) ≤ E →
    mass (assignmentStep x (List.replicate D 0) b) ≤ 2^(P E)

/-- The encoded output certificate of the actual assignment fragment gives
an explicit monotone increment allowance in typed input size. -/
def incrementAllowance (w : PolyTWitness (fun p : AssignmentInput =>
    assignmentStep p.1 p.2.1 p.2.2)) (E : Nat) : Nat :=
  w.outputBound (7*E)

def incrementAllowanceWitness (w : PolyTWitness (fun p : AssignmentInput =>
    assignmentStep p.1 p.2.1 p.2.2)) : PBWitness (incrementAllowance w) :=
  w.outputPolynomial.comp ((PBWitness.const 7).mul PBWitness.id')

theorem incrementAllowance_sound (w : PolyTWitness (fun p : AssignmentInput =>
    assignmentStep p.1 p.2.1 p.2.2)) : IncrementBound (incrementAllowance w) := by
  intro x b D E h
  let p : AssignmentInput := (x,List.replicate D 0,b)
  have hsize : size p ≤ E := by
    change size x + (size (List.replicate D (0:Int)) + size b) ≤ E
    omega
  have hc := Carried.le p
  have hl : len (assignmentStep x (List.replicate D 0) b) ≤ incrementAllowance w E :=
    (w.lengthSeparate p).trans (resourceMonomial_mono w.outputParameters (by omega))
  exact (mass_le_pow_len _).trans (Nat.pow_le_pow_right (by decide) hl)

/-- Common polynomial bound on the size of the local increment, obtained
from the actual unconditional compiler certificate on the zero buffer.
The growing cluster accumulator is deliberately not an input to this bound. -/
theorem increment_bound : ∃ P : Nat → Nat, PB P ∧ Monotone P ∧
    ∀ (x : ClusterInput) (b : Mask) D E,
      size x + size b + size (List.replicate D (0:Int)) ≤ E →
      mass (assignmentStep x (List.replicate D 0) b) ≤ 2^(P E) := by
  obtain ⟨t,ht,hm,hb⟩ := EncodedSize.poly_len_bound PolyTAssignmentFactors.assignmentStep_poly
  refine ⟨t,ht,hm,?_⟩
  intro x b D E h
  let p : AssignmentInput := (x,List.replicate D 0,b)
  have hsize : size p ≤ E := by
    change size x + (size (List.replicate D (0:Int)) + size b) ≤ E
    omega
  have hl : len (assignmentStep x (List.replicate D 0) b) ≤ t E :=
    (hb p).trans (hm hsize)
  exact (mass_le_pow_len _).trans (Nat.pow_le_pow_right (by decide) hl)

private theorem advance_len (z : TableData) (p : AssignmentCursor) :
    (assignmentAdvance z p (assignmentPayload p)).length ≤ z.length := by
  unfold assignmentAdvance
  cases assignmentPayload p with
  | none => exact le_rfl
  | some b => exact assignment_len_le _ _ _

private theorem advance_mass (z : TableData) (p : AssignmentCursor) (D Q : Nat)
    (hz : z.length ≤ D)
    (h : ∀ b, assignmentPayload p = some b → mass (assignmentStep p.1 (List.replicate D 0) b) ≤ Q) :
    mass (assignmentAdvance z p (assignmentPayload p)) ≤ mass z + Q := by
  unfold assignmentAdvance
  cases he : assignmentPayload p with
  | none => simp
  | some b =>
    exact (assignment_mass _ _ _ _ hz).trans (Nat.add_le_add_left (h b he) _)

private theorem assignment_prefix (xs : List AssignmentCursor) (z : TableData) (D Q : Nat)
    (hz : z.length ≤ D)
    (h : ∀ p ∈ xs, ∀ b, assignmentPayload p = some b → mass (assignmentStep p.1 (List.replicate D 0) b) ≤ Q) :
    let out := xs.foldl (fun a p => assignmentAdvance a p (assignmentPayload p)) z
    out.length ≤ D ∧ mass out ≤ mass z+xs.length*Q := by
  exact GIR.ResourceAlgebra.foldl_uniform_charge xs
    (fun a p => assignmentAdvance a p (assignmentPayload p))
    (fun a k => a.length ≤ D ∧ mass a ≤ k) z (mass z) Q ⟨hz,le_rfl⟩
    (fun p hp a k ha => ⟨(advance_len a p).trans ha.1,
      (advance_mass a p D Q ha.1 (h p hp)).trans (Nat.add_le_add_right ha.2 Q)⟩)

/-- All live cluster tables have fixed maximal shape and an additive
mass bound across the *actual* assignment cursor. -/
theorem cluster_runs_bounded_with_visits (P : Nat → Nat) (hP : ∀ (x : ClusterInput) (b : Mask) D E,
      size x + size b + size (List.replicate D (0:Int)) ≤ E →
      mass (assignmentStep x (List.replicate D 0) b) ≤ 2^(P E))
    (x : ClusterInput) (D E V : Nat)
    (hz : x.1.2.2 = List.replicate D 0)
    (hD : D ≤ E)
    (hX : size x + size (( (vars x).length,(vars x).length,[],true,true) : MaskControl)
      + 4*(2*maskNodeCount (vars x).length (vars x).length) ≤ E)
    (hJ : 2*maskNodeCount (vars x).length (vars x).length ≤ E)
    (hV : 2*maskNodeCount (vars x).length (vars x).length ≤ V) :
    cluster.Runs x (2*V) (2*E + D*(3*(P (4*E+1)+E+1)+7)+5) (clusterValue x) ∧
    (clusterValue x).length ≤ D ∧ mass (clusterValue x) ≤ 2^(P (4*E+1)+E) := by
  obtain ⟨xs,hl,ho,hp,hsize⟩ := mask_orbit (vars x).length (vars x).length
  let ys := xs.map (fun c => (x,c))
  have ho' : Orbit assignmentNext (assignmentStart x) ys := PolyTContextLoop.orbit_context x (fun (_ : ClusterInput) c => maskNextOption c) ho
  have hL : ys.length ≤ E := by simpa [ys,hl] using hJ
  have hLV : ys.length ≤ V := by simpa [ys,hl] using hV
  have hY : ∀ y ∈ ys, size y ≤ E := by
    intro y hy
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
    have hs := hsize c hc
    rw [hl] at hs
    change size x + size c ≤ E
    omega
  let Q := 2^(P (4*E+1))
  have hinc : ∀ p ∈ ys, ∀ b, assignmentPayload p = some b → mass (assignmentStep p.1 (List.replicate D 0) b) ≤ Q := by
    intro p hp b hb
    have hs := hY p hp
    have hb' := payload_size p b hb
    have hx : size p.1 ≤ size p := by
      change size p.1 ≤ size p.1 + size p.2
      omega
    apply hP
    rw [EncodedSize.size_zero_ints]
    omega
  have hprefix : ∀ l, l <+: ys →
      let out := l.foldl (fun a p => assignmentAdvance a p (assignmentPayload p)) x.1.2.2
      out.length ≤ D ∧ mass out ≤ 2^(P (4*E+1)+E) := by
    intro l h
    have hl' := h.sublist.length_le.trans hL
    have hp' := assignment_prefix l x.1.2.2 D Q (by simp [hz]) (fun p hp => hinc p (h.sublist.subset hp))
    have hzero : mass x.1.2.2 = 0 := by rw [hz,mass_zero]
    have hmul : l.length*Q ≤ 2^(P (4*E+1)+E) := by
      rw [Nat.pow_add]
      exact (Nat.mul_le_mul_right Q (hl'.trans (Nat.le_of_lt Nat.lt_two_pow_self))).trans (by rw [Nat.mul_comm])
    exact ⟨hp'.1, hp'.2.trans (by rw [hzero,Nat.zero_add]; exact hmul)⟩
  let B := D*(3*(P (4*E+1)+E+1)+7)+2
  have hB : ∀ l, l <+: ys → size (l.foldl (fun a p => assignmentAdvance a p (assignmentPayload p)) x.1.2.2) ≤ B := by
    intro l h
    have hh := hprefix l h
    exact (EncodedSize.size_le_len _).trans ((len_of_mass _ _ hh.2).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh.1) _))
  have hR : ∀ y ∈ ys, (ofFun assignmentPayload).Runs y 1 (E+2) (assignmentPayload y) := by
    intro y hy
    exact (ofFun_runs assignmentPayload y).mono le_rfl (by have h := hY y hy; have h' := payload_option_size y; omega)
  have hr := bounded_foldWhile_runs (M:=ofFun assignmentPayload) (g:=assignmentAdvance)
    (c₀:=fun x => x.1.2.2) ho' assignmentPayload V 1 E B (E+2) hLV hR hY hB
  have hfinite := cluster_runs x
  obtain ⟨T,S,he⟩ := hfinite
  have hEq : ys.foldl (fun a p => assignmentAdvance a p (assignmentPayload p)) x.1.2.2 = clusterValue x := by
    exact hr.unique he
  have hf := hprefix ys List.prefix_rfl
  rw [hEq] at hr hf
  exact ⟨hr.mono (by omega) (by dsimp [B]; omega),hf⟩

theorem cluster_runs_bounded (P : Nat → Nat) (hP : ∀ (x : ClusterInput) (b : Mask) D E,
      size x + size b + size (List.replicate D (0:Int)) ≤ E →
      mass (assignmentStep x (List.replicate D 0) b) ≤ 2^(P E))
    (x : ClusterInput) (D E : Nat)
    (hz : x.1.2.2 = List.replicate D 0)
    (hD : D ≤ E)
    (hX : size x + size (( (vars x).length,(vars x).length,[],true,true) : MaskControl)
      + 4*(2*maskNodeCount (vars x).length (vars x).length) ≤ E)
    (hJ : 2*maskNodeCount (vars x).length (vars x).length ≤ E) :
    cluster.Runs x (2*E) (2*E + D*(3*(P (4*E+1)+E+1)+7)+5) (clusterValue x) ∧
    (clusterValue x).length ≤ D ∧ mass (clusterValue x) ≤ 2^(P (4*E+1)+E) :=
  cluster_runs_bounded_with_visits P hP x D E E hz hD hX hJ hJ

#print axioms increment_bound
#print axioms cluster_runs_bounded_with_visits
#print axioms cluster_runs_bounded

private theorem initial_shape (x : ColorInput) (D : Nat)
    (hz : x.2.2 = List.replicate D 0) :
    (colorInitial x).length = D ∧ mass (colorInitial x) ≤ 1 := by
  change (PolyTContractionTable.scalar (axis x.1) (scheme x.1).width 1 x.2.2).length = D ∧
    mass (PolyTContractionTable.scalar (axis x.1) (scheme x.1).width 1 x.2.2) ≤ 1
  rw [hz]
  constructor
  · unfold PolyTContractionTable.scalar
    split <;> simp [GIR.Algebra.DensePairUpdate.applyPair]
  · unfold PolyTContractionTable.scalar
    have h := pair_mass (if axis x.1 < (scheme x.1).width then some 0 else none) 1 1 (List.replicate D 0)
    simpa [mass_zero] using h

private theorem color_prefix (xs : List ClusterInput) (z : TableData) (Q b : Nat)
    (hz : mass z ≤ 2^b) (h : ∀ y ∈ xs, mass (clusterValue y) ≤ 2^Q) :
    let out := xs.foldl (fun a y => colorAdvance a y (clusterValue y)) z
    out.length = z.length ∧ mass out ≤ 2^(b+xs.length*Q) := by
  exact GIR.ResourceAlgebra.foldl_uniform_charge xs
    (fun a y => colorAdvance a y (clusterValue y))
    (fun a k => a.length = z.length ∧ mass a ≤ 2^k) z b Q ⟨rfl,hz⟩
    (fun y hy a k ha => by
      refine ⟨(convolution_length (cap y.1.1,y.1.2.1,a,clusterValue y)).trans ha.1,?_⟩
      rw [Nat.pow_add]
      exact (convolution_mass (cap y.1.1,y.1.2.1,a,clusterValue y)).trans (Nat.mul_le_mul ha.2 (h y hy)))

/-- The actual color loop and every live coefficient table are bounded
using the additive assignment mass and multiplicative convolution mass.
No sparse reference product is needed for the estimate. -/
theorem color_runs_bounded_with_visits (P : Nat → Nat) (hP : ∀ (x : ClusterInput) (b : Mask) D E,
      size x + size b + size (List.replicate D (0:Int)) ≤ E →
      mass (assignmentStep x (List.replicate D 0) b) ≤ 2^(P E))
    (x : ColorInput) (D E V : Nat)
    (hz : x.2.2 = List.replicate D 0) (hD : D ≤ E) (hcolor : colors x ≤ E)
    (hX : ∀ i ∈ List.range (colors x),
      let y : ClusterInput := (x,i)
      size y + size (((vars y).length,(vars y).length,[],true,true) : MaskControl)
        + 4*(2*maskNodeCount (vars y).length (vars y).length) ≤ E)
    (hJ : ∀ i ∈ List.range (colors x),
      let y : ClusterInput := (x,i)
      2*maskNodeCount (vars y).length (vars y).length ≤ E)
    (hcolorV : colors x ≤ V)
    (hJV : ∀ i ∈ List.range (colors x),
      let y : ClusterInput := (x,i)
      2*maskNodeCount (vars y).length (vars y).length ≤ V) :
    let Q := P (4*E+1)+E
    let B := D*(3*(Q+1)+7)+2
    let F := D*(3*(E*Q+1)+7)+2
    let a := colorValue x
    colorTable.Runs x (V*(2*V+1)) (E+F+(2*E+B+3)+1) a ∧
      a.length = D ∧ mass a ≤ 2^(E*Q) := by
  dsimp only
  let Q := P (4*E+1)+E
  let B := D*(3*(Q+1)+7)+2
  let F := D*(3*(E*Q+1)+7)+2
  let ys := (List.range (colors x)).map (fun i => (x,i))
  have ho : Orbit colorNext (colorStart x) ys := PolyTContextLoop.orbit_context x (fun x i => axisNext (colors x) i) (axis_orbit (colors x))
  have hL : ys.length ≤ E := by simpa [ys] using hcolor
  have hLV : ys.length ≤ V := by simpa [ys] using hcolorV
  have hY : ∀ y ∈ ys, size y ≤ E := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    have h := hX i hi
    dsimp only at h
    omega
  have hcluster : ∀ y ∈ ys,
      cluster.Runs y (2*V) (2*E+B+3) (clusterValue y) ∧ mass (clusterValue y) ≤ 2^Q := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    have h := cluster_runs_bounded_with_visits P hP (x,i) D E V hz hD (hX i hi) (hJ i hi) (hJV i hi)
    refine ⟨h.1.mono le_rfl (by dsimp [B,Q]; omega),h.2.2⟩
  have hinit := initial_shape x D hz
  have hprefix : ∀ l, l <+: ys →
      let out := l.foldl (fun a y => colorAdvance a y (clusterValue y)) (colorInitial x)
      out.length = D ∧ mass out ≤ 2^(E*Q) := by
    intro l hl
    have h := color_prefix l (colorInitial x) Q 0 (by simpa using hinit.2)
      (fun y hy => (hcluster y (hl.sublist.subset hy)).2)
    have hmul := Nat.mul_le_mul_right Q (hl.sublist.length_le.trans hL)
    exact ⟨h.1.trans hinit.1,h.2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hF : ∀ l, l <+: ys → size (l.foldl (fun a y => colorAdvance a y (clusterValue y)) (colorInitial x)) ≤ F := by
    intro l hl
    have h := hprefix l hl
    have hs := len_of_mass _ _ h.2
    rw [h.1] at hs
    exact (EncodedSize.size_le_len _).trans hs
  have hr := bounded_foldWhile_runs (M:=cluster) (g:=colorAdvance) (c₀:=colorInitial) ho
    clusterValue V (2*V) E F (2*E+B+3) hLV (fun y hy => (hcluster y hy).1) hY hF
  obtain ⟨T,S,hfinite⟩ := colorTable_runs x
  have he := hr.unique hfinite
  have hf := hprefix ys List.prefix_rfl
  rw [he] at hr hf
  exact ⟨hr.mono le_rfl (by dsimp [B,F,Q]; omega),hf⟩

theorem color_runs_bounded (P : Nat → Nat) (hP : ∀ (x : ClusterInput) (b : Mask) D E,
      size x + size b + size (List.replicate D (0:Int)) ≤ E →
      mass (assignmentStep x (List.replicate D 0) b) ≤ 2^(P E))
    (x : ColorInput) (D E : Nat)
    (hz : x.2.2 = List.replicate D 0) (hD : D ≤ E) (hcolor : colors x ≤ E)
    (hX : ∀ i ∈ List.range (colors x),
      let y : ClusterInput := (x,i)
      size y + size (((vars y).length,(vars y).length,[],true,true) : MaskControl)
        + 4*(2*maskNodeCount (vars y).length (vars y).length) ≤ E)
    (hJ : ∀ i ∈ List.range (colors x),
      let y : ClusterInput := (x,i)
      2*maskNodeCount (vars y).length (vars y).length ≤ E) :
    let Q := P (4*E+1)+E
    let B := D*(3*(Q+1)+7)+2
    let F := D*(3*(E*Q+1)+7)+2
    let a := colorValue x
    colorTable.Runs x (E*(2*E+1)) (E+F+(2*E+B+3)+1) a ∧
      a.length = D ∧ mass a ≤ 2^(E*Q) :=
  color_runs_bounded_with_visits P hP x D E E hz hD hcolor hX hJ hcolor hJ

private theorem abs_sum_le_mass (xs : TableData) : xs.sum.natAbs ≤ mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := Int.natAbs_add_le x xs.sum
    simp only [List.sum_cons,mass_cons]
    omega

private theorem mass_drop_le (xs : TableData) (n : Nat) : mass (xs.drop n) ≤ mass xs := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      have h := ih n
      simp only [List.drop_succ_cons,mass_cons]
      omega

private theorem readout_abs (x : ColorInput) (a : TableData) : (readout (x,a)).natAbs ≤ mass a := by
  unfold readout
  rw [PolyTDenseReadout.ownedSuffix_value]
  change ((0:Int) + (a.drop (a.length-(cap x.1+1))).sum).natAbs ≤ mass a
  rw [Int.zero_add]
  exact (abs_sum_le_mass _).trans (mass_drop_le _ _)

theorem readout_len (x : ColorInput) (a : TableData) (b : Nat)
    (h : mass a ≤ 2^b) : len (readout (x,a)) ≤ 3*(b+1)+5 := by
  have ha := (readout_abs x a).trans h
  have hs : Nat.size (readout (x,a)).natAbs ≤ b+1 := by
    apply Nat.size_le.mpr
    rw [Nat.pow_succ]
    have hp : 0 < (2:Nat)^b := Nat.pow_pos (by decide)
    omega
  rw [len_int]
  omega

#print axioms color_runs_bounded_with_visits
#print axioms color_runs_bounded
#print axioms readout_len
end GIR.Complexity.PolyTContractionRun
