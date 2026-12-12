import GIR.Complexity.Composition.PolyTDFSOrbit
import GIR.Complexity.Composition.PolyTDFSVisitBound
import GIR.Complexity.Asymptotics.UniformGrowth
import Mathlib.Data.Fintype.Card

/-! Independent combinatorial execution certificates.

No use of the final acceptance theorem, the uniform counter run bound,
or the scheduled DFS node-count bound. A transition occurrence is not
identified by its state value: the address must distinguish occurrences.
The concrete instantiation below covers DFS visit occurrences. -/
namespace GIR.Complexity.ExecutionInjection
open Groundwork Stepped
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open PolyTSparsificationSyntax PolyTDFS PolyTScheduledWidth
open GIR.CNF (Formula)
open Finset
open scoped BigOperators


set_option maxHeartbeats 1000000 in
/-- Exact, unpadded execution: each list entry is the state immediately
before one actual nonhalting transition. No arbitrary fuel is counted. -/
inductive ExactTrace {α β : Type} (M : Stepped α β) :
    M.σ → List M.σ → β → Prop
  | halt {s b} : M.out s = some b → ExactTrace M s [] b
  | step {s xs b} : M.out s = none →
      ExactTrace M (M.step s) xs b → ExactTrace M s (s :: xs) b

set_option maxHeartbeats 1000000 in
/-- A trace is fixed by the machine and initial state, rather than an
externally supplied list of alleged operations. -/
theorem ExactTrace.unique {α β : Type} {M : Stepped α β}
    {s : M.σ} {xs ys : List M.σ} {b c : β}
    (h : ExactTrace M s xs b) (h' : ExactTrace M s ys c) :
    xs = ys := by
  induction h generalizing ys with
  | halt ho =>
    cases h' with
    | halt _ => rfl
    | step hn _ => rw [ho] at hn; contradiction
  | step hn _ ih =>
    cases h' with
    | halt ho => rw [hn] at ho; contradiction
    | step _ ht => rw [ih ht]

set_option maxHeartbeats 1000000 in
/-- A finite step-address space bounds the number of distinct transition
occurrences. No bound on workspace or number of possible states is used. -/
theorem steps_le_of_injection (T B : Nat) (code : Fin T → Fin B)
    (hinj : Function.Injective code) : T ≤ B := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code hinj

set_option maxHeartbeats 1000000 in
/-- If independent addresses have sublinear bit length, an exponential
lower bound on the number of occurrences is eventually impossible.
The assumption supplies the actual address map, not a runtime estimate. -/
theorem exponential_execution_impossible (H : Nat → Nat)
    (hH : SublinearExponent H) (q : Nat) (hq : 0 < q) :
    ∃ N : Nat, ∀ n ≥ N, ∀ T : Nat,
      (∃ code : Fin T → Fin (2^(H n)), Function.Injective code) →
      T < 2^(n/q) := by
  obtain ⟨N,hN⟩ := hH (2*q)
  refine ⟨max N (2*q), ?_⟩
  intro n hn T hcode
  obtain ⟨code,hinj⟩ := hcode
  have ht := steps_le_of_injection T (2^(H n)) code hinj
  have ha := hN n (le_trans (le_max_left _ _) hn)
  have hb : q * H n + q * H n ≤ n := by
    simpa only [Nat.mul_assoc, Nat.two_mul, Nat.add_mul] using ha
  have hnq : 2*q ≤ n := le_trans (le_max_right _ _) hn
  have hmul : q*(H n+1) ≤ n := by
    rw [Nat.mul_add,Nat.mul_one]
    by_cases hz : H n = 0
    · simp [hz]; omega
    · have hp : q*1 ≤ q*H n :=
        Nat.mul_le_mul_left q (by omega)
      rw [Nat.mul_one] at hp
      omega
  have hdiv : H n+1 ≤ n/q :=
    (Nat.le_div_iff_mul_le hq).2 (by simpa only [Nat.mul_comm] using hmul)
  calc
    T ≤ 2^(H n) := ht
    _ < 2^(H n+1) := by
      rw [Nat.pow_succ]
      have hp := Nat.two_pow_pos (H n)
      omega
    _ ≤ 2^(n/q) := Nat.pow_le_pow_right (by decide) hdiv

set_option maxHeartbeats 1000000 in
/-- First-halt trace version, so the event count is tied to actual
operational semantics, not a user-selected number of iterations. -/
theorem exactTrace_no_exponential {α β : Type} (M : Stepped α β)
    (H : Nat → Nat) (hH : SublinearExponent H) (q : Nat) (hq : 0 < q) :
    ∃ N : Nat, ∀ n ≥ N, ∀ (a : α) (xs : List M.σ) (b : β),
      ExactTrace M (M.init a) xs b →
      (∃ code : Fin xs.length → Fin (2^(H n)), Function.Injective code) →
      xs.length < 2^(n/q) := by
  obtain ⟨N,hN⟩ := exponential_execution_impossible H hH q hq
  exact ⟨N,fun n hn _ xs _ _ hc => hN n hn xs.length hc⟩

set_option maxHeartbeats 1000000 in
/-- Actual DFS order: root, then the complete left subtree, then the
complete right subtree. Out-of-range indices are irrelevant. -/
def preorderPath : BranchTree.Tree → Nat → List Bool
  | .leaf, _ => []
  | .branch A B, i =>
    if i = 0 then [] else
      if i ≤ A.nodeCount then false :: preorderPath A (i-1)
      else true :: preorderPath B (i-1-A.nodeCount)

set_option maxHeartbeats 1000000 in
theorem preorderPath_mem (t : BranchTree.Tree) (i : Nat)
    (hi : i < t.nodeCount) : preorderPath t i ∈ t.paths := by
  induction t generalizing i with
  | leaf => simp [preorderPath,BranchTree.Tree.paths]
  | branch A B ihA ihB =>
    rw [BranchTree.Tree.nodeCount] at hi
    by_cases h0 : i = 0
    · simp [preorderPath,h0,BranchTree.Tree.paths]
    · by_cases hA : i ≤ A.nodeCount
      · have hlt : i-1 < A.nodeCount := by omega
        simp only [preorderPath,ite_eq_right h0,ite_eq_left hA,BranchTree.Tree.paths,
          Finset.mem_insert,Finset.mem_union,Finset.mem_image]
        exact Or.inr (Or.inl ⟨_,ihA _ hlt,rfl⟩)
      · have hlt : i-1-A.nodeCount < B.nodeCount := by omega
        simp only [preorderPath,ite_eq_right h0,ite_eq_right hA,BranchTree.Tree.paths,
          Finset.mem_insert,Finset.mem_union,Finset.mem_image]
        exact Or.inr (Or.inr ⟨_,ihB _ hlt,rfl⟩)

set_option maxHeartbeats 1000000 in
theorem preorderPath_inj (t : BranchTree.Tree) (i j : Nat)
    (hi : i < t.nodeCount) (hj : j < t.nodeCount)
    (he : preorderPath t i = preorderPath t j) : i = j := by
  induction t generalizing i j with
  | leaf => simp only [BranchTree.Tree.nodeCount] at hi hj; omega
  | branch A B ihA ihB =>
    simp only [BranchTree.Tree.nodeCount] at hi hj
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · omega
      · by_cases hjA : j ≤ A.nodeCount <;>
          simp [preorderPath,hi0,hj0,hjA] at he
    · by_cases hj0 : j = 0
      · by_cases hiA : i ≤ A.nodeCount <;>
          simp [preorderPath,hi0,hj0,hiA] at he
      · by_cases hiA : i ≤ A.nodeCount
        · by_cases hjA : j ≤ A.nodeCount
          · have hcons : false :: preorderPath A (i-1) =
                false :: preorderPath A (j-1) := by
              simpa only [preorderPath,ite_eq_right hi0,ite_eq_right hj0,ite_eq_left hiA,ite_eq_left hjA] using he
            have h := ihA (i-1) (j-1) (by omega) (by omega) (List.cons.inj hcons).2
            omega
          · simp [preorderPath,hi0,hj0,hiA,hjA] at he
        · by_cases hjA : j ≤ A.nodeCount
          · simp [preorderPath,hi0,hj0,hiA,hjA] at he
          · have hcons : true :: preorderPath B (i-1-A.nodeCount) =
                true :: preorderPath B (j-1-A.nodeCount) := by
              simpa only [preorderPath,ite_eq_right hi0,ite_eq_right hj0,ite_eq_right hiA,ite_eq_right hjA] using he
            have h := ihB (i-1-A.nodeCount) (j-1-A.nodeCount)
              (by omega) (by omega) (List.cons.inj hcons).2
            omega

set_option maxHeartbeats 1000000 in
/-- Compress an occurrence's path by its length and rare right-edge
positions. The same formula or controller state may occur more than once;
the occurrence index is deliberately retained in the domain. -/
def visitCode (t : BranchTree.Tree) (k : Nat) :
    Fin k → Nat × Finset Nat :=
  fun i => BranchTree.pathCode (preorderPath t i.val)

set_option maxHeartbeats 1000000 in
theorem visitCode_injective (t : BranchTree.Tree) (k : Nat)
    (hk : k = t.nodeCount) : Function.Injective (visitCode t k) := by
  intro i j h
  apply Fin.ext
  exact preorderPath_inj t i.val j.val (hk ▸ i.isLt) (hk ▸ j.isLt)
    (BranchTree.pathCode_injective h)

set_option maxHeartbeats 1000000 in
/-- Concrete, input-independent finite address space for admitted paths. -/
def sparseCodes (D R : Nat) : Finset (Nat × Finset Nat) :=
  Finset.range (D+1) ×ˢ BranchTree.positionSets D R

set_option maxHeartbeats 1000000 in
theorem visitCode_mem (t : BranchTree.Tree) (k D R : Nat)
    (hk : k = t.nodeCount)
    (hd : ∀ p ∈ t.paths, p.length ≤ D)
    (hr : ∀ p ∈ t.paths, (BranchTree.bPositions p).card ≤ R)
    (i : Fin k) : visitCode t k i ∈ sparseCodes D R := by
  let p := preorderPath t i.val
  have hp : p ∈ t.paths := preorderPath_mem t i.val (hk ▸ i.isLt)
  change (p.length, BranchTree.bPositions p) ∈
    Finset.range (D+1) ×ˢ BranchTree.positionSets D R
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hd p hp)),?_⟩
  exact BranchTree.mem_positionSets.mpr
    ⟨(BranchTree.bPositions_subset p).trans (Finset.range_mono (hd p hp)),hr p hp⟩

set_option maxHeartbeats 1000000 in
/-- The finite code count follows from injection, not from a runtime
inequality. In particular, the bound includes internal branch visits. -/
theorem visit_count_le_codes (t : BranchTree.Tree) (k D R : Nat)
    (hk : k = t.nodeCount)
    (hd : ∀ p ∈ t.paths, p.length ≤ D)
    (hr : ∀ p ∈ t.paths, (BranchTree.bPositions p).card ≤ R) :
    k ≤ (sparseCodes D R).card := by
  let code : Fin k → {c // c ∈ sparseCodes D R} :=
    fun i => ⟨visitCode t k i,visitCode_mem t k D R hk hd hr i⟩
  have hcode : Function.Injective code := by
    intro i j h
    exact visitCode_injective t k hk (congrArg Subtype.val h)
  simpa using Fintype.card_le_of_injective code hcode

set_option maxHeartbeats 1000000 in
/-- Concrete DFS: the real start/next orbit admits compressed visit
addresses under the executable schedule. Only derivation/orbit
correctness and source path charging are used, not a time bound. -/
theorem concreteDFS_visit_injection {a : Ambient} {f : Formula}
    {F : TFormula a.length} (hr : represented f F)
    (hw : SAT.WidthAtMost 3 F) :
    ∃ xs : List Visit,
      Orbit PolyTDFS.next (PolyTDFS.start (a,f)) xs ∧
      ∃ code : Fin xs.length → Nat × Finset Nat,
        Function.Injective code ∧
        ∀ i, code i ∈ sparseCodes
          ((4+12*sparsificationThreshold a.length)*a.length)
          (16*a.length/sparsificationThreshold a.length) := by
  let m := sparsificationThreshold a.length
  have hm : 2 ≤ m := by
    have h := sparsificationThreshold_ge a.length
    dsimp [m]; omega
  obtain ⟨t,xs,ht,ho,hlen,_,_⟩ := sparsificationTraversal_preserves_modelCount hr hw hm
  refine ⟨xs,ho,visitCode t xs.length,visitCode_injective t xs.length hlen,?_⟩
  intro i
  apply visitCode_mem t xs.length _ _ hlen _ _ i
  · intro p hp
    obtain ⟨G,hG⟩ := ht.selectedPaths p hp
    have hv := ht.normalized
    simpa only [width_three_depth] using
      hG.length_le hm hv.antichain hv.not_tautological hv.width
  · intro p hp
    rw [BranchTree.card_bPositions_eq_count]
    obtain ⟨G,hG⟩ := ht.selectedPaths p hp
    have hv := ht.normalized
    apply (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr
    simpa only [width_three_right] using
      hG.count_true_mul_le hm hv.antichain hv.not_tautological hv.width

set_option maxHeartbeats 1000000 in
/-- Count the ambient address space itself, rather than the number of
visited nodes. Padding the domain cannot invalidate the injection. -/
theorem sparseCodes_card_le (D R : Nat) :
    (sparseCodes D R).card ≤
      (D+1) * ∑ r ∈ Finset.range (R+1), D.choose r := by
  simp only [sparseCodes,Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_left _ (BranchTree.card_positionSets_le D R)

set_option maxHeartbeats 1000000 in
/-- Separate combinatorial count for the actual DFS orbit. No call to
the aggregate visit or uniform run resource theorem. -/
theorem concreteDFS_visit_cardinality {a : Ambient} {f : Formula}
    {F : TFormula a.length} (hr : represented f F)
    (hw : SAT.WidthAtMost 3 F) :
    let D := (4+12*sparsificationThreshold a.length)*a.length
    let R := 16*a.length/sparsificationThreshold a.length
    ∃ xs : List Visit, Orbit PolyTDFS.next (PolyTDFS.start (a,f)) xs ∧
      xs.length ≤ (D+1) * ∑ r ∈ Finset.range (R+1), D.choose r := by
  dsimp only
  obtain ⟨xs,ho,code,hinj,hmem⟩ := concreteDFS_visit_injection hr hw
  let D := (4+12*sparsificationThreshold a.length)*a.length
  let R := 16*a.length/sparsificationThreshold a.length
  let e : Fin xs.length → {c // c ∈ sparseCodes D R} :=
    fun i => ⟨code i,hmem i⟩
  have he : Function.Injective e := fun i j h => hinj (congrArg Subtype.val h)
  have hc : xs.length ≤ (sparseCodes D R).card := by
    simpa using Fintype.card_le_of_injective e he
  exact ⟨xs,ho,hc.trans (sparseCodes_card_le D R)⟩

#print axioms sparseCodes_card_le
#print axioms concreteDFS_visit_cardinality
#print axioms ExactTrace.unique
#print axioms exponential_execution_impossible
#print axioms exactTrace_no_exponential
#print axioms preorderPath_inj
#print axioms visitCode_injective
#print axioms visit_count_le_codes
#print axioms concreteDFS_visit_injection
end GIR.Complexity.ExecutionInjection
