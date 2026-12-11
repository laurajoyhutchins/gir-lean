import GIR.Complexity.Mathematical.Section46
import GIR.Complexity.Mathematical.EnumerationEnvelope
import GIR.Complexity.Enumeration.EnumerationPrefixes
import GIR.Complexity.Composition.CoarseStreamEnvelope
import GIR.Complexity.Asymptotics.ScheduledVisitBounds
import GIR.Results.ExactSparsification

/-! Paper-level uniform composition of the explicitly charged geographic
construction and contraction visits, the proved preloaded consumer
allowance, and the actual count-preserving sparsification traversal.
This is a charge theorem for the actual completed traversal, not yet
a complete bit-time refinement of the geographic producer. -/
namespace GIR.Complexity.Mathematical.UniformCount
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval GIR.SAT.Sparsification
open GIR.SAT.Sparsification.Traversal GIR.SAT.Sparsification.Totality
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open SparseCountProgram Section46 PreparedBatchProduction
open DisjointBranch
open ScheduledBatchVolume BatchVolumeArithmetic

private theorem nonempty_rows_le (F : List (List α))
    (h : ∀ D ∈ F, D ≠ []) : F.length ≤ (F.map List.length).sum := by
  induction F with
  | nil => simp
  | cons D F ih =>
    have hD : 1 ≤ D.length := by
      cases D with
      | nil => exact False.elim (h [] (by simp) rfl)
      | cons x xs => simp
    have ht := ih (fun E hE => h E (List.mem_cons_of_mem _ hE))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem normalized_rows_le {n : Nat} (F : RawCNF n)
    (hF : (F.map ExecCNF.clauseSet).Nodup) :
    F.length ≤ (F.map List.length).sum+1 := by
  induction F with
  | nil => simp
  | cons D F ih =>
    have h := List.nodup_cons.mp
      (show (ExecCNF.clauseSet D :: F.map ExecCNF.clauseSet).Nodup from hF)
    by_cases hd : D = []
    · subst D
      have ht := nonempty_rows_le F (by
        intro E he he'
        subst E
        exact h.1 (List.mem_map.mpr ⟨[],he,rfl⟩))
      simp only [List.length_cons,List.map_cons,List.sum_cons,List.length_nil]
      omega
    · have hD : 1 ≤ D.length := by
        cases D with
        | nil => exact False.elim (hd rfl)
        | cons x xs => simp
      have ht := ih h.2
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega

theorem reduced_terminal_rows_le {n : Nat} (F : RawCNF n)
    (hF : (F.map ExecCNF.clauseSet).Nodup) :
    (GIR.SAT.Occurrence.reduce n (toGIR F)).formula.length ≤
      2*(GIR.SAT.Occurrence.reduce n (toGIR F)).n+1 := by
  have h := GIR.SAT.Occurrence.reduce_clause_count_le n (toGIR F)
  have hm := GIR.SAT.Occurrence.reduce_variable_count n (toGIR F)
  have hf := normalized_rows_le F hF
  have hl : (toGIR F).length = F.length := by simp [toGIR]
  rw [← toGIR_flatten_length F] at hf
  omega

/-- The coupled terminal size bound applies to the real canonical
serialization used by countCanonicalSparsificationLeaf. -/
theorem terminal_dimensions :
    ∃ C : Nat, ∀ n (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)), OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F →
      SparsePriority.select F (scheduleThreshold n) = none →
      let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
      t.n ≤ C*(scheduleScale n)^4*n ∧
        t.formula.length ≤ 2*t.n+1 ∧
        validGraph t.n (t.formula.map (List.map Prod.fst)) = true := by
  obtain ⟨C,hC⟩ := uniform_terminal_density
  refine ⟨C,fun n F hw ht => ?_⟩
  let raw := canonicalRaw F
  have hsel : SparsePriority.select (ExecCNF.formulaSet raw) (scheduleThreshold n) = none := by
    rw [canonicalRaw_set F]
    exact ht
  exact ⟨hC n raw (canonicalRaw_literal_nodup F) (canonicalRaw_clause_nodup F)
      (canonicalRaw_width F 3 hw) hsel,
    reduced_terminal_rows_le raw (canonicalRaw_clause_nodup F),
    GIR.SAT.Occurrence.reduce_validGraph n (toGIR raw) (canonicalRaw_validInput F hw)⟩

def consumerAllowance (r N : Nat) (f : GIR.CNF.Formula) : Nat :=
  ScheduledStreamInput.inputBound 1 r r N f +
    ScheduledStreamInput.timeBound 1 r r N f +
    234*scheduledBucketExponent 1 r r N f+365

/-- The two nested advice trees, the axis loop and the mask recursion.
The outer collector's batch-emission charge is separate. -/
def enumerationCharge (r N : Nat) (f : GIR.CNF.Formula) : Nat :=
  let s := preparedView (scheduledPrepared 1 r r N f)
  prefixVisits (domainCard s.domains) (adviceNodeCount s.domains)
    s.width (maskNodeCount s.incidences.length (scheduledCap 1 r r N))

theorem enumerationCharge_le (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    enumerationCharge r N f ≤ (5*N+4)*batchCount 1 r r N f := by
  let p := scheduledPrepared 1 r r N f
  let s := preparedView p
  let cap := scheduledCap 1 r r N
  have hs := scheduled_scheme 1 r r N f (by decide) (by omega) (by omega) hv
  have hpacket := hs.budget (fun _ => false)
  rw [encodePreparedAdvice_length] at hpacket
  change r*(p.blocks.length*(p.keys.length*packetWidth p.placement.k)) ≤ 1*N at hpacket
  have hr1 : 1 ≤ r := by omega
  have hpacket1 : 1 ≤ packetWidth p.placement.k := by unfold packetWidth; omega
  have hd : p.blocks.length*p.keys.length ≤ N := by
    calc
      _ = 1*(p.blocks.length*(p.keys.length*1)) := by simp
      _ ≤ r*(p.blocks.length*(p.keys.length*packetWidth p.placement.k)) :=
        Nat.mul_le_mul hr1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpacket1))
      _ ≤ N := by simpa only [Nat.one_mul] using hpacket
  have hD : 1 ≤ domainCard s.domains := domainCard_pos _ (hintDomains_nonempty p)
  have hw : 1 ≤ s.width := by
    change 1 ≤ 2*p.placement.k
    rw [hs.dimensions.2]
    have hk := scheduled_k_pos r (by omega)
    omega
  have hK : 1 ≤ maskLeafCount s.incidences.length cap := maskLeafCount_pos _ _
  have hJ : adviceNodeCount s.domains ≤ (N+1)*domainCard s.domains :=
    (preparedAdviceNodeCount_le p).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hd 1))
  have he : s.incidences.length ≤ 3*N := scheduled_incidenceCount_le 1 r r N f hv
  have hV : maskNodeCount s.incidences.length cap ≤ (3*N+1)*maskLeafCount s.incidences.length cap :=
    (maskNodeCount_le _ _).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right he 1))
  have h := prefixVisits_le _ _ _ _ _ N (3*N) hD hw hK hJ hV
  change enumerationCharge r N f ≤ (2*(N+1)+3*N+2)*batchCount 1 r r N f at h
  rw [show 2*(N+1)+3*N+2 = 5*N+4 by omega] at h
  exact h

theorem batchCount_le_consumerAllowance (r N : Nat) (f : GIR.CNF.Formula) :
    batchCount 1 r r N f ≤ consumerAllowance r N f := by
  let s := preparedView (scheduledPrepared 1 r r N f)
  let J := batchCount 1 r r N f
  let P := batchPayload s.width (coordinateWidth 1 r r N f)
    (scheduledBucketExponent 1 r r N f+1) (supportBound 1 r r N f)
  have h : J ≤ (2*P+2)*J := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right J (show 1 ≤ 2*P+2 by omega)
  change J ≤ upperExponent (scheduledCap 1 r r N)+3+
    (1+(2*P+2)*J)+ScheduledStreamInput.timeBound 1 r r N f+
      234*scheduledBucketExponent 1 r r N f+365
  omega

/-- Prefix work has a polynomial multiplier of the already bounded stream
allowance, rather than a new exponential factor. -/
theorem enumerationCharge_le_consumer (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    enumerationCharge r N f ≤ (5*N+4)*consumerAllowance r N f :=
  (enumerationCharge_le r N f hr hv).trans
    (Nat.mul_le_mul_left _ (batchCount_le_consumerAllowance r N f))

/-- A finite polynomial bound on the physical numeric dimensions of
every terminal admitted under the coupled schedule. -/
theorem terminal_dimension_polynomial (C n N m : Nat)
    (hN : N ≤ C*(scheduleScale n)^4*n) (hm : m ≤ 2*N+1) :
    N+m+scheduleWidth n+scheduleRate n+2 ≤ (3*C+5124)*(n+3)^15 := by
  let X := n+3
  let s := scheduleScale n
  have hx : 0 < X := by dsimp [X]; omega
  have hs : s ≤ X := by
    have h := (Nat.log2_le_self ((n+2).log2)).trans (Nat.log2_le_self (n+2))
    unfold s scheduleScale X
    exact max_le (by omega) (by omega)
  have hn : n ≤ X := by dsimp [X]; omega
  have hN' : N ≤ C*X^15 := by
    calc
      _ ≤ C*s^4*n := hN
      _ ≤ C*X^4*X := Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hs 4)) hn
      _ = C*X^5 := by rw [show X^5 = X^4*X by rfl,Nat.mul_assoc]
      _ ≤ C*X^15 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide))
  have hk : scheduleWidth n ≤ 5120*X^15 :=
    (scheduleWidth_le n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 15))
  have hr : scheduleRate n ≤ X^15 := by
    change s^5 ≤ X^15
    exact (Nat.pow_le_pow_left hs 5).trans (Nat.pow_le_pow_right hx (by decide))
  have hpos : 1 ≤ X^15 := Nat.one_le_pow _ _ hx
  have h3 : (3*C)*X^15 = 3*(C*X^15) := by rw [Nat.mul_assoc]
  change N+m+scheduleWidth n+scheduleRate n+2 ≤ (3*C+5124)*X^15
  rw [Nat.add_mul,h3]
  omega

-- Isolate algebra from dependent geographic terms and large literal powers.
-- This avoids reduction of actual preparations while normalizing products.
private theorem mul_power_factor (a b x d e : Nat) :
    a*(b*x^d)^e = (a*b^e)*x^(d*e) := by
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

private theorem combine_power_product (a b x d e y : Nat) :
    (a*x^d)*(b*x^e*y) = (a*b)*x^(d+e)*y := by
  rw [Nat.pow_add]
  ac_rfl

private theorem combine_charge (a x y : Nat) :
    x*y+a*x*y = (a+1)*x*y := by
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
  exact Nat.add_comm _ _

private theorem add_charge (a b : Nat) : a*b+b = (a+1)*b := by
  rw [Nat.add_mul,Nat.one_mul]

private theorem reassociate_charges (a b c d : Nat) :
    a+b+c+d = (a+b)+(c+d) := by omega

private theorem absorb_one (a x y : Nat) (h : 1 ≤ x*y) :
    1+a*x*y ≤ (a+1)*x*y := by
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
  omega

private theorem compose_charge (a b x d e i j : Nat) :
    (a*x^d*2^i)*(b*x^e*2^j) = (a*b)*x^(d+e)*2^(i+j) := by
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

/-- Explicit terminal charges, including a separately verified upper
bound for consuming the generated canonical stream. The input-volume
charge is retained; constructing the physical stream is not assumed free. -/
def geographicCharge (n : Nat) (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) : Nat :=
  let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
  let r := scheduleRate n
  preparationVisits r t.n t.formula+
    ((scheduledBatchReceipts 1 r r t.n t.formula).map Prod.snd).sum+
    enumerationCharge r t.n t.formula+consumerAllowance r t.n t.formula

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem geographicCharge_uniform :
    ∃ K : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)), OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F →
        SparsePriority.select F (scheduleThreshold n) = none →
        geographicCharge n F ≤ K*(n+3)^390*2^(H n) := by
  obtain ⟨C,hC⟩ := terminal_dimensions
  obtain ⟨A,hA,ha⟩ := uniform_totalVisits C
  obtain ⟨B,hB,hb⟩ := CoarseStreamEnvelope.uniform_preloaded_rate C
  let K := 3000*2000^5*(3*C+5124)^25
  let Q := 5*(3*C+5124)+5
  refine ⟨Q*K+1,fun n => A n+B n,sublinearExponent_add hA hB,?_⟩
  intro n F hw ht
  let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
  let r := scheduleRate n
  let X := n+3
  let W := t.n+t.formula.length+scheduleWidth n+r+2
  obtain ⟨hN,hm,hv⟩ := hC n F hw ht
  have hProd := ha n t.n hN t.formula hm hv
  have hCons := hb n t.n hN t.formula hv
  change consumerAllowance r t.n t.formula ≤ 3000*2000^5*W^25*2^(B n) at hCons
  have hW : W ≤ (3*C+5124)*X^15 := terminal_dimension_polynomial C n t.n t.formula.length hN hm
  have hpow : 3000*2000^5*W^25 ≤ K*X^375 := by
    calc
      _ ≤ 3000*2000^5*((3*C+5124)*X^15)^25 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 25)
      _ = K*X^375 := mul_power_factor (3000*2000^5) (3*C+5124) X 15 25
  have hCons' := hCons.trans (Nat.mul_le_mul_right (2^(B n)) hpow)
  have henum := enumerationCharge_le_consumer r t.n t.formula (scheduleRate_ge n) hv
  have hNC : t.n ≤ (3*C+5124)*X^15 := by
    apply Nat.le_trans _ hW
    unfold W
    omega
  have hX15 : 1 ≤ X^15 := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have hfactor : 5*t.n+5 ≤ Q*X^15 := by
    have hm := Nat.mul_le_mul_left 5 hNC
    have h5 : 5 ≤ 5*X^15 := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 5 hX15
    unfold Q
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have hConsEnum : enumerationCharge r t.n t.formula+consumerAllowance r t.n t.formula ≤
      (Q*K)*X^390*2^(B n) := by
    calc
      _ ≤ (5*t.n+4)*consumerAllowance r t.n t.formula+consumerAllowance r t.n t.formula :=
        Nat.add_le_add_right henum _
      _ = (5*t.n+5)*consumerAllowance r t.n t.formula :=
        add_charge (5*t.n+4) (consumerAllowance r t.n t.formula)
      _ ≤ (Q*X^15)*(K*X^375*2^(B n)) := Nat.mul_le_mul hfactor hCons'
      _ = (Q*K)*X^390*2^(B n) := combine_power_product Q K X 15 375 (2^(B n))
  have h1 : 2^(A n) ≤ 2^(A n+B n) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2^(B n) ≤ 2^(A n+B n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hX : 1 ≤ X^390 := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have hProd' : preparationVisits r t.n t.formula+
      ((scheduledBatchReceipts 1 r r t.n t.formula).map Prod.snd).sum ≤
        X^390*2^(A n+B n) := by
    apply hProd.trans
    simpa only [Nat.one_mul] using Nat.mul_le_mul hX h1
  change preparationVisits r t.n t.formula+
      ((scheduledBatchReceipts 1 r r t.n t.formula).map Prod.snd).sum+
      enumerationCharge r t.n t.formula+consumerAllowance r t.n t.formula ≤
        (Q*K+1)*X^390*2^(A n+B n)
  calc
    _ = (preparationVisits r t.n t.formula+
        ((scheduledBatchReceipts 1 r r t.n t.formula).map Prod.snd).sum)+
        (enumerationCharge r t.n t.formula+consumerAllowance r t.n t.formula) :=
          reassociate_charges _ _ _ _
    _ ≤ X^390*2^(A n+B n)+(Q*K)*X^390*2^(A n+B n) :=
      Nat.add_le_add hProd' (hConsEnum.trans (Nat.mul_le_mul_left _ h2))
    _ = (Q*K+1)*X^390*2^(A n+B n) := combine_charge (Q*K) (X^390) (2^(A n+B n))

/-- A terminal bypasses the geographic service for the two trivial cases
handled by terminalRun. One outer visit is charged in either branch. -/
def stateCharge (n : Nat) (s : State n) : Nat :=
  match s.pending with
  | [] => 0
  | node::_ =>
    match SparsePriority.select node.formula (scheduleThreshold n) with
    | some _ => 1
    | none => 1 + if node.formula = ∅ ∨ n = 0 then 0 else geographicCharge n node.formula

/-- Charge the actual successful callback-bearing traversal. The
relation is proof-only: it neither repeats a count during execution
nor changes the selector, callback, or early stopping rule. -/
inductive ChargedVisits {n : Nat} (M : Nat) (leaf : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n) → Option Nat)
    (charge : State n → Nat) : State n → Nat → Nat → Nat → Prop
  | done (s : State n) (hp : s.pending = []) :
      ChargedVisits M leaf charge s 0 s.total 0
  | next {s u : State n} {t c W : Nat} (hne : s.pending ≠ [])
      (hs : stepRun M leaf s = some u)
      (ht : ChargedVisits M leaf charge u t c W) :
      ChargedVisits M leaf charge s (t+1) c (charge s+W)

theorem completedVisits_charged {n : Nat} {M : Nat}
    {leaf : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n) → Option Nat} {s : State n} {v c : Nat}
    (h : CompletedVisits M leaf s v c) (root : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n))
    (hw : OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 root) (hc : CompleteAtWidth M 3 leaf)
    (hd : ∀ e ∈ s.pending, Descendant M root e.depth e.formula)
    (charge : State n → Nat) (B : Nat)
    (hcharge : ∀ u : State n,
      (∀ e ∈ u.pending, Descendant M root e.depth e.formula) → charge u ≤ B) :
    ∃ W, ChargedVisits M leaf charge s v c W ∧ W ≤ v*B := by
  induction h with
  | done s hp => exact ⟨0,.done s hp,by simp⟩
  | @next s u t c hne hs ht ih =>
    have hstep := stepRun_complete_reachable M 3 leaf hc root hw s hd
    have hu : u = step M s := Option.some.inj (hs.symm.trans hstep)
    have hdu : ∀ e ∈ u.pending, Descendant M root e.depth e.formula := by
      rw [hu]
      exact step_descendant M root s hd
    obtain ⟨W,hW,hb⟩ := ih hdu
    refine ⟨charge s+W,.next hne hs hW,?_⟩
    have hh := Nat.add_le_add (hcharge s hd) hb
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_comm] using hh

private theorem stateCharge_bound (n : Nat) (root : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n))
    (hw : OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 root)
    (B : Nat) (hB : ∀ F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n), OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F →
      SparsePriority.select F (scheduleThreshold n) = none → geographicCharge n F ≤ B)
    (s : State n) (hd : ∀ e ∈ s.pending,
      Descendant (scheduleThreshold n) root e.depth e.formula) :
    stateCharge n s ≤ 1+B := by
  unfold stateCharge
  split
  · omega
  · rename_i node rest hp
    have hnode : Descendant (scheduleThreshold n) root node.depth node.formula :=
      hd node (by rw [hp]; simp)
    split
    · omega
    · rename_i ht
      have h := hB node.formula (hnode.widthAtMost hw) ht
      split <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Exact result and a uniform subexponential aggregate charge, on the
same actual completed traversal and its admitted terminal callbacks.
The polynomial prefactor combines the existing DFS visit bound with
the fixed-degree terminal allowance. No cost is inferred from rootFuel. -/
theorem uniform_charged_count :
    ∃ K : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : RawCNF n), (∀ C ∈ F, C.length ≤ 3) →
        let r := scheduleRate n
        let M := scheduleThreshold n
        let leaf := terminalRun (countCanonicalSparsificationLeaf (n:=n) 1 r r)
        let root := SAT.normalize (ExecCNF.formulaSet F)
        ∃ v W : Nat,
          countWithSparsification M 1 r r F = some (rawCount F) ∧
          ChargedVisits M leaf (stateCharge n) (initial root) v (rawCount F) W ∧
          W ≤ K*(n+3)^396*2^(H n) := by
  obtain ⟨A,H,hH,hterminal⟩ := geographicCharge_uniform
  obtain ⟨B,J,hJ,hvisit⟩ := ScheduledDFS.uniform_visit_envelope
  refine ⟨B*(A+1),fun n => J n+H n,sublinearExponent_add hJ hH,?_⟩
  intro n F hw
  let r := scheduleRate n
  let M := scheduleThreshold n
  let leaf := terminalRun (countCanonicalSparsificationLeaf (n:=n) 1 r r)
  let root := SAT.normalize (ExecCNF.formulaSet F)
  let σ : ℚ := 1/(scheduleScale n : ℚ)
  have hs : 0 < scheduleScale n := by have := scheduleScale_ge n; omega
  have hσ : 0 < σ := by unfold σ; positivity
  have hM : SparseBudget.chooseForSigma 3 σ hσ = M :=
    SparseBudget.chooseForSigma_reciprocal 3 (scheduleScale n) hs hσ
  have hr := schedule_parameters_valid n
  obtain ⟨v,hex,hfuel,hTrace,hRate⟩ :=
    countWithSparsification_actual_visit_bound F σ hσ hw 1 r r hr.1 hr.2.1 hr.2.2
  rw [hM] at hex hTrace hRate
  have hRate' : (v : ℝ) ≤
      ((SparseCharging.depthConstant 3 M*n+1 : Nat) : ℝ)^2 *
        (2:ℝ)^((n:ℝ)/scheduleScale n) := by
    have he : (σ:ℝ)*(n:ℝ) = (n:ℝ)/scheduleScale n := by
      simp [σ,div_eq_mul_inv,mul_comm]
    rw [he] at hRate
    exact hRate
  have hv := hvisit n v hRate'
  have hc : CompleteAtWidth M 3 leaf := countSparsificationTerminal_complete_at_width M 1 r r hr.1 hr.2.1 hr.2.2
  have hroot : OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 root :=
    SAT.widthAtMost_of_subset (SAT.normalize_subset _) (formulaSet_width_le F hw)
  have hd : ∀ e ∈ (initial root).pending, Descendant M root e.depth e.formula := by
    intro e he
    simp only [initial,List.mem_singleton] at he
    subst e
    exact .root
  let P := A*(n+3)^390*2^(H n)
  obtain ⟨W,hW,hb⟩ := completedVisits_charged hTrace root hroot hc hd
    (stateCharge n) (1+P) (stateCharge_bound n root hroot P (hterminal n))
  refine ⟨v,W,hex,hW,?_⟩
  have hp : 1 ≤ (n+3)^390*2^(H n) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  have hP : 1+P ≤ (A+1)*(n+3)^390*2^(H n) :=
    absorb_one A ((n+3)^390) (2^(H n)) hp
  calc
    _ ≤ v*(1+P) := hb
    _ ≤ (B*(n+3)^6*2^(J n))*((A+1)*(n+3)^390*2^(H n)) :=
      Nat.mul_le_mul hv hP
    _ = (B*(A+1))*(n+3)^396*2^(J n+H n) :=
      compose_charge B (A+1) (n+3) 6 390 (J n) (H n)

#print axioms enumerationCharge_le
#print axioms enumerationCharge_le_consumer
#print axioms normalized_rows_le
#print axioms reduced_terminal_rows_le
#print axioms terminal_dimensions
#print axioms terminal_dimension_polynomial
#print axioms geographicCharge_uniform
#print axioms completedVisits_charged
#print axioms stateCharge_bound
#print axioms uniform_charged_count
end GIR.Complexity.Mathematical.UniformCount
