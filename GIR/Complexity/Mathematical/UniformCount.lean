import GIR.Complexity.Mathematical.Section46
import GIR.Complexity.Mathematical.EnumerationEnvelope
import GIR.Complexity.Enumeration.EnumerationPrefixes
import GIR.Complexity.Composition.CoarseStreamEnvelope
import GIR.Complexity.Asymptotics.ScheduledVisitBounds
import GIR.Results.ExactSparsification

/-! Mathematical terminal dimension and geographic resource envelopes. The typed PolyT traversal supplies execution correctness and runtime. -/
namespace GIR.Complexity.Mathematical.UniformCount
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval GIR.SAT.Sparsification
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open Section46 PreparedBatchProduction DisjointBranch
open ScheduledBatchVolume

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

def dimensionAllowance (r N : Nat) (f : GIR.CNF.Formula) : Nat :=
  CoarseStreamEnvelope.dimensionAllowance 1 r r N f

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

theorem batchCount_le_dimensionAllowance (r N : Nat) (f : GIR.CNF.Formula) :
    batchCount 1 r r N f ≤ dimensionAllowance r N f := by
  unfold dimensionAllowance CoarseStreamEnvelope.dimensionAllowance CoarseStreamEnvelope.common
  omega

/-- Prefix work has a polynomial multiplier of the already bounded dimension
allowance, rather than a new exponential factor. -/
theorem enumerationCharge_le_dimensions (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    enumerationCharge r N f ≤ (5*N+4)*dimensionAllowance r N f :=
  (enumerationCharge_le r N f hr hv).trans
    (Nat.mul_le_mul_left _ (batchCount_le_dimensionAllowance r N f))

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
bound for the mathematical dimensions. This is not an operational runtime
bound; the canonical PolyT execution theorem supplies that separately. -/
def geographicCharge (n : Nat) (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) : Nat :=
  let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
  let r := scheduleRate n
  preparationVisits r t.n t.formula+
    ((scheduledBatchReceipts 1 r r t.n t.formula).map Prod.snd).sum+
    enumerationCharge r t.n t.formula+dimensionAllowance r t.n t.formula

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem geographicCharge_uniform :
    ∃ K : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)), OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F →
        SparsePriority.select F (scheduleThreshold n) = none →
        geographicCharge n F ≤ K*(n+3)^390*2^(H n) := by
  obtain ⟨C,hC⟩ := terminal_dimensions
  obtain ⟨A,hA,ha⟩ := uniform_totalVisits C
  obtain ⟨B,hB,hb⟩ := CoarseStreamEnvelope.uniform_dimension_rate C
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
  change dimensionAllowance r t.n t.formula ≤ 2000*W^5*2^(B n) at hCons
  have hWpos : 1 ≤ W := by unfold W; omega
  have hsmall : 2000*W^5 ≤ 3000*2000^5*W^25 := by
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hWpos (by decide))
  have hCons := hCons.trans (Nat.mul_le_mul_right (2^(B n)) hsmall)
  have hW : W ≤ (3*C+5124)*X^15 := terminal_dimension_polynomial C n t.n t.formula.length hN hm
  have hpow : 3000*2000^5*W^25 ≤ K*X^375 := by
    calc
      _ ≤ 3000*2000^5*((3*C+5124)*X^15)^25 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 25)
      _ = K*X^375 := mul_power_factor (3000*2000^5) (3*C+5124) X 15 25
  have hCons' := hCons.trans (Nat.mul_le_mul_right (2^(B n)) hpow)
  have henum := enumerationCharge_le_dimensions r t.n t.formula (scheduleRate_ge n) hv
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
  have hConsEnum : enumerationCharge r t.n t.formula+dimensionAllowance r t.n t.formula ≤
      (Q*K)*X^390*2^(B n) := by
    calc
      _ ≤ (5*t.n+4)*dimensionAllowance r t.n t.formula+dimensionAllowance r t.n t.formula :=
        Nat.add_le_add_right henum _
      _ = (5*t.n+5)*dimensionAllowance r t.n t.formula :=
        add_charge (5*t.n+4) (dimensionAllowance r t.n t.formula)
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
      enumerationCharge r t.n t.formula+dimensionAllowance r t.n t.formula ≤
        (Q*K+1)*X^390*2^(A n+B n)
  calc
    _ = (preparationVisits r t.n t.formula+
        ((scheduledBatchReceipts 1 r r t.n t.formula).map Prod.snd).sum)+
        (enumerationCharge r t.n t.formula+dimensionAllowance r t.n t.formula) :=
          reassociate_charges _ _ _ _
    _ ≤ X^390*2^(A n+B n)+(Q*K)*X^390*2^(A n+B n) :=
      Nat.add_le_add hProd' (hConsEnum.trans (Nat.mul_le_mul_left _ h2))
    _ = (Q*K+1)*X^390*2^(A n+B n) := combine_charge (Q*K) (X^390) (2^(A n+B n))

#print axioms enumerationCharge_le
#print axioms enumerationCharge_le_dimensions
#print axioms normalized_rows_le
#print axioms reduced_terminal_rows_le
#print axioms terminal_dimensions
#print axioms terminal_dimension_polynomial
#print axioms geographicCharge_uniform
end GIR.Complexity.Mathematical.UniformCount
