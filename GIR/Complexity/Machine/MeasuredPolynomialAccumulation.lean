import GIR.Complexity.Machine.MeasuredPolynomialProduct

/-! Actual signed polynomial accumulation, reusing the qualified measured
row rather than adding another arithmetic machine. The caller supplies
the physical reversed unit term (zero exponent vector, sign ±1); its
runtime generation is a separate charged operation. No assumption that
all coefficients are nonzero. -/
namespace GIR.Complexity.MeasuredPolynomialAccumulation
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding BatchVolumeArithmetic
open MeasuredPolynomialFold (Term encodeTerm pairStep rowStep)
open PairReplay (Data Code)

def unit (W : Nat) (z : Int) : Term := (List.replicate W 0,z)
def scaled (z : Int) (q : Poly) : Poly := q.map fun t => (t.1,z*t.2)
def command : Code := MeasuredPolynomialProduct.row

theorem zip_zero (xs : Exponent) :
    List.zipWith (·+·) (List.replicate xs.length 0) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ,ih]

theorem row_value (W : Nat) (z : Int) (q a : Poly)
    (hw : ∀ t ∈ q, t.1.length = W) :
    rowStep q a (unit W z) = add a (scaled z q) := by
  induction q generalizing a with
  | nil => rfl
  | cons t q ih =>
    have ht := hw t (by simp)
    have hkey : List.zipWith (·+·) (List.replicate W 0) t.1 = t.1 := by
      rw [← ht]
      exact zip_zero t.1
    have hstep : pairStep (unit W z) a t = insertTerm t.1 (z*t.2) a := by
      unfold pairStep unit
      rw [hkey]
    change rowStep q (pairStep (unit W z) a t) (unit W z) =
      add (insertTerm t.1 (z*t.2) a) (scaled z q)
    rw [hstep]
    exact ih _ (fun v hv => hw v (List.mem_cons_of_mem _ hv))

theorem scaled_keys (z : Int) (q : Poly) : keys (scaled z q) = keys q := by
  simp [keys,scaled,List.map_map,Function.comp_def]

theorem scaled_mass (z : Int) (q : Poly) (hz : z.natAbs = 1) :
    coefficientMass (scaled z q) = coefficientMass q := by
  induction q with
  | nil => rfl
  | cons t q ih =>
    rcases t with ⟨e,c⟩
    change (z*c).natAbs + coefficientMass (scaled z q) = c.natAbs + coefficientMass q
    rw [Int.natAbs_mul,hz,Nat.one_mul,ih]

theorem prefix_bounds (W D B : Nat) (z : Int) (p q pre : Poly)
    (hz : z.natAbs = 1) (hp : KeysWithin (BoundedKey W D) p)
    (hn : (keys p).Nodup) (hq : KeysWithin (BoundedKey W D) q)
    (hm : coefficientMass p+coefficientMass q ≤ 2^B)
    (v : Term) (rest : Poly) (hs : q = pre++v::rest) :
    let a := pre.foldl (pairStep (unit W z)) p
    (∀ t ∈ a, t.2.natAbs ≤ 2^B) ∧
    (∀ t ∈ a, (encodeTerm t).length ≤ termPayload W (upperExponent D+1) (B+1)) ∧
    a.length ≤ (D+1)^W := by
  have hpre : KeysWithin (BoundedKey W D) pre := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    exact hq _ (List.mem_map.mpr ⟨t,by rw [hs]; exact List.mem_append.mpr (Or.inl ht),rfl⟩)
  have hscaled : KeysWithin (BoundedKey W D) (scaled z pre) := by
    intro e he
    rw [scaled_keys] at he
    exact hpre e he
  have hwidth : ∀ t ∈ pre, t.1.length = W := by
    intro t ht
    exact (hpre _ (List.mem_map.mpr ⟨t,ht,rfl⟩)).1
  have hval : pre.foldl (pairStep (unit W z)) p = add p (scaled z pre) :=
    row_value W z pre p hwidth
  have hmass : coefficientMass pre ≤ coefficientMass q := by
    have ht : q.take pre.length = pre := by rw [hs]; simp
    rw [← ht]
    exact PrefixPolynomialStorage.mass_take_le q pre.length
  have hsum := coefficientMass_add p (scaled z pre)
  rw [scaled_mass z pre hz] at hsum
  dsimp only
  rw [hval]
  exact PrefixAdmission.accumulator_bounds W D B _
    (keysWithin_add _ _ _ hp hscaled) (keys_add_nodup _ _ hn)
    (hsum.trans (by omega))

def allowance (W D B Q : Nat) : Nat :=
  let H := upperExponent D
  let A := TermProductPreparation.inputWidth H W B
  let L := termPayload W (H+1) (B+1)
  let K := 1+(2*(H+2)+2)*W
  MeasuredPolynomialProduct.rowAllowance A
    (PairReplay.allowance H W B B L K ((D+1)^W) A) Q

theorem command_eval (W D B : Nat) (z : Int) (p q : Poly) (base : Data)
    (hbase : MeasuredPolynomialProduct.ready q base p)
    (hz : z.natAbs = 1) (hp : KeysWithin (BoundedKey W D) p)
    (hn : (keys p).Nodup) (hq : KeysWithin (BoundedKey W D) q)
    (hm : coefficientMass p+coefficientMass q ≤ 2^B)
    (tail : List Bool) :
    ∃ n e, n ≤ allowance W D B q.length ∧
      MeasuredPolynomialProduct.ready q e (add p (scaled z q)) ∧
      Eval command n
        (RecordPrograms.state PairReplay.outer base false true false tail
          (encodeTerm (unit W z)).reverse)
        (RecordPrograms.state PairReplay.outer e false true false tail []) := by
  let H := upperExponent D
  let A := TermProductPreparation.inputWidth H W B
  let L := termPayload W (H+1) (B+1)
  let K := 1+(2*(H+2)+2)*W
  have hw : (unit W z).1.length = W := by simp [unit]
  have hx : ∀ x ∈ (unit W z).1, x ≤ 2^H := by
    intro x hx
    have he : x = 0 := List.eq_of_mem_replicate hx
    simp [he]
  have hc : (unit W z).2.natAbs ≤ 2^B := by
    change z.natAbs ≤ 2^B
    rw [hz]
    have h : 0 < (2:Nat)^B := by positivity
    omega
  have hA := TermProductPreparation.inputWidth_le H W B
    (unit W z).1 (unit W z).2 (Nat.le_of_eq hw) hx hc
  have hterms : ∀ t ∈ q, t.1.length = W ∧
      (∀ x ∈ t.1, x ≤ 2^H) ∧ t.2.natAbs ≤ 2^B := by
    intro t ht
    have he := hq _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    exact ⟨he.1,fun x hx => (he.2 x hx).trans (le_two_pow_upperExponent D),
      (storedCoefficient_le_mass q t.1 t.2 ht).trans (by omega)⟩
  have hu : ∀ t ∈ q, (unit W z).1.length = t.1.length ∧
      (∀ y ∈ t.1, y ≤ 2^H) ∧ t.2.natAbs ≤ 2^B ∧
      ((unit W z).2*t.2).natAbs ≤ 2^B ∧
      (InsertionKeyMachine.keyPayload
        (List.zipWith (·+·) (unit W z).1 t.1)).length ≤ K := by
    intro t ht
    obtain ⟨hwt,hxt,hct⟩ := hterms t ht
    have he := hw.trans hwt.symm
    refine ⟨he,hxt,hct,?_,?_⟩
    · change (z*t.2).natAbs ≤ 2^B
      simpa [Int.natAbs_mul,hz] using hct
    · exact TermProductPreparation.productKeyWidth_le H W (unit W z).1 t.1
        he (Nat.le_of_eq hw) hx hxt
  have hwidth : ∀ t ∈ q, (encodeTerm t).length ≤ A := by
    intro t ht
    obtain ⟨hwt,hxt,hct⟩ := hterms t ht
    exact TermProductPreparation.inputWidth_le H W B t.1 t.2 (Nat.le_of_eq hwt) hxt hct
  obtain ⟨n,e,ht,he,hrun⟩ := MeasuredPolynomialProduct.row_eval H W B B L K
    ((D+1)^W) A (unit W z) q p base hbase tail (Nat.le_of_eq hw)
      hx hc hA hu hwidth (fun pre v rest hs => prefix_bounds W D B z p q pre hz hp hn hq hm v rest hs)
  rw [row_value W z q p (fun t ht => (hterms t ht).1)] at he
  exact ⟨n,e,ht,he,hrun⟩

#print axioms row_value
#print axioms scaled_mass
#print axioms prefix_bounds
#print axioms command_eval
end GIR.Complexity.MeasuredPolynomialAccumulation
