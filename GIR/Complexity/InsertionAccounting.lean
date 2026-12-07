import GIR.Algebra.PolynomialSupport

/-! Count key comparisons in the actual sparse insertion and multiplication
loops. Receipts count structural operations, not arbitrary-size arithmetic. -/
namespace GIR.Complexity
open GIR.Counting

/-- One key equality test per nonempty node visited. -/
def insertTermRun (e : Exponent) (c : Int) : Poly → Poly × Nat
  | [] => (if c == 0 then [] else [(e,c)], 0)
  | (f,v)::rest =>
    if e == f then (if c+v == 0 then rest else (e,c+v)::rest, 1)
    else let r := insertTermRun e c rest
         ((f,v)::r.1,r.2+1)

theorem insertTermRun_value_eq (e : Exponent) (c : Int) (p : Poly) :
    (insertTermRun e c p).1 = insertTerm e c p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    simp only [insertTermRun,insertTerm]
    split <;> simp_all

theorem insertTermRun_comparisons_le_length (e : Exponent) (c : Int) (p : Poly) :
    (insertTermRun e c p).2 ≤ p.length := by
  induction p with
  | nil => simp [insertTermRun]
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    simp only [insertTermRun,List.length_cons]
    split <;> simp_all

/-- Accumulate the receipts for one row of the actual nested multiplication. -/
def mulRowRun (e : Exponent) (c : Int) : Poly → Poly → Poly × Nat
  | [], acc => (acc,0)
  | (f,v)::q, acc =>
    let r := insertTermRun (List.zipWith (·+·) e f) (c*v) acc
    let s := mulRowRun e c q r.1
    (s.1,r.2+s.2)

def mulFoldRun (q : Poly) : Poly → Poly → Poly × Nat
  | [], acc => (acc,0)
  | (e,c)::p, acc =>
    let r := mulRowRun e c q acc
    let s := mulFoldRun q p r.1
    (s.1,r.2+s.2)

def mulRun (p q : Poly) : Poly × Nat := mulFoldRun q p []

theorem mulRowRun_value_eq (e : Exponent) (c : Int) (q acc : Poly) :
    (mulRowRun e c q acc).1 = q.foldl (fun a (f,v) =>
      insertTerm (List.zipWith (·+·) e f) (c*v) a) acc := by
  induction q generalizing acc with
  | nil => rfl
  | cons t q ih =>
    rcases t with ⟨f,v⟩
    simp only [mulRowRun,List.foldl_cons,ih,insertTermRun_value_eq]

theorem mulFoldRun_value_eq (p q acc : Poly) :
    (mulFoldRun q p acc).1 = p.foldl (fun a (e,c) =>
      q.foldl (fun b (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) b) a) acc := by
  induction p generalizing acc with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    simp only [mulFoldRun,List.foldl_cons,ih,mulRowRun_value_eq]

theorem mulRun_value_eq (p q : Poly) : (mulRun p q).1 = mul p q :=
  mulFoldRun_value_eq p q []

/-- A preserved physical-list invariant controls every scan, not merely the
final product. The invariant must hold for the initial accumulator and
all emitted key insertions. -/
theorem mulRowRun_invariant_and_comparisons_le (Q : Poly → Prop) (S : Nat)
    (hsize : ∀ a, Q a → a.length ≤ S)
    (e : Exponent) (c : Int) (q acc : Poly) (ha : Q acc)
    (hstep : ∀ t ∈ q, ∀ a, Q a → Q (insertTerm (List.zipWith (·+·) e t.1) (c*t.2) a)) :
    Q (mulRowRun e c q acc).1 ∧ (mulRowRun e c q acc).2 ≤ q.length*S := by
  induction q generalizing acc with
  | nil => exact ⟨ha, by simp [mulRowRun]⟩
  | cons t q ih =>
    rcases t with ⟨f,v⟩
    let r := insertTermRun (List.zipWith (·+·) e f) (c*v) acc
    have hr : Q r.1 := by
      rw [show r.1 = insertTerm (List.zipWith (·+·) e f) (c*v) acc from insertTermRun_value_eq _ _ _]
      exact hstep (f,v) (by simp) acc ha
    obtain ⟨hv,hcost⟩ := ih r.1 hr (fun t ht a h => hstep t (List.mem_cons_of_mem _ ht) a h)
    have hi : r.2 ≤ S := Nat.le_trans (insertTermRun_comparisons_le_length _ _ _) (hsize acc ha)
    change Q (mulRowRun e c q r.1).1 ∧ r.2+(mulRowRun e c q r.1).2 ≤ (q.length+1)*S
    refine ⟨hv,?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem mulFoldRun_invariant_and_comparisons_le (Q : Poly → Prop) (S : Nat)
    (hsize : ∀ a, Q a → a.length ≤ S)
    (p q acc : Poly) (ha : Q acc)
    (hstep : ∀ t ∈ p, ∀ v ∈ q, ∀ a, Q a →
      Q (insertTerm (List.zipWith (·+·) t.1 v.1) (t.2*v.2) a)) :
    Q (mulFoldRun q p acc).1 ∧ (mulFoldRun q p acc).2 ≤ p.length*(q.length*S) := by
  induction p generalizing acc with
  | nil => exact ⟨ha, by simp [mulFoldRun]⟩
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    let r := mulRowRun e c q acc
    obtain ⟨hr,hrow⟩ := mulRowRun_invariant_and_comparisons_le Q S hsize e c q acc ha
      (fun v hv a h => hstep (e,c) (by simp) v hv a h)
    obtain ⟨hv,hcost⟩ := ih r.1 hr (fun t ht v hv a h => hstep t (List.mem_cons_of_mem _ ht) v hv a h)
    change Q (mulFoldRun q p r.1).1 ∧ r.2+(mulFoldRun q p r.1).2 ≤ (p.length+1)*(q.length*S)
    refine ⟨hv,?_⟩
    change r.2 ≤ q.length*S at hrow
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Instantiate the recovered key-universe invariant at every insertion.
Input duplicate keys are permitted; the fresh accumulator is duplicate-free. -/
theorem mulRun_comparisons_le_boundedSupport (u D E : Nat) (p q : Poly)
    (hp : KeysWithin (BoundedKey u D) p) (hq : KeysWithin (BoundedKey u E) q) :
    (mulRun p q).2 ≤ p.length * (q.length * (D+E+1)^u) := by
  let Q : Poly → Prop := fun a => (keys a).Nodup ∧ KeysWithin (BoundedKey u (D+E)) a
  have hsize : ∀ a, Q a → a.length ≤ (D+E+1)^u :=
    fun a h => bounded_support_length_le u (D+E) a h.1 h.2
  have hinit : Q [] := by simp [Q, keys, KeysWithin]
  have hstep : ∀ t ∈ p, ∀ v ∈ q, ∀ a, Q a →
      Q (insertTerm (List.zipWith (·+·) t.1 v.1) (t.2*v.2) a) := by
    intro t ht v hv a ha
    have he := hp t.1 (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hf := hq v.1 (List.mem_map.mpr ⟨v, hv, rfl⟩)
    exact ⟨keys_insert_nodup _ _ _ ha.1,
      keysWithin_insert _ _ _ _ (boundedKey_zip u D E _ _ he hf) ha.2⟩
  exact (mulFoldRun_invariant_and_comparisons_le Q _ hsize p q [] hinit hstep).2

/-- Cubic support bound on key comparisons, not binary machine time. -/
theorem mulRun_comparisons_le_support_cube (u D E : Nat) (p q : Poly)
    (hp : KeysWithin (BoundedKey u D) p) (hq : KeysWithin (BoundedKey u E) q)
    (hpn : (keys p).Nodup) (hqn : (keys q).Nodup) :
    (mulRun p q).2 ≤ ((D+E+1)^u)^3 := by
  have hp' := bounded_support_length_le u D p hpn hp
  have hq' := bounded_support_length_le u E q hqn hq
  have hD : (D+1)^u ≤ (D+E+1)^u := Nat.pow_le_pow_left (by omega) _
  have hE : (E+1)^u ≤ (D+E+1)^u := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ p.length * (q.length * (D+E+1)^u) := mulRun_comparisons_le_boundedSupport u D E p q hp hq
    _ ≤ (D+E+1)^u * ((D+E+1)^u * (D+E+1)^u) :=
      Nat.mul_le_mul (hp'.trans hD) (Nat.mul_le_mul_right _ (hq'.trans hE))
    _ = _ := by ring

#print axioms insertTermRun_value_eq
#print axioms insertTermRun_comparisons_le_length
#print axioms mulRun_value_eq
#print axioms mulRowRun_invariant_and_comparisons_le
#print axioms mulFoldRun_invariant_and_comparisons_le
#print axioms mulRun_comparisons_le_boundedSupport
#print axioms mulRun_comparisons_le_support_cube

-- Cancellation, search miss, and a repeated key in the product.
example : insertTermRun [1] (-7) [([1],7),([0],3)] = ([([0],3)],1) := by decide
example : (insertTermRun [2] 1 [([1],7),([0],3)]).2 = 2 := by decide
example : mulRun [([0],1),([1],1)] [([0],1),([1],-1)] = ([([0],1),([2],-1)],4) := by decide
end GIR.Complexity
