import GIR.Algebra.Polynomial

/-! Fixed-width binary keys and charged list traversals. Source-level
cells/bits are counted; finite-alphabet machine execution is separate. -/
namespace GIR.Complexity
open GIR.Counting

def encodeCoord : Nat → Nat → List Bool
  | 0, _ => []
  | b+1, n => (n % 2 == 1) :: encodeCoord b (n/2)

def decodeCoord : List Bool → Nat
  | [] => 0
  | a::as => (if a then 1 else 0) + 2*decodeCoord as

theorem encodeCoord_length (b n : Nat) : (encodeCoord b n).length = b := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih => simp [encodeCoord, ih]

theorem decode_encodeCoord (b n : Nat) (h : n < 2^b) :
    decodeCoord (encodeCoord b n) = n := by
  induction b generalizing n with
  | zero => simp [encodeCoord,decodeCoord] at *; omega
  | succ b ih =>
    have hd : n/2 < 2^b := by rw [Nat.pow_succ] at h; omega
    simp only [encodeCoord, decodeCoord, ih _ hd]
    split <;> simp_all <;> omega

def encodeKey (b : Nat) (e : Exponent) : List (List Bool) := e.map (encodeCoord b)
def decodeKey (w : List (List Bool)) : Exponent := w.map decodeCoord

theorem decode_encodeKey (b : Nat) (e : Exponent) (h : ∀ n ∈ e, n < 2^b) :
    decodeKey (encodeKey b e) = e := by
  induction e with
  | nil => rfl
  | cons n ns ih =>
    simp only [encodeKey,decodeKey,List.map_cons]
    rw [decode_encodeCoord b n (h n (by simp))]
    exact congrArg (List.cons n) (ih (fun v hv => h v (by simp [hv])))

theorem encodeKey_injective_on (b : Nat) (e f : Exponent)
    (he : ∀ n ∈ e, n < 2^b) (hf : ∀ n ∈ f, n < 2^b) :
    encodeKey b e = encodeKey b f ↔ e = f := by
  constructor
  · intro h
    have hh := congrArg decodeKey h
    rwa [decode_encodeKey b e he, decode_encodeKey b f hf] at hh
  · intro h; rw [h]

/-- A framed bit sequence uses one separator per coordinate and a final
terminator. This is the payload size for the nested key, not a heap bound. -/
def keyCells (w : List (List Bool)) : Nat :=
  w.foldr (fun xs s => xs.length+1+s) 1

theorem encodeKey_cells (b : Nat) (e : Exponent) :
    keyCells (encodeKey b e) = (b+1)*e.length+1 := by
  induction e with
  | nil => simp [keyCells,encodeKey]
  | cons n ns ih =>
    change (encodeCoord b n).length+1+keyCells (encodeKey b ns) = (b+1)*(ns.length+1)+1
    rw [encodeCoord_length, ih, Nat.mul_succ]
    omega

/-- Equality receipt: terminal shape test and one charged bit per visited
pair. A mismatch exits immediately. -/
def bitEqReceipt : List Bool → List Bool → Bool × Nat
  | [], [] => (true,1)
  | [], _::_ | _::_, [] => (false,1)
  | a::as, b::bs => if a == b then
      let r := bitEqReceipt as bs
      (r.1,r.2+1)
    else (false,1)

theorem bitEqReceipt_value (xs ys : List Bool) :
    (bitEqReceipt xs ys).1 = (xs == ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs => cases a <;> cases b <;> simp [bitEqReceipt,ih]

theorem bitEqReceipt_cost (xs ys : List Bool) :
    (bitEqReceipt xs ys).2 ≤ xs.length+1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [bitEqReceipt]
  | cons a as ih =>
    cases ys with
    | nil => simp [bitEqReceipt]
    | cons b bs =>
      have h := ih bs
      simp only [bitEqReceipt,List.length_cons]
      split <;> simp only <;> omega

/-- The nested key scan charges bit comparisons and each coordinate-frame
visit, including the terminal shape test. -/
def keyEqReceipt : List (List Bool) → List (List Bool) → Bool × Nat
  | [], [] => (true,1)
  | [], _::_ | _::_, [] => (false,1)
  | a::as, b::bs =>
    let h := bitEqReceipt a b
    if h.1 then
      let t := keyEqReceipt as bs
      (t.1,h.2+1+t.2)
    else (false,h.2+1)

theorem keyEqReceipt_value (xs ys : List (List Bool)) :
    (keyEqReceipt xs ys).1 = (xs == ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      change (keyEqReceipt (a::as) (b::bs)).1 = List.beq (a::as) (b::bs)
      rw [List.beq_cons_cons]
      simp only [keyEqReceipt, bitEqReceipt_value]
      cases h : (a == b) <;> simp [ih]
      rfl

theorem encodedKeyEq_value (b : Nat) (e f : Exponent)
    (he : ∀ n ∈ e, n < 2^b) (hf : ∀ n ∈ f, n < 2^b) :
    (keyEqReceipt (encodeKey b e) (encodeKey b f)).1 = (e == f) := by
  rw [keyEqReceipt_value]
  by_cases h : e = f
  · simp [h]
  · have hn : encodeKey b e ≠ encodeKey b f := fun hh => h ((encodeKey_injective_on b e f he hf).mp hh)
    rw [beq_eq_false_iff_ne.mpr hn, beq_eq_false_iff_ne.mpr h]

theorem encodedKeyEq_cost (b : Nat) (e f : Exponent) :
    (keyEqReceipt (encodeKey b e) (encodeKey b f)).2 ≤ (b+2)*e.length+1 := by
  induction e generalizing f with
  | nil => cases f <;> exact Nat.le_refl _
  | cons n ns ih =>
    cases f with
    | nil => simp [encodeKey,keyEqReceipt]
    | cons m ms =>
      have h := bitEqReceipt_cost (encodeCoord b n) (encodeCoord b m)
      rw [encodeCoord_length] at h
      have ht := ih ms
      unfold encodeKey at ht
      simp only [encodeKey,List.map_cons,keyEqReceipt,List.length_cons,Nat.mul_succ]
      split <;> simp only <;> omega

/-- Sequential lookup follows the actual list representation. The charge
is visited cons/nil nodes, not the cost of the binary index decrement. -/
def lookupReceipt : List α → Nat → Option α × Nat
  | [], _ => (none,1)
  | a::_, 0 => (some a,1)
  | _::as, i+1 => let r := lookupReceipt as i; (r.1,r.2+1)

theorem lookupReceipt_value (xs : List α) (i : Nat) :
    (lookupReceipt xs i).1 = xs[i]? := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons a as ih => cases i <;> simp [lookupReceipt,ih]

theorem lookupReceipt_cost (xs : List α) (i : Nat) :
    (lookupReceipt xs i).2 ≤ xs.length+1 ∧ (lookupReceipt xs i).2 ≤ i+1 := by
  induction xs generalizing i with
  | nil => simp [lookupReceipt]
  | cons a as ih =>
    cases i with
    | zero => simp [lookupReceipt]
    | succ i =>
      have h := ih i
      simp only [lookupReceipt,List.length_cons]
      omega

example : decodeKey (encodeKey 3 [0,7,2]) = [0,7,2] := by decide
example : (keyEqReceipt (encodeKey 3 [2,7]) (encodeKey 3 [2,6])).1 = false := by decide
example : lookupReceipt [10,20,30] 3 = (none,4) := by decide

#print axioms encodeCoord_length
#print axioms decode_encodeCoord
#print axioms decode_encodeKey
#print axioms encodeKey_injective_on
#print axioms encodeKey_cells
#print axioms bitEqReceipt_value
#print axioms bitEqReceipt_cost
#print axioms keyEqReceipt_value
#print axioms encodedKeyEq_value
#print axioms encodedKeyEq_cost
#print axioms lookupReceipt_value
#print axioms lookupReceipt_cost
/-- Term storage uses a fixed-width magnitude slot and an explicit sign.
It is a bounded storage representation, not a replacement for SignedWord's
canonical arithmetic representation. -/
def encodeTerm (b B : Nat) (t : Exponent × Int) : List (List Bool) × Bool × List Bool :=
  (encodeKey b t.1, decide (t.2 < 0), encodeCoord B t.2.natAbs)

def decodeTerm (t : List (List Bool) × Bool × List Bool) : Exponent × Int :=
  (decodeKey t.1, if t.2.1 then -(decodeCoord t.2.2 : Int) else (decodeCoord t.2.2 : Int))

theorem decode_encodeTerm (b B : Nat) (t : Exponent × Int)
    (he : ∀ n ∈ t.1, n < 2^b) (hc : t.2.natAbs < 2^B) :
    decodeTerm (encodeTerm b B t) = t := by
  rcases t with ⟨e,c⟩
  simp only [encodeTerm,decodeTerm,decode_encodeKey b e he,decode_encodeCoord B c.natAbs hc,decide_eq_true_eq]
  cases c <;> simp <;> omega

/-- Count a key frame, a sign, a coefficient slot and one term separator.
One final terminator is included for the complete polynomial. -/
def termCells (t : List (List Bool) × Bool × List Bool) : Nat := keyCells t.1+1+t.2.2.length+1

def polyCells (ts : List (List (List Bool) × Bool × List Bool)) : Nat :=
  ts.foldr (fun t n => termCells t+n) 1

theorem encodeTerm_cells (b B : Nat) (t : Exponent × Int) :
    termCells (encodeTerm b B t) = (b+1)*t.1.length+B+3 := by
  simp [termCells,encodeTerm,encodeKey_cells,encodeCoord_length]
  omega

theorem encodePoly_cells (b B u : Nat) (p : Poly)
    (h : ∀ t ∈ p, t.1.length ≤ u) :
    polyCells (p.map (encodeTerm b B)) ≤ ((b+1)*u+B+3)*p.length+1 := by
  induction p with
  | nil => simp [polyCells]
  | cons t ts ih =>
    have ht := h t (by simp)
    have hr := ih (fun z hz => h z (by simp [hz]))
    have hm := Nat.mul_le_mul_left (b+1) ht
    change termCells (encodeTerm b B t)+polyCells (ts.map (encodeTerm b B)) ≤
      ((b+1)*u+B+3)*(ts.length+1)+1
    rw [encodeTerm_cells,Nat.mul_succ]
    omega

theorem decode_encodePoly (b B : Nat) (p : Poly)
    (h : ∀ t ∈ p, (∀ n ∈ t.1, n < 2^b) ∧ t.2.natAbs < 2^B) :
    (p.map (encodeTerm b B)).map decodeTerm = p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have ht := h t (by simp)
    simp only [List.map_cons,decode_encodeTerm b B t ht.1 ht.2]
    exact congrArg (List.cons t) (ih (fun z hz => h z (by simp [hz])))

/-- Actual insertion branches, with encoded equality replacing Nat-list
BEq. The charge includes visited list nodes and comparison receipts;
coefficient arithmetic, constructing encodings and copying are separate. -/
def encodedInsertReceipt (b : Nat) (e : Exponent) (c : Int) : Poly → Poly × Nat
  | [] => (if c == 0 then [] else [(e,c)],1)
  | (f,v)::rest =>
    let h := keyEqReceipt (encodeKey b e) (encodeKey b f)
    if h.1 then (if c+v == 0 then rest else (e,c+v)::rest,h.2+1)
    else let t := encodedInsertReceipt b e c rest; ((f,v)::t.1,h.2+1+t.2)

theorem encodedInsertReceipt_value (b : Nat) (e : Exponent) (c : Int) (p : Poly)
    (he : ∀ n ∈ e, n < 2^b) (hp : ∀ t ∈ p, ∀ n ∈ t.1, n < 2^b) :
    (encodedInsertReceipt b e c p).1 = insertTerm e c p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨f,v⟩
    have hf := hp (f,v) (by simp)
    have hi := ih (fun t ht => hp t (by simp [ht]))
    simp only [encodedInsertReceipt,insertTerm,encodedKeyEq_value b e f he hf]
    split <;> simp [hi]

theorem encodedInsertReceipt_cost (b : Nat) (e : Exponent) (c : Int) (p : Poly) :
    (encodedInsertReceipt b e c p).2 ≤ ((b+2)*e.length+2)*(p.length+1) := by
  induction p with
  | nil => simp [encodedInsertReceipt]
  | cons t ts ih =>
    rcases t with ⟨f,v⟩
    have h := encodedKeyEq_cost b e f
    rw [Nat.mul_succ] at ih
    simp only [encodedInsertReceipt,List.length_cons,Nat.mul_succ]
    split <;> simp only <;> omega

example : decodeTerm (encodeTerm 3 4 ([7,2],-9)) = ([7,2],-9) := by decide
example : (encodedInsertReceipt 3 [2] (-3) [([1],1),([2],3)]).1 = [([1],1)] := by decide
example : (encodedInsertReceipt 3 [2] 4 [([1],1)]).1 = [([1],1),([2],4)] := by decide

#print axioms decode_encodeTerm
#print axioms encodeTerm_cells
#print axioms encodePoly_cells
#print axioms decode_encodePoly
#print axioms encodedInsertReceipt_value
#print axioms encodedInsertReceipt_cost
end GIR.Complexity
