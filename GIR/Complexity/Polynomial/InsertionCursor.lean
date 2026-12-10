import GIR.Algebra.Polynomial

/-! Tail-recursive insertion specification, suitable for the record cursor.
The prefix contains only inspected nonmatching terms. The uninspected suffix
is preserved verbatim, including duplicate keys or zero coefficients. -/
namespace GIR.Complexity.InsertionCursor
open GIR.Algebra

def scan (e : Exponent) (c : Int) (rev : Poly) : Poly → Poly
  | [] => rev.reverse ++ (if c == 0 then [] else [(e,c)])
  | (f,v)::rest =>
    if e == f then rev.reverse ++ (if c+v == 0 then rest else (e,c+v)::rest)
    else scan e c ((f,v)::rev) rest

theorem scan_value (e : Exponent) (c : Int) (rev p : Poly) :
    scan e c rev p = rev.reverse ++ insertTerm e c p := by
  induction p generalizing rev with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    by_cases h : e = f
    · simp [scan,insertTerm,h]
    · simp [scan,insertTerm,h,ih,List.reverse_cons,List.append_assoc]

theorem insert_value (e : Exponent) (c : Int) (p : Poly) :
    scan e c [] p = insertTerm e c p := by
  simpa using scan_value e c [] p

/-- One key comparison for every examined cons; none for the terminal nil. -/
def comparisons (e : Exponent) : Poly → Nat
  | [] => 0
  | (f,_)::rest => if e == f then 1 else 1+comparisons e rest

theorem comparisons_le (e : Exponent) (p : Poly) : comparisons e p ≤ p.length := by
  induction p with
  | nil => simp [comparisons]
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    by_cases h : e = f <;> simp [comparisons,h] <;> omega

/-- Multiplication can reuse this exact insertion at every nested fold. -/
def scanMul (p q : Poly) : Poly :=
  productRows (fun e c acc => scan e c [] acc) p q []

theorem scanMul_value (p q : Poly) : scanMul p q = mul p q := by
  have h : (fun e c acc => scan e c [] acc) = insertTerm := by
    funext e c acc
    exact insert_value e c acc
  unfold scanMul mul
  rw [h]

example : scan [1] 3 [] [([2],7),([1],-3),([1],9)] = [([2],7),([1],9)] := by decide
example : scan [1] 0 [] [([2],7)] = [([2],7)] := by decide
example : scan [1] (-3) [] [([2],7)] = [([2],7),([1],-3)] := by decide
example : comparisons [1] [([2],7),([1],-3),([1],9)] = 2 := by decide

#print axioms scan_value
#print axioms insert_value
#print axioms comparisons_le
#print axioms scanMul_value
end GIR.Complexity.InsertionCursor
