import FrozenContract
import ToTuring.Lib.List3

/-! Raw input front end of the acceptance counter. Structural unary fields and binary index digits are kept as
lists while scanning, so every step adds only a constant number of symbols.
The width test and the counter consume the same parsed raw data. -/
namespace GIR.Complexity.ContractInput
open Groundwork GIR.Contract.V1
abbrev Literal := Nat × Bool
abbrev Raw := Nat × List (List Literal)
abbrev BufferedLiteral := Word × Bool
abbrev State := Nat × Word × Word × Word × Word × List BufferedLiteral × List (List BufferedLiteral)
-- mode, ambient dimension, rows left, literals left, token, reversed row, reversed rows
-- 3: index marker; 6: index digit; 4: literal sign

def initial : State := (0, [], [], [], [], [], [])

def scan (s : State) (b : Bool) : State :=
  let m := s.1
  let n := s.2.1
  let r := s.2.2.1
  let k := s.2.2.2.1
  let t := s.2.2.2.2.1
  let c := s.2.2.2.2.2.1
  let cs := s.2.2.2.2.2.2
  if m = 6 then (3,n,r,k,b::t,c,cs)
  else if m = 3 then
    if b then (6,n,r,k,t,c,cs) else (4,n,r,k,t,c,cs)
  else if m = 5 then s
  else if m = 4 then
    if k.tail.isEmpty then
      (if r.tail.isEmpty then 5 else 2, n, r.tail, [], [], [], ((t,b)::c)::cs)
    else (3,n,r,k.tail,[],(t,b)::c,cs)
  else if b then (m,n,r,k,true::t,c,cs)
  else if m = 0 then (1,t,r,k,[],c,cs)
  else if m = 1 then (if t.isEmpty then 5 else 2,n,t,k,[],c,cs)
  else if m = 2 then
    if t.isEmpty then (if r.tail.isEmpty then 5 else 2,n,r.tail,[],[],[],[]::cs)
    else (3,n,r,t,[],c,cs)
  else (4,n,r,k,t,c,cs)

def project (s : State) : Raw :=
  (s.2.1.length, s.2.2.2.2.2.2.reverse.map fun c =>
    c.reverse.map fun l => (ofWord l.1.reverse,l.2))

def parse (w : Word) : Raw := project (w.foldl scan initial)

def raw (F : CNF) : Raw := (F.n, F.clauses.map (List.map fun l => (l.1.val,l.2)))

def narrow (r : Raw) : Bool := r.2.all fun c => decide (c.length ≤ 3)

theorem narrow_exact (F : CNF) : narrow (raw F) = true ↔ width3 F := by
  simp [narrow, raw, width3, List.all_eq_true]

set_option maxHeartbeats 2000000 in
theorem scan_poly : PolyT (fun p : State × Bool => scan p.1 p.2) := by
  unfold scan
  dsimp only
  fun_prop

-- Each bit is either retained or discarded. Only fixed tags and list constructors are added.
theorem scan_growth (s : State) (b : Bool) : len (scan s b) ≤ len s + 40 := by
  rcases s with ⟨m,n,r,k,t,c,cs⟩
  have hr : len r.tail ≤ len r := by cases r <;> simp [len_bools] <;> omega
  have hk : len k.tail ≤ len k := by cases k <;> simp [len_bools] <;> omega
  have hm : ∀ j : Nat, j ≤ 6 → len j ≤ 11 := by
    intro j hj
    exact (len_nat_mono hj).trans (by decide)
  unfold scan
  dsimp only
  split
  · simp only [len_pair,len_cons,len_bool]
    have h := hm 3 (by decide)
    omega
  split
  · split
    · simp only [len_pair]
      have h := hm 6 (by decide)
      omega
    · simp only [len_pair]
      have h := hm 4 (by decide)
      omega
  split <;> try omega
  split
  · split
    · have h : len (if r.tail.isEmpty then 5 else 2 : Nat) ≤ 11 := hm _ (by split <;> omega)
      simp only [len_pair, len_nil, len_cons, len_bool]
      omega
    · simp only [len_pair, len_nil, len_cons, len_bool]
      have h : len (3 : Nat) ≤ 11 := hm _ (by decide)
      omega
  · split
    · simp only [len_pair, len_cons, len_bool]; omega
    · split
      · simp only [len_pair,len_nil]
        have h : len (1 : Nat) ≤ 11 := hm _ (by decide)
        omega
      · split
        · have h : len (if t.isEmpty then 5 else 2 : Nat) ≤ 11 := hm _ (by split <;> omega)
          simp only [len_pair,len_nil]; omega
        · split
          · split
            · have h : len (if r.tail.isEmpty then 5 else 2 : Nat) ≤ 11 := hm _ (by split <;> omega)
              simp only [len_pair,len_nil,len_cons]; omega
            · simp only [len_pair,len_nil]
              have h : len (3 : Nat) ≤ 11 := hm _ (by decide)
              omega
          · simp only [len_pair]
            have h : len (4 : Nat) ≤ 11 := hm _ (by decide)
            omega

set_option maxHeartbeats 2000000 in
theorem parse_poly : PolyT parse := by
  have h : PolyT (fun w : Word => w.foldl scan initial) := by
    refine PolyT.foldl_add (g := fun (_ : Word) => scan) (by fun_prop) (PolyT.const initial) ?_
      ⟨fun _ => 40, PB.const 40, ?_⟩
    · exact PolyT.comp (g := fun p : Word × State × Bool => p.2) scan_poly (by fun_prop)
    · intro w s b _
      exact scan_growth s b
  have hp : PolyT project := by unfold project; fun_prop
  exact PolyT.comp (g := fun w : Word => w.foldl scan initial) hp h

-- Correctness of the scanner on the approved count-delimited format.
def bufferLiteral (l : Literal) : BufferedLiteral := ((binaryAux (Nat.size l.1) l.1).reverse,l.2)
def litWord (l : Literal) : Word := binaryIndex l.1 ++ [l.2]
def rowWord (c : List Literal) : Word := unary c.length ++ c.flatMap litWord

theorem scan_token (m : Nat) (hm : m = 0 ∨ m = 1 ∨ m = 2)
    (v : Nat) (n r k t : Word) (c : List BufferedLiteral) (cs : List (List BufferedLiteral)) :
    (List.replicate v true).foldl scan (m,n,r,k,t,c,cs) =
      (m,n,r,k,List.replicate v true ++ t,c,cs) := by
  induction v generalizing t with
  | zero => rfl
  | succ v ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hs : scan (m,n,r,k,t,c,cs) true = (m,n,r,k,true::t,c,cs) := by
      rcases hm with h|h|h <;> subst m <;> rfl
    rw [hs, ih]
    have h := congrArg (fun xs : List Bool => xs ++ t) (List.replicate_succ' (n := v) (a := true))
    have he : List.replicate v true ++ true :: t = true :: List.replicate v true ++ t := by
      simpa only [List.replicate_succ, List.append_assoc, List.singleton_append] using h.symm
    rw [he]

/-- Decode arbitrary binary digit words without any unary numeric expansion. -/
theorem binaryAux_value (fuel n : Nat) (h : n < 2 ^ fuel) :
    ofWord (binaryAux fuel n) = n := by
  induction fuel generalizing n with
  | zero =>
    simp only [pow_zero] at h
    have hn : n = 0 := by omega
    subst n
    rfl
  | succ fuel ih =>
    by_cases hn : n = 0
    · subst n; rfl
    · have hd : n / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
      simp only [binaryAux, beq_iff_eq, hn, if_false, ofWord, signBit, ih _ hd]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [h0] <;> omega
      · simp [h1] <;> omega

@[simp] theorem binaryIndex_value (n : Nat) :
    ofWord (binaryAux (Nat.size n) n) = n :=
  binaryAux_value _ _ (Nat.lt_size_self n)

private theorem binaryAux_length_le (fuel n : Nat) :
    (binaryAux fuel n).length ≤ fuel := by
  induction fuel generalizing n with
  | zero => simp [binaryAux]
  | succ fuel ih =>
    by_cases hn : n = 0
    · simp [binaryAux,hn]
    · simp only [binaryAux,beq_iff_eq,hn,if_false,List.length_cons]
      exact Nat.succ_le_succ (ih (n / 2))

private theorem pairedDigits_length (bits : Word) :
    (bits.flatMap fun b => [true,b]).length = 2 * bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
    omega

/-- Each digit consumes two wire bits and the terminator consumes one. -/
theorem binaryIndex_length_le (n : Nat) :
    (binaryIndex n).length ≤ 2 * Nat.size n + 1 := by
  unfold binaryIndex
  rw [List.length_append,pairedDigits_length]
  have h := binaryAux_length_le (Nat.size n) n
  simp only [List.length_cons,List.length_nil]
  omega

/-- Bound the wire length of the literals of a clause in ambient dimension n. -/
private theorem encodedLiterals_length_le {n : Nat} (C : List (Fin n × Bool)) :
    (C.flatMap fun l => binaryIndex l.1.val ++ [signBit l.2]).length ≤
      C.length * (2 * Nat.size n + 2) := by
  induction C with
  | nil => simp
  | cons l C ih =>
    have hl : Nat.size l.1.val ≤ Nat.size n :=
      Nat.size_le.2 (lt_trans l.1.isLt (Nat.lt_size_self n))
    have hb := binaryIndex_length_le l.1.val
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem encodedRows_length_le {n : Nat} (rows : List (List (Fin n × Bool))) :
    (rows.flatMap fun C => unary C.length ++
      C.flatMap fun l => binaryIndex l.1.val ++ [signBit l.2]).length ≤
      rows.length + (rows.map List.length).sum * (2 * Nat.size n + 3) := by
  induction rows with
  | nil => simp
  | cons C rows ih =>
    have hc := encodedLiterals_length_le C
    have hu : (unary C.length).length = C.length + 1 := by simp [unary]
    simp only [List.flatMap_cons,List.length_append,hu,List.length_cons,
      List.map_cons,List.sum_cons]
    rw [Nat.add_mul]
    have he : C.length * (2 * Nat.size n + 3) =
        C.length * (2 * Nat.size n + 2) + C.length := by
      rw [show 2 * Nat.size n + 3 = (2 * Nat.size n + 2) + 1 by omega,
        Nat.mul_add,Nat.mul_one]
    omega

/-- Total binary-index input size, including the unary structural headers.
    The literal count includes multiplicity. -/
theorem encodeCNF_length_le (F : CNF) :
    (encodeCNF F).length ≤ F.n + 2 + 2 * F.clauses.length +
      (F.clauses.map List.length).sum * (2 * Nat.size F.n + 3) := by
  have h := encodedRows_length_le F.clauses
  have hu (k : Nat) : (unary k).length = k + 1 := by simp [unary]
  simp only [encodeCNF,List.length_append,hu]
  omega

theorem scan_bits (bits : Word) (n r k t : Word) (c : List BufferedLiteral)
    (cs : List (List BufferedLiteral)) :
    (bits.flatMap fun b => [true,b]).foldl scan (3,n,r,k,t,c,cs) =
      (3,n,r,k,bits.reverse ++ t,c,cs) := by
  induction bits generalizing t with
  | nil => rfl
  | cons b bits ih =>
    simp only [List.flatMap_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (bits.flatMap fun b => [true,b]).foldl scan (3,n,r,k,b::t,c,cs) = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem scan_lits (ls : List Literal) (n r : Word) (hr : r ≠ [])
    (c : List BufferedLiteral) (cs : List (List BufferedLiteral)) (hne : ls ≠ []) :
    (ls.flatMap litWord).foldl scan (3,n,r,List.replicate ls.length true,[],c,cs) =
      (if r.tail.isEmpty then 5 else 2,n,r.tail,[],[],[],((ls.map bufferLiteral).reverse ++ c)::cs) := by
  induction ls generalizing c with
  | nil => contradiction
  | cons l ls ih =>
    rcases l with ⟨j,b⟩
    simp only [List.flatMap_cons,litWord,binaryIndex,List.append_assoc,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [scan_bits]
    simp only [List.append_nil,List.length_cons,List.replicate_succ]
    let t := (binaryAux (Nat.size j) j).reverse
    change (ls.flatMap litWord).foldl scan
      (scan (scan (3,n,r,true :: List.replicate ls.length true,t,c,cs) false) b) = _
    cases ls with
    | nil => simp [scan,bufferLiteral,t]
    | cons l ls =>
      have hs : scan (3,n,r,true :: List.replicate (l :: ls).length true,t,c,cs) false =
        (4,n,r,true :: List.replicate (l :: ls).length true,t,c,cs) := rfl
      rw [hs]
      have hs' : scan (4,n,r,true :: List.replicate (l :: ls).length true,t,c,cs) b =
        (3,n,r,List.replicate (l :: ls).length true,[],(t,b)::c,cs) := rfl
      rw [hs',ih _ (by simp)]
      simp [bufferLiteral,t,List.reverse_cons,List.append_assoc]

theorem scan_rows (rows : List (List Literal)) (n : Word) (cs : List (List BufferedLiteral)) :
    (rows.flatMap rowWord).foldl scan
      (if rows.isEmpty then 5 else 2,n,List.replicate rows.length true,[],[],[],cs) =
    (5,n,[],[],[],[],(rows.map fun c => (c.map bufferLiteral).reverse).reverse ++ cs) := by
  induction rows generalizing cs with
  | nil => rfl
  | cons c rows ih =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, if_false,List.flatMap_cons,rowWord,unary,
      List.append_assoc,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_cons,List.replicate_succ]
    rw [scan_token 2 (by simp)]
    simp only [List.append_nil]
    cases c with
    | nil =>
      simp only [List.length_nil,List.replicate_zero,List.flatMap_nil,List.foldl_nil]
      have h : scan (2,n,true :: List.replicate rows.length true,[],[],[],cs) false =
        (if rows.isEmpty then 5 else 2,n,List.replicate rows.length true,[],[],[],[]::cs) := by cases rows <;> rfl
      rw [h,ih]
      simp [List.reverse_cons,List.append_assoc]
    | cons l ls =>
      have h : scan (2,n,true :: List.replicate rows.length true,[],List.replicate (l::ls).length true,[],cs) false =
        (3,n,true :: List.replicate rows.length true,List.replicate (l::ls).length true,[],[],cs) := rfl
      rw [h,scan_lits _ _ _ (by simp) _ _ (by simp)]
      have he : (List.replicate rows.length true).isEmpty = rows.isEmpty := by cases rows <;> rfl
      simp only [List.tail_cons,he,List.append_nil]
      rw [ih]
      simp [List.reverse_cons,List.append_assoc]

theorem parse_raw (n : Nat) (rows : List (List Literal)) :
    parse (unary n ++ unary rows.length ++ rows.flatMap rowWord) = (n, rows) := by
  unfold parse initial unary
  simp only [List.append_assoc,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [scan_token 0 (by simp)]
  simp only [List.append_nil]
  have h : scan (0,[],[],[],List.replicate n true,[],[]) false =
    (1,List.replicate n true,[],[],[],[],[]) := rfl
  rw [h,scan_token 1 (by simp)]
  simp only [List.append_nil]
  have h' : scan (1,List.replicate n true,[],[],List.replicate rows.length true,[],[]) false =
    (if rows.isEmpty then 5 else 2,List.replicate n true,List.replicate rows.length true,[],[],[],[]) := by cases rows <;> rfl
  rw [h',scan_rows]
  simp [project,bufferLiteral,List.map_map,Function.comp_def]

theorem parse_exact (F : CNF) : parse (encodeCNF F) = raw F := by
  have h : encodeCNF F = unary F.n ++ unary (raw F).2.length ++ (raw F).2.flatMap rowWord := by
    simp [encodeCNF,raw,rowWord,litWord,List.flatMap_map,Function.comp_def,signBit]
  rw [h,parse_raw]
  rfl

#print axioms narrow_exact
#print axioms parse_poly
#print axioms parse_exact
#print axioms encodeCNF_length_le
end GIR.Complexity.ContractInput
