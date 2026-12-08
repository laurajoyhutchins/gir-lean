import GIR.CNF.Syntax

/-! Lemma 10: replace each occurrence by its own variable and impose a
    directed implication cycle for the copies of each original variable.
    Unused ambient variables are accounted for separately. -/
namespace GIR.Reduction
open GIR.Counting

structure Reduced where
  n : Nat
  formula : GIR.CNF.Formula
  originals : List Nat
  unused : Nat
  deriving Repr

/-- Occurrences are numbered in source order; every position is distinct. -/
def numberRows : GIR.CNF.Formula → Nat → GIR.CNF.Formula
  | [],_ => []
  | row::rest,i => (row.zipIdx.map fun (l,j) => (i+j,l.2)) ::
    numberRows rest (i+row.length)

def cycle (ids : List Nat) : GIR.CNF.Formula :=
  match ids with
  | [] | [_] => []
  | a::b::rest => ((a::b::rest).zip (b::rest++[a])).map fun (j,k) =>
    [(j,false),(k,true)]

def reduce (n : Nat) (f : GIR.CNF.Formula) : Reduced :=
  let orig := f.flatten.map Prod.fst
  let ids := orig.zipIdx
  let groups := (List.range n).map fun j => (ids.filter (fun x => x.1 == j)).map Prod.snd
  ⟨orig.length,numberRows f 0 ++ groups.flatMap cycle,orig,
    n-orig.eraseDups.length⟩

def validInput (n : Nat) (f : GIR.CNF.Formula) : Bool :=
  f.all fun row => row.length ≤ 3 && row.all (fun l => l.1 < n)

/-- Local equality enforced by a closed chain of implications. -/
def chain (x : Nat → Bool) : Nat → List Nat → Bool
  | a,[] => !x a || x a
  | a,b::rest => (!x a || x b) && chain x b rest

/-- The path relation used for the cycle argument. -/
def path (x : Nat → Bool) : Nat → List Nat → Bool
  | _,[] => true
  | a,b::rest => (!x a || x b) && path x b rest

theorem path_true (x : Nat → Bool) (a : Nat) (ids : List Nat)
    (h : path x a ids = true) (ha : x a = true) : ∀ b ∈ ids, x b = true := by
  induction ids generalizing a with
  | nil => simp
  | cons b ids ih =>
    simp only [path,ha,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact ih b h.2 h.1 c hc

/-- A path ending at a false vertex forces every preceding vertex false. -/
theorem path_false_end (x : Nat → Bool) (a z : Nat) (ids : List Nat)
    (h : path x a (ids ++ [z]) = true) (hz : x z = false) :
    ∀ b ∈ a :: ids, x b = false := by
  induction ids generalizing a with
  | nil =>
    cases ha : x a <;> simp_all [path]
  | cons b ids ih =>
    simp only [List.cons_append, path, Bool.and_eq_true] at h
    have ht := ih b h.2
    have hb := ht b (by simp)
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simpa [hb] using h.1
    · exact ht c hc

/-- A constant assignment satisfies every implication of a path. -/
theorem path_of_constant (x : Nat → Bool) (a : Nat) (ids : List Nat)
    (h : ∀ b ∈ ids, x b = x a) : path x a ids = true := by
  induction ids generalizing a with
  | nil => rfl
  | cons b ids ih =>
    have hb := h b (by simp)
    have ht := ih b (fun c hc => (h c (List.mem_cons_of_mem _ hc)).trans hb.symm)
    cases ha : x a <;> simp [path, ht, hb, ha]

/-- Evaluate exactly the zipped implication clauses as a Boolean path. -/
private theorem zipped_clauses_path (x : Nat → Bool) (a z : Nat) (ids : List Nat) :
    (((a :: ids).zip (ids ++ [z])).map (fun (j,k) => [(j,false),(k,true)])).all
      (fun row => row.any fun l => x l.1 == l.2) = path x a (ids ++ [z]) := by
  induction ids generalizing a with
  | nil => cases ha : x a <;> cases hz : x z <;> simp [path, ha, hz]
  | cons b ids ih =>
    cases ha : x a <;> cases hb : x b <;> simp [path, ih, ha, hb]

/-- The actual occurrence-reduction cycle is satisfied iff all its copy
    variables agree. Empty and singleton lists need no implication clauses. -/
theorem cycle_satisfied_iff (x : Nat → Bool) (ids : List Nat) :
    (cycle ids).all (fun row => row.any fun l => x l.1 == l.2) = true ↔
      ∀ a ∈ ids, ∀ b ∈ ids, x a = x b := by
  cases ids with
  | nil => simp [cycle]
  | cons a ids =>
    cases ids with
    | nil => simp [cycle]
    | cons b rest =>
      rw [cycle, zipped_clauses_path]
      constructor
      · intro h
        have hc : ∀ j ∈ a :: b :: rest, x j = x a := by
          cases ha : x a with
          | false =>
            intro j hj
            exact path_false_end x a a (b :: rest) h ha j hj
          | true =>
            intro j hj
            rcases List.mem_cons.mp hj with rfl | hj
            · exact ha
            · exact path_true x a ((b :: rest) ++ [a]) h ha j
                (List.mem_append_left _ hj)
        exact fun j hj k hk => (hc j hj).trans (hc k hk).symm
      · intro h
        apply path_of_constant
        intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · exact h j (List.mem_cons_of_mem _ hj) a (by simp)
        · have hj' : j = a := by simpa using hj
          rw [hj']

#print axioms path_true
#print axioms path_false_end
#print axioms path_of_constant
#print axioms cycle_satisfied_iff
end GIR.Reduction
