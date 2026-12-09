import GIR.Complexity.Machine.ProducerLocalCheckTally
import GIR.Geography.Prepared

/-! Exact per-key normal form of prepared localChecks. A selector contains
one variable ID per qualifying slot occurrence. Repeated IDs are not
deduplicated. Static projection depends on the prepared block, key and
axis, not on the assignment or the advice values. The physical producer
must construct/replay these selectors with a charged source preparation. -/
namespace GIR.Complexity.ProducerLocalCheckSpec
open GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT ProgramEncoding
open ProducerControl (radixWord)

def ids (b : List Slot) (u : Mask) (axis : Nat) (right : Bool) : List Nat :=
  (b.filter (fun t => (t.mask[axis]! == right) && disjoint u t.mask)).map (fun t => t.edge.2)

def tally (xs : List Nat) (x : Nat → Bool) : Nat := xs.countP x

theorem tally_eq (b : List Slot) (u : Mask) (axis : Nat) (right : Bool) (x : Nat → Bool) :
    tally (ids b u axis right) x =
      (b.filter (fun t => (t.mask[axis]! == right) && disjoint u t.mask && x t.edge.2)).length := by
  unfold tally ids
  rw [List.countP_map,List.countP_eq_length_filter,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro t _
  simp only [Function.comp_apply]
  cases (t.mask[axis]! == right) <;> cases disjoint u t.mask <;> cases x t.edge.2 <;> rfl

theorem left_eq (b : List Slot) (u : Mask) (axis : Nat) (x : Nat → Bool) :
    tally (ids b u axis false) x =
      (b.filter (fun t => !t.mask[axis]! && disjoint u t.mask && x t.edge.2)).length := by
  rw [tally_eq]
  simp

theorem right_eq (b : List Slot) (u : Mask) (axis : Nat) (x : Nat → Bool) :
    tally (ids b u axis true) x =
      (b.filter (fun t => t.mask[axis]! && disjoint u t.mask && x t.edge.2)).length := by
  rw [tally_eq]
  simp

def keyCheck (b : List Slot) (u : Mask) (axis : Nat) (left right : Bool)
    (eta gamma : Int) (x : Nat → Bool) : Bool :=
  (!left || ((tally (ids b u axis false) x : Int) == gamma)) &&
  (!right || (gamma+(tally (ids b u axis true) x : Int) == eta))

def blockCheck (keys : List Mask) (b : List Slot) (axis : Nat) (left right : Bool)
    (eta gamma : List Int) (x : Nat → Bool) : Bool :=
  ((keys.zip (eta.zip gamma)).all (fun (u,e,g) => keyCheck b u axis left right e g x))

/-- A zip must not silently truncate advice. This is why the shape
premises are derived from the legal advice domain at the caller. -/
theorem blockCheck_eq (keys : List Mask) (b : List Slot) (axis : Nat) (left right : Bool)
    (eta gamma : List Int) (x : Nat → Bool)
    (he : eta.length = keys.length) (hg : gamma.length = keys.length) :
    blockCheck keys b axis left right eta gamma x =
      ((!left || hintVector keys b x (fun t => !t.mask[axis]!) == gamma) &&
       (!right || List.zipWith (·+·) gamma (hintVector keys b x (fun t => t.mask[axis]!)) == eta)) := by
  induction keys generalizing eta gamma with
  | nil =>
    have he' : eta = [] := List.length_eq_zero_iff.mp (by simpa using he)
    have hg' : gamma = [] := List.length_eq_zero_iff.mp (by simpa using hg)
    subst eta; subst gamma
    cases left <;> cases right <;> rfl
  | cons u keys ih =>
    cases eta with
    | nil => simp at he
    | cons e eta =>
      cases gamma with
      | nil => simp at hg
      | cons g gamma =>
        have he' : eta.length = keys.length := by simpa using he
        have hg' : gamma.length = keys.length := by simpa using hg
        have h := ih eta gamma he' hg'
        change (keyCheck b u axis left right e g x && blockCheck keys b axis left right eta gamma x) = _
        rw [h]
        simp only [keyCheck,left_eq,right_eq,hintVector,List.map_cons,List.zipWith_cons_cons]
        cases left <;> cases right <;> apply Bool.eq_iff_iff.mpr <;>
          simp only [Bool.not_false,Bool.not_true,Bool.true_or,Bool.false_or,Bool.true_and,Bool.and_true,
            Bool.and_eq_true,beq_iff_eq,List.cons.injEq] <;> try rfl
        constructor
        · rintro ⟨⟨a,b⟩,c,d⟩
          exact ⟨⟨a,c⟩,b,d⟩
        · rintro ⟨⟨a,c⟩,b,d⟩
          exact ⟨⟨a,b⟩,c,d⟩

structure CheckRow where
  left : Bool
  right : Bool
  leftIds : List Nat
  rightIds : List Nat
  deriving Repr

def row (b : List Slot) (u : Mask) (axis color : Nat) : CheckRow :=
  match b.head? with
  | none => ⟨false,false,[],[]⟩
  | some s => ⟨color == s.labels.1[axis]!,color == s.labels.2[axis]!,
      ids b u axis false,ids b u axis true⟩

/-- Reverse block/key order matches the actual unary advice controller
paths, including the entries belonging to empty blocks. -/
def rows (p : Prepared) (axis color : Nat) : List CheckRow :=
  (p.blocks.flatMap fun b => p.keys.map fun u => row b u axis color).reverse

def CheckRow.payload (r : CheckRow) : List Bool :=
  encodeRecords [[r.left,r.right],encodeRecords (r.leftIds.map radixWord),
    encodeRecords (r.rightIds.map radixWord)]

def archive (p : Prepared) (axis color : Nat) : List Bool :=
  encodeRecords ((rows p axis color).map CheckRow.payload)

/-- Exact mathematical bound on the selector length before any
assignment is enumerated. It charges repeated slot occurrences. -/
theorem ids_length_le (b : List Slot) (u : Mask) (axis : Nat) (right : Bool) :
    (ids b u axis right).length ≤ b.length := by
  simp only [ids,List.length_map]
  exact List.length_filter_le _ _

theorem rows_length (p : Prepared) (axis color : Nat) :
    (rows p axis color).length = p.blocks.length*p.keys.length := by
  unfold rows
  rw [List.length_reverse]
  have h (bs : List (List Slot)) :
      (bs.flatMap fun b => p.keys.map fun u => row b u axis color).length =
        bs.length*p.keys.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      omega
  exact h p.blocks

#print axioms tally_eq
#print axioms blockCheck_eq
#print axioms rows_length
end GIR.Complexity.ProducerLocalCheckSpec
