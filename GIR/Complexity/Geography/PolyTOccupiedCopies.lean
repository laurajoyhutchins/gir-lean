import GIR.Geography.Prepared
import ToTuring.Lib.List3

/-! First-occurrence occupied-copy grouping. The input is the actual
list of slots; no enumeration of empty geographic copies is needed. -/
namespace GIR.Complexity.PolyTOccupiedCopies
open Groundwork GIR.Geography GIR.RobustRetrieval

section FirstOccurrence
variable {α : Type} [BEq α]

private def seenStep (acc : List α) (e : α) : List α :=
  if acc.any (fun a => e == a) then acc else e :: acc

private theorem loop_fold (xs acc : List α) :
    List.eraseDupsBy.loop (· == ·) xs acc = (xs.foldl seenStep acc).reverse := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.eraseDupsBy.loop, List.foldl_cons, seenStep]
    cases h : acc.any (fun e => a == e) <;> simp_all

private theorem eraseDups_fold (xs : List α) :
    xs.eraseDups = (xs.foldl seenStep []).reverse := by
  exact loop_fold xs []

variable [LawfulBEq α] [DecidableEq α] [Enc α] [PolyT.EqT α]

theorem eraseDups_poly : PolyT (fun xs : List α => xs.eraseDups) := by
  have htest : PolyT (fun p : List α × α => p.1.any (fun a => p.2 == a)) :=
    PolyT.any (f := fun p a => p.2 == a) (by fun_prop) PolyT.id'.fst
  have hstep : PolyT (fun p : List α × α => seenStep p.1 p.2) := by
    have hc : PolyT (fun p : List α × α => p.2 :: p.1) := by fun_prop
    exact (PolyT.cond' htest PolyT.id'.fst hc).congr (fun p => by
      unfold seenStep; cases p.1.any (fun a => p.2 == a) <;> rfl)
  have hfold : PolyT (fun xs : List α => xs.foldl seenStep []) := by
    refine PolyT.foldl_add (g := fun (_ : List α) a e => seenStep a e) PolyT.id'
      (PolyT.const []) (PolyT.comp hstep PolyT.id'.snd)
      ⟨fun n => n+2, PB.id'.add (PB.const 2), ?_⟩
    intro xs a e he
    have h := len_le_of_mem he
    unfold seenStep
    split
    · omega
    · rw [len_cons]; dsimp only; omega
  exact (PolyT.reverse hfold).congr (fun xs => (eraseDups_fold xs).symm)
end FirstOccurrence

/-- The tuple encoding uses exactly the actual slot fields. -/
abbrev SlotData := Edge × Nat × Pair × Mask

def encodeSlot (s : Slot) : SlotData := (s.edge,s.block,s.labels,s.mask)
def dataKey (s : SlotData) : Nat × Pair := (s.2.1,s.2.2.1)

def copiesData (ss : List SlotData) : List (List SlotData) :=
  (ss.map dataKey).eraseDups |>.map fun key => ss.filter (fun s => dataKey s == key)

theorem copiesData_poly : PolyT copiesData := by
  have hk : PolyT dataKey := by unfold dataKey; fun_prop
  have hm : PolyT (fun ss : List SlotData => ss.map dataKey) :=
    PolyT.map (f := fun (_ : List SlotData) s => dataKey s)
      (PolyT.comp hk PolyT.id'.snd) PolyT.id'
  have hd : PolyT (fun ss : List SlotData => (ss.map dataKey).eraseDups) :=
    PolyT.comp eraseDups_poly hm
  have ht : PolyT (fun p : (List SlotData × (Nat × Pair)) × SlotData => dataKey p.2 == p.1.2) :=
    PolyT.beq' (PolyT.comp hk PolyT.id'.snd) PolyT.id'.fst.snd
  have hf : PolyT (fun p : List SlotData × (Nat × Pair) => p.1.filter (fun s => dataKey s == p.2)) :=
    PolyT.filter ht PolyT.id'.fst
  exact PolyT.map hf hd

/-- Exact ordered grouping, not merely the same set of blocks. -/
theorem copiesData_eq (p : Placement) :
    copiesData (p.slots.map encodeSlot) = (copies p).map (List.map encodeSlot) := by
  have hkey : ∀ s : Slot, dataKey (encodeSlot s) = copyKey s := fun _ => rfl
  have hfilter : ∀ (ss : List Slot) (key : Nat × Pair),
      (ss.map encodeSlot).filter (fun s => dataKey s == key) =
        (ss.filter (fun s => copyKey s == key)).map encodeSlot := by
    intro ss key
    induction ss with
    | nil => rfl
    | cons s ss ih => simp only [List.map_cons,List.filter_cons,hkey]; split <;> simp_all
  unfold copiesData copies
  simp only [List.map_map, Function.comp_def, hkey, hfilter]

/-- The grouping is exactly the `blocks` field consumed by the actual
prepared geographic counter. Slot production itself is a separate stage. -/
theorem prepare_blocks_eq (p : Placement) (d : Nat) (f : GIR.CNF.Formula) :
    copiesData (p.slots.map encodeSlot) = ((prepare p d f).blocks).map (List.map encodeSlot) :=
  copiesData_eq p

example : ([1, 2, 1, 3, 2] : List Nat).eraseDups = [1, 2, 3] := by decide

-- Keys repeat nonconsecutively, so preserving the exact order matters.
example :
    let a : SlotData := ((0,0),0,([0],[1]),[false])
    let b : SlotData := ((1,0),1,([0],[1]),[true])
    let c : SlotData := ((2,0),0,([0],[1]),[true])
    copiesData [a,b,c] = [[a,c],[b]] := by rfl

#print axioms prepare_blocks_eq
#print axioms eraseDups_poly
#print axioms copiesData_poly
#print axioms copiesData_eq
end GIR.Complexity.PolyTOccupiedCopies
