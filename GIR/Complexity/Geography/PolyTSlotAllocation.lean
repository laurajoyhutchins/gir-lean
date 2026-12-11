import GIR.Complexity.Geography.PolyTPlacementArithmetic

/-! Compile the actual ordered placement using the existing arithmetic,
list compiler, and encoded width and ambient-variable lists. Predicate
coloring uses a multiplicity comparison exactly equivalent to the
sorted-list test in `predType`. No precomputed endpoint colors or ranks. -/
namespace GIR.Complexity.PolyTSlotAllocation
open Groundwork GIR.Geography GIR.RobustRetrieval
open PolyTOccupiedCopies PolyTIncidenceProduction PolyTPlacementArithmetic
set_option maxHeartbeats 2000000

/-- Compare counts of every occurring address, on both sides. -/
def sameType (p : List Address × List Address) : Bool :=
  (p.1 ++ p.2).all fun a => p.1.count a == p.2.count a

theorem sameType_poly : PolyT sameType := by
  unfold sameType
  exact PolyT.all (f := fun (p : List Address × List Address) a => p.1.count a == p.2.count a)
    (by fun_prop) (by fun_prop)

private def addressLE (a b : Address) : Bool := decide (@LE.le Address List.instLE a b)

theorem sameType_eq (xs ys : List Address) :
    sameType (xs,ys) = ((xs.mergeSort addressLE) == (ys.mergeSort addressLE)) := by
  have hp : sameType (xs,ys) = true ↔ xs.Perm ys := by
    rw [List.perm_iff_count]
    simp only [sameType, List.all_eq_true, List.mem_append, beq_iff_eq]
    constructor
    · intro h a
      by_cases h₁ : a ∈ xs ∨ a ∈ ys
      · exact h a h₁
      · rw [List.count_eq_zero_of_not_mem (fun ha => h₁ (.inl ha)),
          List.count_eq_zero_of_not_mem (fun ha => h₁ (.inr ha))]
    · intro h a _; exact h a
  have sorted (l : List Address) : (l.mergeSort addressLE).Pairwise (fun a b : Address => addressLE a b = true) := by
    apply List.pairwise_mergeSort (le := addressLE)
    · intro a b c hab hbc
      exact decide_eq_true (List.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    · intro a b
      rcases List.le_total a b with h | h <;> simp [addressLE, h]
  have he : xs.Perm ys ↔ (xs.mergeSort addressLE) = (ys.mergeSort addressLE) := by
    constructor
    · intro h
      apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => List.le_antisymm (of_decide_eq_true h₁) (of_decide_eq_true h₂)) (sorted xs) (sorted ys)
      exact (List.mergeSort_perm xs _).trans (h.trans (List.mergeSort_perm ys _).symm)
    · intro h
      exact (List.mergeSort_perm xs _).symm.trans (h ▸ List.mergeSort_perm ys _)
  exact Bool.eq_iff_iff.mpr (hp.trans (he.trans beq_iff_eq.symm))

abbrev Rows := List (List Nat)
abbrev ColorInput := Nat × List Unit × Rows
abbrev ColorsInput := Nat × List Unit × List (List Address)

def coloredRows (p : ColorInput) : List (List Address) :=
  p.2.2.map fun row => row.map (vertexColor p.1 p.2.1.length)

theorem coloredRows_poly : PolyT coloredRows := by
  unfold coloredRows
  apply PolyT.map (f := fun (p : ColorInput) row => row.map (vertexColor p.1 p.2.1.length)) _ PolyT.id'.snd.snd
  exact PolyT.map (f := fun (p : ColorInput × List Nat) j => vertexColor p.1.1 p.1.2.1.length j)
    (PolyT.comp (g := fun q : (ColorInput × List Nat) × Nat => (q.1.1.1,q.1.1.2.1,q.2)) vertexColorFromWidth_poly (by fun_prop)) PolyT.id'.snd

def predRank (p : List (List Address) × (List Address × Nat)) : Nat :=
  (p.1.take p.2.2).countP fun row => sameType (row,p.2.1)

theorem predRank_poly : PolyT predRank := by
  unfold predRank
  exact PolyT.countP (f := fun (p : List (List Address) × (List Address × Nat)) row => sameType (row,p.2.1))
    (PolyT.comp (g := fun q : (List (List Address) × (List Address × Nat)) × List Address => (q.2,q.1.2.1)) sameType_poly (by fun_prop)) (by fun_prop)

def predColorsData (p : ColorsInput) : List Address :=
  p.2.2.zipIdx |>.map fun e => vertexColor p.1 p.2.1.length (predRank (p.2.2,e))

theorem predColorsData_poly : PolyT predColorsData := by
  unfold predColorsData
  apply PolyT.map (f := fun (p : ColorsInput) (e : List Address × Nat) => vertexColor p.1 p.2.1.length (predRank (p.2.2,e))) _
    (PolyT.comp zipIdx_poly PolyT.id'.snd.snd)
  have hr : PolyT (fun q : ColorsInput × (List Address × Nat) => predRank (q.1.2.2,q.2)) :=
    PolyT.comp (g := fun q : ColorsInput × (List Address × Nat) => (q.1.2.2,q.2)) predRank_poly (by fun_prop)
  exact PolyT.comp (g := fun q : ColorsInput × (List Address × Nat) => (q.1.1,q.1.2.1,predRank (q.1.2.2,q.2)))
    vertexColorFromWidth_poly (PolyT.prodMk (by fun_prop) (PolyT.prodMk (by fun_prop) hr))

def predicatesData (p : ColorInput) : List Address :=
  predColorsData (p.1,p.2.1,coloredRows p)

theorem predicatesData_poly : PolyT predicatesData := by
  exact PolyT.comp (g := fun p : ColorInput => (p.1,p.2.1,coloredRows p)) predColorsData_poly
    (PolyT.prodMk (by fun_prop) (PolyT.prodMk (by fun_prop) coloredRows_poly))

private theorem map_zipIdx {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    (xs.map f).zipIdx i = (xs.zipIdx i).map (fun a => (f a.1,a.2)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem predicatesData_eq (g : Nat) (w : List Unit) (rows : Rows) :
    predicatesData (g,w,rows) = predColors g w.length rows := by
  unfold predicatesData predColorsData coloredRows predColors
  dsimp only
  rw [map_zipIdx, List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_def,predRank,← List.map_take,List.countP_map,sameType_eq,predType]
  rfl

abbrev SwapInput := Mask × Address × Address

def swapData (p : SwapInput) : Pair :=
  let ts := p.1.zip (p.2.1.zip p.2.2)
  (ts.map (fun t => if t.1 then t.2.2 else t.2.1),ts.map (fun t => if t.1 then t.2.1 else t.2.2))

theorem swapData_poly : PolyT swapData := by
  unfold swapData
  dsimp only
  have hz : PolyT (fun p : SwapInput => p.1.zip (p.2.1.zip p.2.2)) := by fun_prop
  exact PolyT.prodMk (PolyT.map (f := fun (_ : SwapInput) (t : Bool × Nat × Nat) => if t.1 then t.2.2 else t.2.1) (by fun_prop) hz)
    (PolyT.map (f := fun (_ : SwapInput) (t : Bool × Nat × Nat) => if t.1 then t.2.1 else t.2.2) (by fun_prop) hz)

theorem swapData_eq (s : Mask) (x y : Address) : swapData (s,x,y) = swap s x y := by
  induction s generalizing x y with
  | nil => rfl
  | cons b s ih =>
    cases x <;> cases y <;> simp only [swapData,List.zip_cons_cons,List.zip_nil_left,List.zip_nil_right,List.map_nil,swap,List.map_cons]
    rename_i a x c y
    have h := ih x y
    unfold swapData at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    cases b <;> simp_all

theorem edges_poly : PolyT edges := by
  unfold edges
  apply PolyT.flatMap (f := fun (_ : Rows) (e : List Nat × Nat) => e.1.map (fun j => (e.2,j))) _ zipIdx_poly
  exact PolyT.map (f := fun (p : Rows × (List Nat × Nat)) j => (p.2.2,j)) (by fun_prop) (by fun_prop)

abbrev Endpoints := List Address × List Address
abbrev PairInput := Endpoints × Edge

def pairData (p : PairInput) : Pair := (p.1.1.getD p.2.2 [],p.1.2.getD p.2.1 [])

theorem pairData_poly : PolyT pairData := by unfold pairData; fun_prop

theorem pairData_eq (xs ps : List Address) (e : Edge) : pairData ((xs,ps),e) = pairOf xs ps e := by
  simp [pairData,pairOf,List.getD_eq_getElem?_getD,List.getElem!_eq_getElem?_getD,show (default : Address) = [] from rfl]

abbrev RankInput := Endpoints × List Edge × (Edge × Nat)

def rankData (p : RankInput) : Nat :=
  (p.2.1.take p.2.2.2).countP (fun f => pairData (p.1,f) == pairData (p.1,p.2.2.1))

theorem rankData_poly : PolyT rankData := by
  unfold rankData
  apply PolyT.countP (f := fun (p : RankInput) f => pairData (p.1,f) == pairData (p.1,p.2.2.1)) _ (by fun_prop)
  exact PolyT.beq' (PolyT.comp (g := fun q : RankInput × Edge => (q.1.1,q.2)) pairData_poly (by fun_prop))
    (PolyT.comp (g := fun q : RankInput × Edge => (q.1.1,q.1.2.2.1)) pairData_poly (by fun_prop))

-- An explicitly encoded width and a binary half-width; their agreement is
-- needed only for the equality to place, not for the compiler certificate.
abbrev SlotInput := (List Unit × Nat × Nat) × RankInput

def slotMask (p : SlotInput) : Mask :=
  unrankFromWidth (p.1.1,p.1.2.1,rankData p.2 % p.1.2.2)

theorem slotMask_poly : PolyT slotMask := by
  unfold slotMask
  have hr : PolyT (fun p : SlotInput => rankData p.2) := PolyT.comp rankData_poly PolyT.id'.snd
  exact PolyT.comp (g := fun p : SlotInput => (p.1.1,p.1.2.1,rankData p.2 % p.1.2.2)) unrankFromWidth_poly
    (PolyT.prodMk (by fun_prop) (PolyT.prodMk (by fun_prop) (PolyT.mod hr (by fun_prop))))

def slotData (p : SlotInput) : SlotData :=
  let xy := pairData (p.2.1,p.2.2.2.1)
  (p.2.2.2.1,rankData p.2 / p.1.2.2,swapData (slotMask p,xy),slotMask p)

theorem slotData_poly : PolyT slotData := by
  unfold slotData
  dsimp only
  have hr : PolyT (fun p : SlotInput => rankData p.2) := PolyT.comp rankData_poly PolyT.id'.snd
  have hp : PolyT (fun p : SlotInput => pairData (p.2.1,p.2.2.2.1)) :=
    PolyT.comp (g := fun p : SlotInput => (p.2.1,p.2.2.2.1)) pairData_poly (by fun_prop)
  have hs := PolyT.comp swapData_poly (PolyT.prodMk slotMask_poly hp)
  exact PolyT.prodMk (by fun_prop) (PolyT.prodMk (PolyT.div hr (by fun_prop)) (PolyT.prodMk hs slotMask_poly))

abbrev SlotsInput := (List Unit × Nat × Nat) × Endpoints × List Edge

def slotsData (p : SlotsInput) : List SlotData :=
  p.2.2.zipIdx |>.map fun e => slotData (p.1,p.2.1,p.2.2,e)

theorem slotsData_poly : PolyT slotsData := by
  unfold slotsData
  exact PolyT.map (f := fun (p : SlotsInput) e => slotData (p.1,p.2.1,p.2.2,e))
    (PolyT.comp (g := fun q : SlotsInput × (Edge × Nat) => (q.1.1,q.1.2.1,q.1.2.2,q.2)) slotData_poly (by fun_prop))
    (PolyT.comp zipIdx_poly PolyT.id'.snd.snd)

theorem slotsData_eq (g k n : Nat) (rows : Rows) (w : List Unit) (hw : w.length = 2*k) :
    slotsData ((w,k,databaseSizeRun k),((List.range n).map (vertexColor g (2*k)),predColors g (2*k) rows),edges rows) =
      (place g k n rows).slots.map encodeSlot := by
  unfold slotsData place
  dsimp only
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_def,slotData,slotMask,rankData,pairData_eq,unrankFromWidth_eq,hw,encodeSlot]
  generalize pairOf ((List.range n).map (vertexColor g (2*k))) (predColors g (2*k) rows) e.1 = xy
  rcases xy with ⟨x,y⟩
  rw [swapData_eq]

/- The complete allocation produces actual ordered endpoint and slot data.
The two unary lists are the geographic width and ambient input dimension. -/
abbrev PlacementInput := Nat × List Unit × List Unit × Rows
abbrev PlacementData := Nat × Nat × List Address × List Address × List SlotData

def encodePlacement (p : Placement) : PlacementData :=
  (p.g,p.k,p.variables,p.predicates,p.slots.map encodeSlot)

def variablesData (p : PlacementInput) : List Address :=
  (List.range p.2.2.1.length).map (vertexColor p.1 p.2.1.length)

theorem variablesData_poly : PolyT variablesData := by
  unfold variablesData
  exact PolyT.map (f := fun (p : PlacementInput) j => vertexColor p.1 p.2.1.length j)
    (PolyT.comp (g := fun q : PlacementInput × Nat => (q.1.1,q.1.2.1,q.2)) vertexColorFromWidth_poly (by fun_prop))
    (PolyT.range (Unary.of_length PolyT.id'.snd.snd.fst))

def placementData (p : PlacementInput) : PlacementData :=
  let k := p.2.1.length / 2
  let L := binomFromWidth (p.2.1,k)
  let xs := variablesData p
  let ps := predicatesData (p.1,p.2.1,p.2.2.2)
  (p.1,k,xs,ps,slotsData ((p.2.1,k,L),(xs,ps),edges p.2.2.2))

theorem placementData_poly : PolyT placementData := by
  unfold placementData
  dsimp only
  have hk : PolyT (fun p : PlacementInput => p.2.1.length / 2) := by fun_prop
  have hL : PolyT (fun p : PlacementInput => binomFromWidth (p.2.1,p.2.1.length / 2)) :=
    PolyT.comp (g := fun p : PlacementInput => (p.2.1,p.2.1.length / 2)) binomFromWidth_poly (PolyT.prodMk (by fun_prop) hk)
  have hp : PolyT (fun p : PlacementInput => predicatesData (p.1,p.2.1,p.2.2.2)) :=
    PolyT.comp (g := fun p : PlacementInput => (p.1,p.2.1,p.2.2.2)) predicatesData_poly (by fun_prop)
  have he : PolyT (fun p : PlacementInput => edges p.2.2.2) := PolyT.comp edges_poly PolyT.id'.snd.snd.snd
  have hs : PolyT (fun p : PlacementInput => slotsData ((p.2.1,p.2.1.length / 2,binomFromWidth (p.2.1,p.2.1.length / 2)),(variablesData p,predicatesData (p.1,p.2.1,p.2.2.2)),edges p.2.2.2)) :=
    PolyT.comp slotsData_poly (PolyT.prodMk (PolyT.prodMk (by fun_prop) (PolyT.prodMk hk hL))
      (PolyT.prodMk (PolyT.prodMk variablesData_poly hp) he))
  exact PolyT.prodMk (by fun_prop) (PolyT.prodMk hk (PolyT.prodMk variablesData_poly (PolyT.prodMk hp hs)))

theorem placementData_eq (g k : Nat) (w ambient : List Unit) (rows : Rows) (hw : w.length = 2*k) :
    placementData (g,w,ambient,rows) = encodePlacement (place g k ambient.length rows) := by
  unfold placementData
  dsimp only
  have hk : w.length / 2 = k := by omega
  rw [hk,binomFromWidth_eq,predicatesData_eq,variablesData]
  dsimp only
  have hL : (statsRun w.length k).1 = databaseSizeRun k := by simp [databaseSizeRun,hw]
  rw [hL,hw]
  rw [slotsData_eq g k ambient.length rows w hw]
  rfl

#print axioms variablesData_poly
#print axioms placementData_poly
#print axioms placementData_eq
#print axioms sameType_eq
#print axioms predicatesData_eq
#print axioms predicatesData_poly
#print axioms swapData_eq
#print axioms swapData_poly
#print axioms edges_poly
#print axioms slotsData_poly
#print axioms slotsData_eq
end GIR.Complexity.PolyTSlotAllocation
