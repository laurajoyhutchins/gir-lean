import GIR.Complexity.Composition.PolyTAssignmentClauses
import GIR.Complexity.Geography.PolyTHintVector

/-! Compile the two actual split-advice comparisons using the existing
hint-vector certificate. The explicit bit vector is constructed from the
finite cluster assignment, not supplied as an oracle. -/
namespace GIR.Complexity.PolyTAssignmentFactors
open Groundwork GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTContractionRun PolyTContractionTable PolyTIncidenceProduction PolyTOccupiedCopies
set_option maxHeartbeats 300000
set_option maxRecDepth 4096

abbrev FullBitsInput := List Address × Assignment

def fullBits (p : FullBitsInput) : List Bool :=
  (List.range p.1.length).map (fun j => assigned (p.2,j))

theorem fullBits_poly : PolyT fullBits := by
  unfold fullBits
  exact PolyT.map (f := fun (p : FullBitsInput) j => assigned (p.2,j))
    (PolyT.comp assigned_poly (PolyT.prodMk PolyT.id'.fst.snd PolyT.id'.snd))
    (PolyT.range (Unary.of_length PolyT.id'.fst))

theorem fullBits_lookup (p : FullBitsInput) (h : ∀ q ∈ p.2, q.1 < p.1.length) (j : Nat) :
    (fullBits p).getD j false = assigned (p.2,j) := by
  by_cases hj : j < p.1.length
  · unfold fullBits
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hj)]
    simp
  · have he : assigned (p.2,j) = false := by
      cases hh : assigned (p.2,j) with
      | false => rfl
      | true =>
        unfold assigned at hh
        obtain ⟨q,hq,he⟩ := List.any_eq_true.mp hh
        have hh' := (Bool.and_eq_true_iff.mp he).1
        have hq' : q.1 = j := beq_iff_eq.mp hh'
        have hb := h q hq
        omega
    rw [he,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simpa [fullBits] using Nat.le_of_not_gt hj)]
    rfl

/-- Generalize the existing vector transport only to logical default reads,
which are required by the unconditional PolyT contract. -/
theorem vector_exact (keys : List Mask) (b : List SlotData) (axis : Nat)
    (right : Bool) (bits : List Bool) :
    PolyTHintVector.vector (keys,axis,right,bits,b.map (fun s => (s.2.2.2,s.1.2))) =
      hintVector keys (b.map decodeSlot) (fun j => bits.getD j false)
        (fun s => s.mask[axis]! == right) := by
  unfold PolyTHintVector.vector hintVector
  apply List.map_congr_left
  intro u _
  unfold PolyTHintVector.keyCount
  rw [List.filter_map,List.filter_map,List.length_map,List.length_map]
  congr 1
  congr 1
  apply List.filter_congr
  intro s _
  simp [PolyTHintVector.keep,decodeSlot,Function.comp_def,List.getElem!_eq_getElem?_getD,List.getD_eq_getElem?_getD]

abbrev CheckContext := List Mask × Hints × Hints × Nat × Nat × List Bool
abbrev VectorQuery := CheckContext × Bool × List SlotData

def vectorFor (p : VectorQuery) : List Int :=
  PolyTHintVector.vector (p.1.1,p.1.2.2.2.1,p.2.1,p.1.2.2.2.2.2,
    p.2.2.map fun s => (s.2.2.2,s.1.2))

theorem vectorFor_poly : PolyT vectorFor := by
  unfold vectorFor
  have hs : PolyT (fun p : VectorQuery => p.2.2.map fun s => (s.2.2.2,s.1.2)) :=
    PolyT.map (f:=fun (_ : VectorQuery) (s : SlotData) => (s.2.2.2,s.1.2)) (by fun_prop) PolyT.id'.snd.snd
  exact PolyT.comp PolyTHintVector.vector_poly
    (PolyT.prodMk PolyT.id'.fst.fst (PolyT.prodMk PolyT.id'.fst.snd.snd.snd.fst
      (PolyT.prodMk PolyT.id'.snd.fst (PolyT.prodMk PolyT.id'.fst.snd.snd.snd.snd.snd hs))))

abbrev BlockInput := CheckContext × (List SlotData × Nat)
abbrev BlockHeadInput := BlockInput × SlotData

def blockHeadCheck (p : BlockHeadInput) : Bool :=
  let ctx := p.1.1
  let b := p.1.2.1
  let i := p.1.2.2
  let s := p.2
  let a := ctx.2.2.2.1
  let color := ctx.2.2.2.2.1
  let l := s.2.2.1.1.getD a 0
  let r := s.2.2.1.2.getD a 0
  let eta := ctx.2.1.getD i []
  let gamma := ctx.2.2.1.getD i []
  (color != l || vectorFor (ctx,false,b) == gamma) &&
    (color != r || PolyTContractionTable.add gamma (vectorFor (ctx,true,b)) == eta)

theorem blockHeadCheck_poly : PolyT blockHeadCheck := by
  let C := BlockHeadInput
  have a : PolyT (fun p : C => p.1.1.2.2.2.1) := PolyT.id'.fst.fst.snd.snd.snd.fst
  have color : PolyT (fun p : C => p.1.1.2.2.2.2.1) := PolyT.id'.fst.fst.snd.snd.snd.snd.fst
  have l := PolyT.getD (PolyT.id'.snd.snd.snd.fst.fst : PolyT (fun p : C => p.2.2.2.1.1)) a (PolyT.const 0)
  have r := PolyT.getD (PolyT.id'.snd.snd.snd.fst.snd : PolyT (fun p : C => p.2.2.2.1.2)) a (PolyT.const 0)
  have eta := PolyT.getD (PolyT.id'.fst.fst.snd.fst : PolyT (fun p : C => p.1.1.2.1)) PolyT.id'.fst.snd.snd (PolyT.const [])
  have gamma := PolyT.getD (PolyT.id'.fst.fst.snd.snd.fst : PolyT (fun p : C => p.1.1.2.2.1)) PolyT.id'.fst.snd.snd (PolyT.const [])
  have v (b : Bool) : PolyT (fun p : C => vectorFor (p.1.1,b,p.1.2.1)) :=
    PolyT.comp vectorFor_poly (PolyT.prodMk PolyT.id'.fst.fst (PolyT.prodMk (PolyT.const b) PolyT.id'.fst.snd.fst))
  have h := PolyT.comp addData_poly (PolyT.prodMk gamma (v true))
  exact PolyT.and' (PolyT.or' (PolyT.not' (PolyT.beq' color l)) (PolyT.beq' (v false) gamma))
    (PolyT.or' (PolyT.not' (PolyT.beq' color r)) (PolyT.beq' h eta))

def blockCheck (p : BlockInput) : Bool := p.2.1.head?.elim true (fun s => blockHeadCheck (p,s))

theorem blockCheck_poly : PolyT blockCheck := by
  unfold blockCheck
  exact PolyT.optionElim (f:=fun (p : BlockInput) s => blockHeadCheck (p,s))
    (PolyT.head? PolyT.id'.snd.fst) (PolyT.const true) blockHeadCheck_poly

abbrev ChecksInput := CheckContext × List (List SlotData)

def checks (p : ChecksInput) : Bool := p.2.zipIdx.all fun b => blockCheck (p.1,b)

theorem checks_poly : PolyT checks := by
  unfold checks
  exact PolyT.all (f:=fun (p : ChecksInput) b => blockCheck (p.1,b))
    (PolyT.comp blockCheck_poly (PolyT.prodMk PolyT.id'.fst.fst PolyT.id'.snd))
    (PolyT.comp zipIdx_poly PolyT.id'.snd)

/-- Exact full local check. It includes the empty block convention and
both sides of every occupied copy. -/
theorem checks_eq (ctx : CheckContext) (bs : List (List SlotData)) (p : Prepared)
    (hk : p.keys = ctx.1) (hb : p.blocks = bs.map (List.map decodeSlot)) :
    checks (ctx,bs) = localChecks p ctx.2.1 ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2.1
      (fun j => ctx.2.2.2.2.2.getD j false) := by
  unfold checks localChecks
  rw [hk,hb]
  simp only [List.zipIdx_eq_zip_range',List.length_map]
  rw [List.zip_map_left, List.all_map]
  apply List.all_congr rfl
  intro z
  rcases z with ⟨b,i⟩
  cases b with
  | nil => rfl
  | cons s b =>
    have h₁ := vector_exact ctx.1 (s::b) ctx.2.2.2.1 false ctx.2.2.2.2.2
    have h₂ := vector_exact ctx.1 (s::b) ctx.2.2.2.1 true ctx.2.2.2.2.2
    simp only [blockCheck,List.head?_cons,Option.elim_some,blockHeadCheck,vectorFor]
    rw [h₁,h₂]
    simp [decodeSlot,PolyTContractionTable.add,List.getElem!_eq_getElem?_getD,List.getD_eq_getElem?_getD]
    rfl

#print axioms fullBits_lookup
#print axioms fullBits_poly
#print axioms checks_poly
#print axioms checks_eq
end GIR.Complexity.PolyTAssignmentFactors
