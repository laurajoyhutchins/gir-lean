import GIR.Complexity.Composition.NumberedSparsification
import GIR.Complexity.Composition.NumberedWitnessDerived

namespace GIR.Complexity.PolyTScheduledWidth
open Groundwork GIR.RobustRetrieval GIR.Geography NumberedPolyTWitness

def scale_unary_numbered : UnaryWitness (fun a : Ambient => scheduleScale a.length) := by
  apply unary_of_le (g := fun a : Ambient => a.length+3)
    (unary_add (unary_of_length id') (unary_const 3)) GIR.Complexity.scale_numbered
  intro a
  exact (scheduleScale_le_log a.length).trans
    (Nat.max_le.2 ⟨by omega,(Nat.log2_le_self _).trans (by omega)⟩)

def rate_unary_numbered : UnaryWitness rate := by
  unfold rate
  let h := scale_unary_numbered
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using
    unary_mul (unary_mul (unary_mul (unary_mul h h) h) h) h

def width_unary_numbered : UnaryWitness width :=
  unary_mul (unary_const 2) (GIR.Complexity.universalK_unary_numbered (unary_mul (unary_const 4) rate_unary_numbered))

def widthList_numbered : NumberedPolyTWitness widthList := width_unary_numbered

def cutoff_numbered : NumberedPolyTWitness cutoff := by
  unfold cutoff universalD
  let hq := unary_poly (unary_mul (unary_const 4) rate_unary_numbered)
  let hk := unary_poly (GIR.Complexity.universalK_unary_numbered (unary_mul (unary_const 4) rate_unary_numbered))
  exact sub (sub hk (div (mul (const 1) hk) hq)) (const 1)

end GIR.Complexity.PolyTScheduledWidth

namespace GIR.Complexity.PolyTOccupiedCopies
open Groundwork GIR.Geography GIR.RobustRetrieval NumberedPolyTWitness

def copiesData_numbered : NumberedPolyTWitness copiesData := by
  let hk : NumberedPolyTWitness dataKey := by unfold dataKey; numbered_fun
  let hm : NumberedPolyTWitness (fun ss : List SlotData => ss.map dataKey) :=
    map (f := fun (_ : List SlotData) s => dataKey s) (comp hk (snd id')) id'
  let hd := eraseDups hm
  let ht : NumberedPolyTWitness (fun p : (List SlotData × (Nat × Pair)) × SlotData =>
      dataKey p.2 == p.1.2) :=
    beq' (comp hk (snd id')) (snd (fst id'))
  exact map (filter ht (fst id')) hd

end GIR.Complexity.PolyTOccupiedCopies
