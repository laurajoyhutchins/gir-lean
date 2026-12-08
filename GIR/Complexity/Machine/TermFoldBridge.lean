import GIR.Complexity.Representation.TermRecords

namespace GIR.Complexity

def optionalTermStep (cap axis : Nat) (s : Option SignedTotals) (bits : List Bool) : Option SignedTotals :=
  s.bind (fun a => termStep cap axis a bits)

theorem termFold_none (cap axis : Nat) (records : List (List Bool)) :
    records.foldl (optionalTermStep cap axis) none = none := by
  induction records with
  | nil => rfl
  | cons b bs ih => exact ih

theorem termFoldBridge (cap axis : Nat) (records : List (List Bool)) (s : SignedTotals) :
    records.foldl (optionalTermStep cap axis) (some s) = scanRecords cap axis records s := by
  induction records generalizing s with
  | nil => rfl
  | cons bits rest ih =>
    rw [List.foldl_cons]
    cases h : termStep cap axis s bits with
    | none =>
      simpa [optionalTermStep, h, scanRecords, List.foldlM_cons] using termFold_none cap axis rest
    | some a => simpa [optionalTermStep,h,scanRecords,List.foldlM_cons] using ih a

#print axioms termFold_none
#print axioms termFoldBridge
end GIR.Complexity
