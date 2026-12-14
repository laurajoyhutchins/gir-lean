import GIR.Algebra.PackedCodec

/-! Explicit-axis routing for guarded Kronecker products. No table of
unverified destination indices is provided to the executable. -/
namespace GIR.Algebra.PackedInteger

def routeScan (c : Nat) (s : Nat × List Nat) : Nat × List Nat :=
  (s.1 / guardRadix c, min (c+1) (s.1 % guardRadix c) :: s.2)

def routeFinish (c : Nat) (s : Nat × List Nat) : Option Nat :=
  if s.1 ≤ c then some (s.2.foldl (fun acc d => guardRadix c * acc + d) s.1)
  else none

def route (c : Nat) (axes : List Bool) (i : Nat) : Option Nat :=
  routeFinish c (axes.foldl (fun s _ => routeScan c s) (i,[]))

theorem guardRankTarget_zero (c i : Nat) :
    guardRankTarget c 0 i = if i ≤ c then some i else none := by
  by_cases h : i ≤ c <;> simp [guardRankTarget, unrank, OwnershipQuotient.project, rank, h]

theorem guardRankTarget_succ (c a i : Nat) :
    guardRankTarget c (a+1) i =
      (guardRankTarget c a (i / guardRadix c)).map
        (fun k => guardRadix c * k + min (c+1) (i % guardRadix c)) := by
  unfold guardRankTarget
  simp only [unrank, OwnershipQuotient.project]
  cases OwnershipQuotient.project c a (unrank (guardRadix c) a (i / guardRadix c)) <;>
    simp [rank, Nat.add_comm]

private theorem route_aux (c : Nat) (axes : List Bool) (i : Nat) (ds : List Nat) :
    routeFinish c (axes.foldl (fun s _ => routeScan c s) (i,ds)) =
      (guardRankTarget c axes.length i).map (fun k =>
        ds.foldl (fun acc d => guardRadix c * acc + d) k) := by
  induction axes generalizing i ds with
  | nil => by_cases h : i ≤ c <;> simp [routeFinish, guardRankTarget_zero, h]
  | cons x xs ih =>
    rw [List.foldl_cons, routeScan, ih, List.length_cons, guardRankTarget_succ]
    cases guardRankTarget c xs.length (i / guardRadix c) <;> rfl

theorem route_eq (c : Nat) (axes : List Bool) (i : Nat) :
    route c axes i = guardRankTarget c axes.length i := by
  unfold route
  rw [route_aux]
  cases guardRankTarget c axes.length i <;> rfl

/-- List view of a single guarded scatter, used by the typed compiler. -/
def routeStep (c : Nat) (axes : List Bool) (out : List Int) (t : Int × Nat) : List Int :=
  match route c axes t.2 with
  | none => out
  | some j => out.modify j (·+t.1)

theorem routeStep_array (c : Nat) (axes : List Bool) (out : Array Int) (t : Int × Nat) :
    routeStep c axes out.toList t = (guardStep c axes.length out t).toList := by
  unfold routeStep guardStep
  rw [route_eq]
  cases guardRankTarget c axes.length t.2 <;> simp [Array.toList_modify]

private theorem routeFold_array (c : Nat) (axes : List Bool) (ts : List (Int × Nat)) (out : Array Int) :
    ts.foldl (routeStep c axes) out.toList = (ts.foldl (guardStep c axes.length) out).toList := by
  induction ts generalizing out with
  | nil => rfl
  | cons t ts ih => rw [List.foldl_cons, List.foldl_cons, routeStep_array, ih]

def routeScatter (c : Nat) (axes : List Bool) (ds zeros : List Int) : List Int :=
  (ds.zipIdx).foldl (routeStep c axes) zeros

theorem routeScatter_eq (c : Nat) (axes : List Bool) (ds : List Int) :
    routeScatter c axes ds (List.replicate (guardCells c axes.length) 0) =
      (guardFold c axes.length ds).toList := by
  unfold routeScatter guardFold guardFoldFrom
  rw [← routeFold_array]
  simp

/-- All digit/axis allocations explicit; no host routing oracle. -/
def allocatedGuardProduct (c h : Nat) (axes slots : List Bool) (xs ys zeros : List Int) : List Int :=
  routeScatter c axes (foldPackedProduct h slots xs ys) zeros

theorem allocatedGuardProduct_eq (c h : Nat) (axes slots : List Bool) (xs ys : List Int)
    (hslots : slots.length = guardCells c axes.length) :
    allocatedGuardProduct c h axes slots xs ys (List.replicate (guardCells c axes.length) 0) =
      (guardFold c axes.length (packedProduct (h+1 : Nat) (guardCells c axes.length)
        (pack (2*((h+1 : Nat):Int)) xs) (pack (2*((h+1 : Nat):Int)) ys))).toList := by
  rw [allocatedGuardProduct, foldPackedProduct_eq, hslots, routeScatter_eq]

#print axioms route_eq
#print axioms allocatedGuardProduct_eq
end GIR.Algebra.PackedInteger
