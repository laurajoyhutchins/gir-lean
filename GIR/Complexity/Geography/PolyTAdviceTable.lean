import GIR.Geography.PreparedView
import ToTuring.Lib.Int
import ToTuring.Lib.Unary

/-! Actual first-match lookup and explicit advice-domain construction.
The compiler works over finite data, not function-valued accessors. -/
namespace GIR.Complexity.PolyTAdviceTable
open Groundwork GIR.Geography GIR.RobustRetrieval

abbrev LookupInput := List Mask × List Int × Mask

def lookupPairs (keys : List Mask) (values : List Int) (u : Mask) : Int :=
  ((keys.zip values).find? (fun p => decide (p.1 = u))).elim 0 Prod.snd

/-- Includes duplicate keys, unequal list lengths and a missing key. -/
theorem lookupPairs_eq (keys : List Mask) (values : List Int) (u : Mask) :
    lookupPairs keys values u = lookup keys values u := by
  induction keys generalizing values with
  | nil => rfl
  | cons a as ih =>
    cases values with
    | nil => rfl
    | cons v vs =>
      by_cases he : a = u
      · simp [lookupPairs, lookup, he]
      · simpa [lookupPairs, lookup, he] using ih vs

/-- Polynomial time in the actual encoded keys, signed values and query. -/
theorem lookup_poly : PolyT (fun p : LookupInput => lookup p.1 p.2.1 p.2.2) := by
  have hp : PolyT (fun p : LookupInput => p.1.zip p.2.1) :=
    PolyT.zip PolyT.id'.fst PolyT.id'.snd.fst
  have ht : PolyT (fun p : LookupInput × (Mask × Int) =>
      decide (p.2.1 = p.1.2.2)) :=
    PolyT.decide_eq PolyT.id'.snd.fst PolyT.id'.fst.snd.snd
  have hf : PolyT (fun p : LookupInput => (p.1.zip p.2.1).find? (fun e =>
      decide (e.1 = p.2.2))) := PolyT.find? ht hp
  have he : PolyT (fun p : LookupInput =>
      ((p.1.zip p.2.1).find? (fun e => decide (e.1 = p.2.2))).elim 0 Prod.snd) :=
    PolyT.optionElim (f := fun (_ : LookupInput) e => e.2) hf
      (PolyT.const 0) PolyT.id'.snd.snd
  exact he.congr (fun p => lookupPairs_eq p.1 p.2.1 p.2.2)

/-- The actual `hintDomains` computation depends only on the explicit
keys and the list of slots in each occupied block. -/
def domainsFromLists {α β : Type} (keys : List α) (blocks : List (List β)) : List (List Int) :=
  blocks.flatMap (fun b => keys.map (fun _ => (List.range (b.length+1)).map Int.ofNat))

/-- Both loops and the range length are supplied by actual list sizes. -/
theorem domains_poly {α β : Type} [Enc α] [Enc β] :
    PolyT (fun p : List α × List (List β) => domainsFromLists p.1 p.2) := by
  have hu : Unary (fun b : List β => b.length + 1) :=
    Unary.add (Unary.of_length PolyT.id') (Unary.const 1)
  have hr : PolyT (fun b : List β => List.range (b.length+1)) := PolyT.range hu
  have hm : PolyT (fun b : List β => (List.range (b.length+1)).map Int.ofNat) :=
    PolyT.map (f := fun (_ : List β) j => Int.ofNat j) (PolyT.natCast PolyT.id'.snd) hr
  have hs : PolyT (fun p : (List α × List (List β)) × List β =>
      p.1.1.map (fun _ => (List.range (p.2.length+1)).map Int.ofNat)) := by
    apply PolyT.map (l := fun p : (List α × List (List β)) × List β => p.1.1)
      (f := fun p (_ : α) => (List.range (p.2.length+1)).map Int.ofNat)
    · exact PolyT.comp (g := fun p : ((List α × List (List β)) × List β) × α => p.1.2) hm PolyT.id'.fst.snd
    · exact PolyT.id'.fst.fst
  exact PolyT.flatMap (l := fun p : List α × List (List β) => p.2)
    (f := fun p b => p.1.map (fun _ => (List.range (b.length+1)).map Int.ofNat)) hs PolyT.id'.snd

theorem domainsFromLists_eq (p : Prepared) : domainsFromLists p.keys p.blocks = hintDomains p := rfl

#print axioms lookupPairs_eq
#print axioms lookup_poly
#print axioms domains_poly
#print axioms domainsFromLists_eq
end GIR.Complexity.PolyTAdviceTable
