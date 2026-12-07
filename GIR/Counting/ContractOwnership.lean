import GIR.Algebra.OwnershipPartition
import GIR.Counting.SelectionDegree

/-! The actual cluster product is exhaustively partitioned by its owner
filters for each valid fixed axis, advice pair and full-width selection. -/
namespace GIR.Counting
open GIR.RobustRetrieval

theorem schemeValid_contract_owner_partition (s : Scheme I H) (h : SchemeValid s n cap f)
    (eta gamma : H) (axis : Nat) (m : Mask)
    (ha : axis < s.width) (hm : m.length = s.incidences.length) :
    let p := product s.width ((List.range s.colors).map fun c =>
      schemeClusterSum s eta gamma axis c (s.incidences.zip m))
    ((List.range s.width).map fun i =>
      ((p.filter fun (e,_) => owner cap e == some i).map Prod.snd).sum).sum = atOne p :=
  degreeWindow_owner_filter_sum (schemeValid_contract_degreeWindow s h eta gamma axis m ha hm) h.width_pos

#print axioms schemeValid_contract_owner_partition
end GIR.Counting
