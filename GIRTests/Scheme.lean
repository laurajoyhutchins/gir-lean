import GIR.Scheme.AdviceDomain

/-! Verify the abstract interface independently of geographic construction and counting. -/
namespace GIRTests

#check GIR.Scheme.Scheme
#check GIR.Scheme.LinearTerm
#check GIR.Scheme.SchemeValid
#check GIR.Scheme.schemeLinearPart
#check GIR.Scheme.clusterAgree
#check GIR.Scheme.checksAll
#check GIR.Scheme.adviceVectors_width

example : GIR.Scheme.adviceVectors [] = [[]] := by decide
example : GIR.Scheme.adviceVectors [[1, 2], [-1, 0]] =
    [[1, -1], [1, 0], [2, -1], [2, 0]] := by decide
example : GIR.Scheme.adviceVectors [[1], []] = [] := by decide

end GIRTests

-- Inherited obligations refer to the same subject, not a rebuilt certificate.
example {s : GIR.Scheme.Scheme I H} {n cap : Nat} {f : GIR.CNF.Formula}
    (h : GIR.Scheme.SchemeValid s n cap f) :
    GIR.Scheme.SchemeGeometryValid s n cap f := h.geometry

example {s : GIR.Scheme.Scheme I H} {n cap : Nat} {f : GIR.CNF.Formula}
    (h : GIR.Scheme.SchemeValid s n cap f) : 0 < s.width := h.width_pos
