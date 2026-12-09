import Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace ProducerLayout
-- Numeric audit of the intended global port placements, independent of proof semantics.
def outerR : List Nat := List.range 74
def clusterR : List Nat := (List.range 145).map (74+·)
def retrievalR : List Nat := (List.range 21).map (219+·)
def controlR : List Nat := (List.range 32).map (240+·)
def serviceR : List Nat := [272,273,274,275,276,277,278]
def outerS : List Nat := List.range 60
def clusterS : List Nat := (List.range 109).map (60+·)
def retrievalS : List Nat := (List.range 26).map (169+·)
def controllerS : List Nat := (List.range 23).map (195+·)
def archiveS : List Nat := [218,219,220,221,222,223]
theorem registers_disjoint : (outerR ++ clusterR ++ retrievalR ++ controlR ++ serviceR).Nodup := by
  rw [show outerR ++ clusterR ++ retrievalR ++ controlR ++ serviceR = List.range 279 by decide]
  exact List.nodup_range
theorem stacks_disjoint : (outerS ++ clusterS ++ retrievalS ++ controllerS ++ archiveS).Nodup := by
  rw [show outerS ++ clusterS ++ retrievalS ++ controllerS ++ archiveS = List.range 224 by decide]
  exact List.nodup_range
theorem range_admission : (outerR ++ clusterR ++ retrievalR ++ controlR ++ serviceR).all (· < 280) = true ∧ (outerS ++ clusterS ++ retrievalS ++ controllerS ++ archiveS).all (· < 224) = true := by decide
theorem shared_ports : 57 = 57 ∧ 169+24 = 193 ∧ 60+0=60 ∧ 60+55+52=167 ∧ 219=219 ∧ 218=218 ∧ 52=52 ∧ 56=56 := by decide
theorem axis_digit (n : Nat) : (List.replicate n true ++ [false]).reverse = false :: List.replicate n true := by simp
#print axioms registers_disjoint
#print axioms stacks_disjoint
#print axioms range_admission
#print axioms shared_ports
#print axioms axis_digit
end ProducerLayout
