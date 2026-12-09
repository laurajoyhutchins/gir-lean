import GIR.Complexity.Machine.ProducerStages
import GIR.Complexity.Machine.ProducerControlBridge
import GIR.Complexity.Representation.SchemeBatches
import GIR.Complexity.Enumeration.NestedVisits

namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls GIR.Counting GIR.Geography

/-- Append six contiguous, fixed-size controller frames to an arbitrary
arithmetic register/stack allocation. The machine size is independent of
all input radices, masks, and assignments. -/
def controllerPorts (r s : Nat) (i : Fin 6) : Ports (r+24) (s+18) where
  value := ⟨r+4*i.val,by have h := i.isLt; omega⟩
  present := ⟨r+4*i.val+1,by have h := i.isLt; omega⟩
  down := ⟨r+4*i.val+2,by have h := i.isLt; omega⟩
  running := ⟨r+4*i.val+3,by have h := i.isLt; omega⟩
  remaining := ⟨s+3*i.val,by have h := i.isLt; omega⟩
  budget := ⟨s+3*i.val+1,by have h := i.isLt; omega⟩
  path := ⟨s+3*i.val+2,by have h := i.isLt; omega⟩

theorem controllerPorts_valid (r s : Nat) (i : Fin 6) : Valid (controllerPorts r s i) := by
  constructor <;> intro h <;> have he := congrArg Fin.val h <;> simp [controllerPorts] at he

theorem controllerPorts_disjoint (r s : Nat) (i j : Fin 6) (h : i ≠ j) :
    DisjointPorts (controllerPorts r s i) (controllerPorts r s j) := by
  have hne : i.val ≠ j.val := fun he => h (Fin.ext he)
  constructor
  · intro x hx hy
    simp only [registerPorts,List.mem_cons,List.mem_nil_iff,or_false] at hx hy
    rcases hx with rfl|rfl|rfl|rfl <;>
      rcases hy with he|he|he|he <;>
      have hv := congrArg Fin.val he <;> simp only [controllerPorts] at hv <;> omega
  · intro x hx hy
    simp only [stackPorts,List.mem_cons,List.mem_nil_iff,or_false] at hx hy
    rcases hx with rfl|rfl|rfl <;>
      rcases hy with he|he|he <;>
      have hv := congrArg Fin.val he <;> simp only [controllerPorts] at hv <;> omega

/-- All arithmetic ports have strictly smaller indices than the appended
controller frames. -/
theorem controllerRegs_fresh (r s : Nat) (i : Fin 6) (j : Fin (r+24)) (hj : j.val < r) :
    j ∉ registerPorts (controllerPorts r s i) := by
  intro hm
  simp only [registerPorts,List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with he|he|he|he <;> have hv := congrArg Fin.val he <;>
    simp only [controllerPorts] at hv <;> omega

theorem controllerStacks_fresh (r s : Nat) (i : Fin 6) (j : Fin (s+18)) (hj : j.val < s) :
    j ∉ stackPorts (controllerPorts r s i) := by
  intro hm
  simp only [stackPorts,List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with he|he|he <;> have hv := congrArg Fin.val he <;>
    simp only [controllerPorts] at hv <;> omega

/-- The batch-visitation fold obtained directly from the physical digits,
with no intermediate advice-list materialization. -/
def physicalBatchFold (radices : List Nat) (width n cap : Nat)
    (emit : List Int → Nat → List Int → List Bool → β → β) (z : β) : β :=
  foldChoices (fun eta a => foldChoices (fun axis a =>
    foldChoices (fun gamma a => foldMasks
      (fun mask a => emit (eta.map Int.ofNat) (axis.headD 0) (gamma.map Int.ofNat) mask a)
      n cap [] a) (radices.map List.range) [] a)
    [List.range width] [] a) (radices.map List.range) [] z

theorem physicalBatchFold_eq (radices : List Nat) (width n cap : Nat)
    (emit : List Int → Nat → List Int → List Bool → β → β) (z : β) :
    physicalBatchFold radices width n cap emit z =
      foldChoices (fun eta a => (List.range width).foldl (fun a axis =>
        foldChoices (fun gamma a => foldMasks (emit eta axis gamma) n cap [] a)
          (radices.map fun m => (List.range m).map Int.ofNat) [] a) a)
        (radices.map fun m => (List.range m).map Int.ofNat) [] z := by
  unfold physicalBatchFold
  have inner (eta : List Nat) (axis : Nat) (a : β) :
      foldChoices (fun gamma a => foldMasks (emit (eta.map Int.ofNat) axis (gamma.map Int.ofNat)) n cap [] a)
        (radices.map List.range) [] a =
      foldChoices (fun gamma a => foldMasks (emit (eta.map Int.ofNat) axis gamma) n cap [] a)
        (radices.map fun m => (List.range m).map Int.ofNat) [] a := by
    simpa only [List.map_map,Function.comp_def,List.map_nil] using
      choice_map_fold Int.ofNat
        (fun gamma a => foldMasks (emit (eta.map Int.ofNat) axis gamma) n cap [] a)
        (radices.map List.range) [] a
  let innerInt := fun eta axis a => foldChoices (fun gamma a =>
    foldMasks (emit eta axis gamma) n cap [] a)
    (radices.map fun m => (List.range m).map Int.ofNat) [] a
  have axis (eta : List Nat) (a : β) :
      foldChoices (fun w a => foldChoices (fun gamma a =>
        foldMasks (emit (eta.map Int.ofNat) (w.headD 0) (gamma.map Int.ofNat)) n cap [] a)
        (radices.map List.range) [] a) [List.range width] [] a =
      (List.range width).foldl (fun a w => innerInt (eta.map Int.ofNat) w a) a := by
    calc
      _ = foldChoices (fun w a => innerInt (eta.map Int.ofNat) (w.headD 0) a)
          [List.range width] [] a :=
        congrArg (fun cb => foldChoices cb [List.range width] [] a)
          (funext fun w => funext fun a => inner eta (w.headD 0) a)
      _ = _ := choice_singleton_fold (innerInt (eta.map Int.ofNat)) width a
  calc
    _ = foldChoices (fun eta a => (List.range width).foldl
        (fun a w => innerInt (eta.map Int.ofNat) w a) a) (radices.map List.range) [] z :=
      congrArg (fun cb => foldChoices cb (radices.map List.range) [] z)
        (funext fun eta => funext fun a => axis eta a)
    _ = _ := by
      simpa only [List.map_map,Function.comp_def,List.map_nil,innerInt] using
        choice_map_fold Int.ofNat (fun eta a => (List.range width).foldl
          (fun a w => innerInt eta w a) a) (radices.map List.range) [] z

/-- Exact source-level batch order, including empty contraction polynomials. -/
theorem preparedPhysicalBatchFold_eq (p : Prepared) (cap : Nat) :
    let s := preparedView p
    physicalBatchFold (adviceRadices p) s.width s.incidences.length cap
      (fun eta axis gamma mask acc =>
        GIR.Complexity.SchemeBatches.makeBatch s (s.unpack eta) (s.unpack gamma) axis mask :: acc) [] =
      GIR.Complexity.SchemeBatches.batchesRev s cap := by
  dsimp only
  rw [physicalBatchFold_eq,advice_domains] <;> rfl

/-- Fixed controller layout, appended to the five caller-linked services. -/
def fixedProducer (r s : Nat)
    (beginBatch beginCluster visitAssignment endCluster endBatch : Cmd (r+24) (s+18)) :
    Cmd (r+24) (s+18) :=
  producer (controllerPorts r s 0) (controllerPorts r s 1)
    (controllerPorts r s 2) (controllerPorts r s 3) (controllerPorts r s 4)
    (controllerPorts r s 5) beginBatch beginCluster visitAssignment endCluster endBatch

/-- Specialize the composition obligation to actual prepared domains and
per-axis, per-color local widths. The code itself has no Prepared argument. -/
def PreparedProducerPlan (r s : Nat)
    (beginBatch beginCluster visitAssignment endCluster endBatch : Cmd (r+24) (s+18))
    (p : Prepared) (cap B : Nat) (P Q : Predicate (r+24) (s+18)) : Prop :=
  let view := preparedView p
  ProducerPlan (controllerPorts r s 0) (controllerPorts r s 1)
    (controllerPorts r s 2) (controllerPorts r s 3) (controllerPorts r s 4)
    (controllerPorts r s 5) beginBatch beginCluster visitAssignment endCluster endBatch
    (adviceRadices p) view.width view.incidences.length cap view.colors
    (GIR.Complexity.clusterVariableCount view) B P Q

theorem PreparedProducerPlan.execute (r s : Nat)
    (beginBatch beginCluster visitAssignment endCluster endBatch : Cmd (r+24) (s+18))
    (p : Prepared) (cap B : Nat) (P Q : Predicate (r+24) (s+18))
    (h : PreparedProducerPlan r s beginBatch beginCluster visitAssignment endCluster endBatch p cap B P Q) :
    Service (fixedProducer r s beginBatch beginCluster visitAssignment endCluster endBatch) B P Q :=
  ProducerPlan.execute h

#print axioms controllerPorts_valid
#print axioms controllerPorts_disjoint
#print axioms controllerRegs_fresh
#print axioms controllerStacks_fresh
#print axioms physicalBatchFold_eq
#print axioms preparedPhysicalBatchFold_eq
#print axioms PreparedProducerPlan.execute
end GIR.Complexity.ProducerControl
