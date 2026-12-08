import Lean

/-! Fixed proposed placement of the finalizer within the DFS data state.
The low ports are reserved only for this local phase; prior construction
must deliver its buckets and headers there. The persistent-port list is
checked against DFSVisit.LeafDone at the separate adapter boundary. -/
namespace GIR.Complexity.Machine.FinalizerPorts

def stackPort (i : Fin 10) : Fin 1220 :=
  match i.val with
  | 0 => 40
  | 1 => 41
  | 2 => 263
  | 3 => 42
  | 4 => 43
  | 5 => 44
  | 6 => 45
  | 7 => 46
  | 8 => 47
  | _ => 48

def persistent : List (Fin 1220) := [256,257,258,259,260,261,262,264,266,267]

theorem stackPort_injective : ∀ i j, stackPort i = stackPort j → i = j := by decide

theorem stackPort_output : stackPort 2 = 263 := rfl

theorem stackPort_footprint : ∀ i, (stackPort i).val < 256 ∨ stackPort i = 263 := by decide

theorem stackPort_persistent : ∀ i, stackPort i ∉ persistent := by decide

theorem stackPort_scratch : ∀ i, stackPort i ≠ 30 := by decide

#print axioms stackPort_injective
#print axioms stackPort_output
#print axioms stackPort_footprint
#print axioms stackPort_persistent
#print axioms stackPort_scratch
end GIR.Complexity.Machine.FinalizerPorts
