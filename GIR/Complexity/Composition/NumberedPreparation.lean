import GIR.Complexity.Geography.PolyTPreparationResources
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Composition.NumberedHintKeys
import GIR.Complexity.Composition.NumberedScheduledWidth
import GIR.Complexity.Composition.NumberedOccurrenceRun
import GIR.Complexity.Composition.NumberedSlotAllocation
import GIR.Complexity.Composition.NumberedIncidenceProduction

/-! Data-valued ports of the existing certified operations. Original algorithm and resource proofs are retained. -/
namespace GIR.Complexity.PolyTPreparationRun
open Groundwork GIR.Geography GIR.RobustRetrieval GIR.Algebra GIR.Scheme
open PolyTOccupiedCopies PolyTIncidenceProduction PolyTSlotAllocation
open PolyTPlacementArithmetic PolyTScheduledWidth
open PolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def parameters_numbered : PolyTWitness parameters := by
  unfold parameters
  exact PolyTWitness.prodMk (PolyTWitness.comp (unary_poly rate_unary_numbered) PolyTWitness.id'.fst)
    (PolyTWitness.prodMk (PolyTWitness.comp widthList_numbered PolyTWitness.id'.fst)
      (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.comp cutoff_numbered PolyTWitness.id'.fst))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def threshold_numbered : PolyTWitness threshold := by
  let hK : PolyTWitness (fun p : Params => p.1 ^ p.2.1.length) :=
    PolyTWitness.pow_unary (by numbered_fun) (PolyTWitness.unary_of_length (by numbered_fun : PolyTWitness (fun p : Params => p.2.1)))
  let hB : PolyTWitness (fun p : Params => binomFromWidth (p.2.1,p.2.1.length/2)) :=
    PolyTWitness.comp binomFromWidth_numbered (by numbered_fun)
  exact PolyTWitness.add (PolyTWitness.add (PolyTWitness.mul (PolyTWitness.const 3) hK)
    (PolyTWitness.mul (PolyTWitness.mul (PolyTWitness.const 3) (PolyTWitness.pow_const hK 2))
      (PolyTWitness.add (PolyTWitness.add (PolyTWitness.const 1) (PolyTWitness.mul (PolyTWitness.const 2) hK)) (PolyTWitness.mul (PolyTWitness.const 3) (PolyTWitness.pow_const hK 2)))))
    (PolyTWitness.mul (PolyTWitness.pow_const hK 2) hB)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def isDirect_numbered : PolyTWitness isDirect := by
  unfold isDirect
  exact PolyTWitness.decide_lt (by numbered_fun) threshold_numbered

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def zeroAddress_numbered : PolyTWitness zeroAddress := by unfold zeroAddress; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def directIncidences_numbered : PolyTWitness directIncidences := by
  let hz : PolyTWitness (fun q : (Params × (List GIR.CNF.Literal × Nat)) × GIR.CNF.Literal => zeroAddress q.1.1) :=
    PolyTWitness.comp zeroAddress_numbered PolyTWitness.id'.fst.fst
  let hmap : PolyTWitness (fun q : Params × (List GIR.CNF.Literal × Nat) =>
      q.2.1.map fun l => (((q.2.2,l.1),0,[],l.2,[(l.1,1,zeroAddress q.1)]) : IncidenceData)) := by
    apply PolyTWitness.map (f := fun (q : Params × (List GIR.CNF.Literal × Nat)) (l : GIR.CNF.Literal) =>
      (((q.2.2,l.1),0,[],l.2,[(l.1,1,zeroAddress q.1)]) : IncidenceData))
    · exact PolyTWitness.prodMk (PolyTWitness.prodMk (by numbered_fun) (by numbered_fun))
        (PolyTWitness.prodMk (PolyTWitness.const 0) (PolyTWitness.prodMk (PolyTWitness.const [])
          (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.cons' (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk (PolyTWitness.const (1 : Int)) hz)) (PolyTWitness.const [])))))
    · exact PolyTWitness.id'.snd.fst
  unfold directIncidences
  exact PolyTWitness.flatMap hmap (PolyTWitness.comp zipIdx_numbered (by numbered_fun))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def directData_numbered : PolyTWitness directData := by
  let hv : PolyTWitness (fun p : Params => p.2.2.1.map (fun _ => zeroAddress p)) :=
    PolyTWitness.map (f := fun (p : Params) (_ : Unit) => zeroAddress p) (PolyTWitness.comp zeroAddress_numbered PolyTWitness.id'.fst) (by numbered_fun)
  let hp : PolyTWitness (fun p : Params => p.2.2.2.1.map (fun _ => zeroAddress p)) :=
    PolyTWitness.map (f := fun (p : Params) (_ : List GIR.CNF.Literal) => zeroAddress p) (PolyTWitness.comp zeroAddress_numbered PolyTWitness.id'.fst) (by numbered_fun)
  unfold directData
  exact PolyTWitness.prodMk (PolyTWitness.prodMk (PolyTWitness.prodMk (by numbered_fun)
    (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk hv (PolyTWitness.prodMk hp (PolyTWitness.const [])))))
    (PolyTWitness.prodMk (PolyTWitness.const []) (PolyTWitness.prodMk (PolyTWitness.const [[]]) (PolyTWitness.prodMk directIncidences_numbered (PolyTWitness.const 0))))) (PolyTWitness.const 0)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def placement_numbered : PolyTWitness placement := by
  unfold placement
  exact PolyTWitness.comp placementData_numbered (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def finish_numbered : PolyTWitness finish := by
  let hq : PolyTWitness (fun p : Params × List Mask => placement p.1) := PolyTWitness.comp placement_numbered PolyTWitness.id'.fst
  let hb := PolyTWitness.comp PolyTOccupiedCopies.copiesData_numbered hq.snd.snd.snd.snd
  let hc : PolyTWitness (fun p : Params × List Mask => incidencesData
      (((placement p.1).2.2.1,(placement p.1).2.2.2.1,p.1.2.2.2.1,p.1.2.2.2.2),(placement p.1).2.2.2.2)) :=
    PolyTWitness.comp incidencesData_numbered (PolyTWitness.prodMk (PolyTWitness.prodMk hq.snd.snd.fst
      (PolyTWitness.prodMk hq.snd.snd.snd.fst (by numbered_fun))) hq.snd.snd.snd.snd)
  unfold finish
  dsimp only
  exact PolyTWitness.prodMk (PolyTWitness.prodMk hq (PolyTWitness.prodMk PolyTWitness.id'.snd (PolyTWitness.prodMk hb (PolyTWitness.prodMk hc (by numbered_fun))))) (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def begin_numbered : PolyTWitness begin := by
  let hk : PolyTWitness (fun p : Params => PolyTHintKeys.init (p.2.1,p.2.2.2.2)) :=
    PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.const [[]]))
  exact PolyTWitness.ite' (isDirect_numbered.congr (fun p => by cases isDirect p <;> rfl))
    (PolyTWitness.inr' directData_numbered) (PolyTWitness.inl' (PolyTWitness.prodMk PolyTWitness.id' hk))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def advance_numbered : PolyTWitness advance := by
  let ho : PolyTWitness (fun p : Active => PolyTHintKeys.out p.2) := PolyTWitness.comp PolyTHintKeys.out_numbered PolyTWitness.id'.snd
  let hn : PolyTWitness (fun p : Active => (Sum.inl (p.1,PolyTHintKeys.step p.2) : State)) :=
    PolyTWitness.inl' (PolyTWitness.prodMk PolyTWitness.id'.fst (PolyTWitness.comp PolyTHintKeys.step_numbered PolyTWitness.id'.snd))
  let hf : PolyTWitness (fun q : Active × List Mask => (Sum.inr (finish (q.1.1,q.2)) : State)) :=
    PolyTWitness.inr' (PolyTWitness.comp finish_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.fst PolyTWitness.id'.snd))
  let hl := PolyTWitness.optionElim (f := fun (p : Active) (keys : List Mask) => (Sum.inr (finish (p.1,keys)) : State)) ho hn hf
  exact PolyTWitness.sumCore hl (PolyTWitness.inr' PolyTWitness.id')

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
@[instance_reducible] def preparation_numbered : IsPolyTWitness machine where
  enc := inferInstanceAs (Enc State)
  carried := inferInstanceAs (Carried State)
  init := comp (g := parameters) begin_numbered parameters_numbered
  step := advance_numbered
  out := sumCore (const (none : Option Output) : PolyTWitness (fun _ : Active => none)) (some' id')


/-- All three producers come from the existing numbered compiler. No
propositional size witness is selected to obtain these resource fields. -/
def concretePreparationBudget : Nat → Nat :=
  preparationBudgetEnvelope
    (EncodedSize.witnessSizeBound parameters_numbered)
    (EncodedSize.witnessSizeBound directData_numbered)
    (EncodedSize.witnessSizeBound finish_numbered)

def concretePreparationBudgetWitness : PBWitness concretePreparationBudget :=
  preparationBudgetWitness
    (EncodedSize.witnessSizePolynomial parameters_numbered)
    (EncodedSize.witnessSizePolynomial directData_numbered)
    (EncodedSize.witnessSizePolynomial finish_numbered)

theorem concretePreparationBudget_sound (x : Input) :
    budget x ≤ concretePreparationBudget
      (size x + 2^(PolyTHintKeys.keyExponent x.1.length)) :=
  preparationBudget_bound _ _ _
    (EncodedSize.witnessSize_monotone parameters_numbered)
    (EncodedSize.witnessSize_monotone directData_numbered)
    (EncodedSize.witnessSize_monotone finish_numbered)
    (EncodedSize.witnessSize_sound parameters_numbered)
    (EncodedSize.witnessSize_sound directData_numbered)
    (EncodedSize.witnessSize_sound finish_numbered) x

def concretePreparationUniformWitness :
    UniformTimeSpaceWitness (fun time space =>
      ∀ x : Input, ∃ T S : Nat, machine.Runs x T S (expected x) ∧
        T ≤ time (originalVariableCount x) (size x + 2) ∧
        S ≤ space (originalVariableCount x) (size x + 2)) :=
  preparationTimeSpaceWitness _ concretePreparationBudgetWitness concretePreparationBudget_sound

#print axioms concretePreparationUniformWitness

end GIR.Complexity.PolyTPreparationRun

namespace GIR.Complexity.PolyTLeafRun
open Groundwork

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
/-- All occurrence and preparation operations are the original named functions.
Only the compiler certificate for the dense body remains an input. -/
@[instance_reducible] def concreteLeaf_numbered (dense : IsPolyTWitness preparedCounter) :
    IsPolyTWitness geographicLeaf :=
  leaf_numbered preparedCounter PolyTPreparationRun.preparation_numbered dense
    PolyTOccurrenceRun.preparationInput_numbered PolyTOccurrenceRun.finalize_numbered

end GIR.Complexity.PolyTLeafRun

namespace GIR.Complexity.ConstructiveHost
open Groundwork GIR.Contract.V1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assembleFromDense (dense : IsPolyTWitness PolyTLeafRun.preparedCounter) : Program :=
  assembleFromLeaf (PolyTLeafRun.concreteLeaf_numbered dense)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem assembleFromDense_accepts (dense : IsPolyTWitness PolyTLeafRun.preparedCounter) :
    Accepts (assembleFromDense dense) :=
  assembleFromLeaf_accepts (PolyTLeafRun.concreteLeaf_numbered dense)

end GIR.Complexity.ConstructiveHost

