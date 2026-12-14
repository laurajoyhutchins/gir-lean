import GIR.Complexity.Geography.PolyTPreparationResources
import GIR.Complexity.Composition.NumberedWitnessDerived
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
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def parameters_numbered : NumberedPolyTWitness parameters := by
  unfold parameters
  exact NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp (unary_poly rate_unary_numbered) NumberedPolyTWitness.id'.fst)
    (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp widthList_numbered NumberedPolyTWitness.id'.fst)
      (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.comp cutoff_numbered NumberedPolyTWitness.id'.fst))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def threshold_numbered : NumberedPolyTWitness threshold := by
  let hK : NumberedPolyTWitness (fun p : Params => p.1 ^ p.2.1.length) :=
    NumberedPolyTWitness.pow_unary (by numbered_fun) (NumberedPolyTWitness.unary_of_length (by numbered_fun : NumberedPolyTWitness (fun p : Params => p.2.1)))
  let hB : NumberedPolyTWitness (fun p : Params => binomFromWidth (p.2.1,p.2.1.length/2)) :=
    NumberedPolyTWitness.comp binomFromWidth_numbered (by numbered_fun)
  exact NumberedPolyTWitness.add (NumberedPolyTWitness.add (NumberedPolyTWitness.mul (NumberedPolyTWitness.const 3) hK)
    (NumberedPolyTWitness.mul (NumberedPolyTWitness.mul (NumberedPolyTWitness.const 3) (NumberedPolyTWitness.pow_const hK 2))
      (NumberedPolyTWitness.add (NumberedPolyTWitness.add (NumberedPolyTWitness.const 1) (NumberedPolyTWitness.mul (NumberedPolyTWitness.const 2) hK)) (NumberedPolyTWitness.mul (NumberedPolyTWitness.const 3) (NumberedPolyTWitness.pow_const hK 2)))))
    (NumberedPolyTWitness.mul (NumberedPolyTWitness.pow_const hK 2) hB)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def isDirect_numbered : NumberedPolyTWitness isDirect := by
  unfold isDirect
  exact NumberedPolyTWitness.decide_lt (by numbered_fun) threshold_numbered

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def zeroAddress_numbered : NumberedPolyTWitness zeroAddress := by unfold zeroAddress; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def directIncidences_numbered : NumberedPolyTWitness directIncidences := by
  let hz : NumberedPolyTWitness (fun q : (Params × (List GIR.CNF.Literal × Nat)) × GIR.CNF.Literal => zeroAddress q.1.1) :=
    NumberedPolyTWitness.comp zeroAddress_numbered NumberedPolyTWitness.id'.fst.fst
  let hmap : NumberedPolyTWitness (fun q : Params × (List GIR.CNF.Literal × Nat) =>
      q.2.1.map fun l => (((q.2.2,l.1),0,[],l.2,[(l.1,1,zeroAddress q.1)]) : IncidenceData)) := by
    apply NumberedPolyTWitness.map (f := fun (q : Params × (List GIR.CNF.Literal × Nat)) (l : GIR.CNF.Literal) =>
      (((q.2.2,l.1),0,[],l.2,[(l.1,1,zeroAddress q.1)]) : IncidenceData))
    · exact NumberedPolyTWitness.prodMk (NumberedPolyTWitness.prodMk (by numbered_fun) (by numbered_fun))
        (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const 0) (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const [])
          (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.cons' (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const (1 : Int)) hz)) (NumberedPolyTWitness.const [])))))
    · exact NumberedPolyTWitness.id'.snd.fst
  unfold directIncidences
  exact NumberedPolyTWitness.flatMap hmap (NumberedPolyTWitness.comp zipIdx_numbered (by numbered_fun))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def directData_numbered : NumberedPolyTWitness directData := by
  let hv : NumberedPolyTWitness (fun p : Params => p.2.2.1.map (fun _ => zeroAddress p)) :=
    NumberedPolyTWitness.map (f := fun (p : Params) (_ : Unit) => zeroAddress p) (NumberedPolyTWitness.comp zeroAddress_numbered NumberedPolyTWitness.id'.fst) (by numbered_fun)
  let hp : NumberedPolyTWitness (fun p : Params => p.2.2.2.1.map (fun _ => zeroAddress p)) :=
    NumberedPolyTWitness.map (f := fun (p : Params) (_ : List GIR.CNF.Literal) => zeroAddress p) (NumberedPolyTWitness.comp zeroAddress_numbered NumberedPolyTWitness.id'.fst) (by numbered_fun)
  unfold directData
  exact NumberedPolyTWitness.prodMk (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.prodMk (by numbered_fun)
    (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk hv (NumberedPolyTWitness.prodMk hp (NumberedPolyTWitness.const [])))))
    (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const []) (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const [[]]) (NumberedPolyTWitness.prodMk directIncidences_numbered (NumberedPolyTWitness.const 0))))) (NumberedPolyTWitness.const 0)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def placement_numbered : NumberedPolyTWitness placement := by
  unfold placement
  exact NumberedPolyTWitness.comp placementData_numbered (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def finish_numbered : NumberedPolyTWitness finish := by
  let hq : NumberedPolyTWitness (fun p : Params × List Mask => placement p.1) := NumberedPolyTWitness.comp placement_numbered NumberedPolyTWitness.id'.fst
  let hb := NumberedPolyTWitness.comp PolyTOccupiedCopies.copiesData_numbered hq.snd.snd.snd.snd
  let hc : NumberedPolyTWitness (fun p : Params × List Mask => incidencesData
      (((placement p.1).2.2.1,(placement p.1).2.2.2.1,p.1.2.2.2.1,p.1.2.2.2.2),(placement p.1).2.2.2.2)) :=
    NumberedPolyTWitness.comp incidencesData_numbered (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.prodMk hq.snd.snd.fst
      (NumberedPolyTWitness.prodMk hq.snd.snd.snd.fst (by numbered_fun))) hq.snd.snd.snd.snd)
  unfold finish
  dsimp only
  exact NumberedPolyTWitness.prodMk (NumberedPolyTWitness.prodMk hq (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd (NumberedPolyTWitness.prodMk hb (NumberedPolyTWitness.prodMk hc (by numbered_fun))))) (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def begin_numbered : NumberedPolyTWitness begin := by
  let hk : NumberedPolyTWitness (fun p : Params => PolyTHintKeys.init (p.2.1,p.2.2.2.2)) :=
    NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.const [[]]))
  exact NumberedPolyTWitness.ite' (isDirect_numbered.congr (fun p => by cases isDirect p <;> rfl))
    (NumberedPolyTWitness.inr' directData_numbered) (NumberedPolyTWitness.inl' (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id' hk))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def advance_numbered : NumberedPolyTWitness advance := by
  let ho : NumberedPolyTWitness (fun p : Active => PolyTHintKeys.out p.2) := NumberedPolyTWitness.comp PolyTHintKeys.out_numbered NumberedPolyTWitness.id'.snd
  let hn : NumberedPolyTWitness (fun p : Active => (Sum.inl (p.1,PolyTHintKeys.step p.2) : State)) :=
    NumberedPolyTWitness.inl' (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst (NumberedPolyTWitness.comp PolyTHintKeys.step_numbered NumberedPolyTWitness.id'.snd))
  let hf : NumberedPolyTWitness (fun q : Active × List Mask => (Sum.inr (finish (q.1.1,q.2)) : State)) :=
    NumberedPolyTWitness.inr' (NumberedPolyTWitness.comp finish_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.fst NumberedPolyTWitness.id'.snd))
  let hl := NumberedPolyTWitness.optionElim (f := fun (p : Active) (keys : List Mask) => (Sum.inr (finish (p.1,keys)) : State)) ho hn hf
  exact NumberedPolyTWitness.sumCore hl (NumberedPolyTWitness.inr' NumberedPolyTWitness.id')

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def preparation_numbered : NumberedStepped machine where
  enc := inferInstanceAs (Enc State)
  carried := inferInstanceAs (Carried State)
  init := comp (g := parameters) begin_numbered parameters_numbered
  step := advance_numbered
  out := sumCore (const (none : Option Output) : NumberedPolyTWitness (fun _ : Active => none)) (some' id')


/-- All three producers come from the existing numbered compiler. No
propositional size witness is selected to obtain these resource fields. -/
def concretePreparationBudget : Nat → Nat :=
  preparationBudgetEnvelope
    (EncodedSize.witnessSizeBound parameters_numbered.witness)
    (EncodedSize.witnessSizeBound directData_numbered.witness)
    (EncodedSize.witnessSizeBound finish_numbered.witness)

def concretePreparationBudgetWitness : PBWitness concretePreparationBudget :=
  preparationBudgetWitness
    (EncodedSize.witnessSizePolynomial parameters_numbered.witness)
    (EncodedSize.witnessSizePolynomial directData_numbered.witness)
    (EncodedSize.witnessSizePolynomial finish_numbered.witness)

theorem concretePreparationBudget_sound (x : Input) :
    budget x ≤ concretePreparationBudget
      (size x + 2^(PolyTHintKeys.keyExponent x.1.length)) :=
  preparationBudget_bound _ _ _
    (EncodedSize.witnessSize_monotone parameters_numbered.witness)
    (EncodedSize.witnessSize_monotone directData_numbered.witness)
    (EncodedSize.witnessSize_monotone finish_numbered.witness)
    (EncodedSize.witnessSize_sound parameters_numbered.witness)
    (EncodedSize.witnessSize_sound directData_numbered.witness)
    (EncodedSize.witnessSize_sound finish_numbered.witness) x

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
def concreteLeaf_numbered (dense : NumberedStepped preparedCounter) :
    NumberedStepped geographicLeaf :=
  leaf_numbered preparedCounter PolyTPreparationRun.preparation_numbered dense
    PolyTOccurrenceRun.preparationInput_numbered PolyTOccurrenceRun.finalize_numbered

end GIR.Complexity.PolyTLeafRun

namespace GIR.Complexity.ConstructiveHost
open Groundwork GIR.Contract.V1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assembleFromDense (dense : NumberedStepped PolyTLeafRun.preparedCounter) : Program :=
  assembleFromLeaf (PolyTLeafRun.concreteLeaf_numbered dense)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem assembleFromDense_accepts (dense : NumberedStepped PolyTLeafRun.preparedCounter) :
    Accepts (assembleFromDense dense) :=
  assembleFromLeaf_accepts (PolyTLeafRun.concreteLeaf_numbered dense)

end GIR.Complexity.ConstructiveHost

