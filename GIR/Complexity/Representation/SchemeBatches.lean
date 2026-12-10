import GIR.Counting.SchemeCounter
import GIR.Complexity.Representation.BatchRecordModel

/-! Bind the preloaded contraction stream to the actual geographic enumeration.
This is an executable source-level generator, not its finite-machine cost proof.
The reverse accumulator avoids repeated append of the growing batch list. -/
namespace GIR.Complexity.SchemeBatches
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ContractionBatch (Batch)

/-- The exact polynomial whose owner-filtered sum is `schemeContract`. -/
def contractPoly (s : Scheme I H) (eta gamma : H) (axis : Nat) (selection : Mask) : Poly :=
  let selected := s.incidences.zip selection
  product s.width ((List.range s.colors).map fun color => schemeClusterSum s eta gamma axis color selected)

def makeBatch (s : Scheme I H) (eta gamma : H) (axis : Nat) (mask : Mask) : Batch :=
  ⟨axis,(contractPoly s eta gamma axis mask).map (termWords binaryNat)⟩

theorem makeBatch_terms (s : Scheme I H) (eta gamma : H) (axis : Nat) (mask : Mask) :
    ((makeBatch s eta gamma axis mask).terms.map TermWords.term) = contractPoly s eta gamma axis mask := by
  unfold makeBatch
  simp only [List.map_map, Function.comp_def, termWords_term binaryNat BatchRecordModel.binaryNat_toNat]
  exact List.map_id _

theorem makeBatch_value (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (mask : Mask) :
    (makeBatch s eta gamma axis mask).value cap = schemeContract s eta gamma axis cap mask := by
  unfold ContractionBatch.Batch.value
  rw [makeBatch_terms]
  rfl

/-- Same nested loops as countWithScheme, retaining every contraction, including
empty polynomials. No filtering by owner or coefficient sign. -/
def batchesRev (s : Scheme I H) (cap : Nat) : List Batch :=
  foldChoices (fun etaFlat acc =>
    let eta := s.unpack etaFlat
    (List.range s.width).foldl (fun acc axis =>
      foldChoices (fun gammaFlat acc =>
        let gamma := s.unpack gammaFlat
        foldMasks (fun mask acc => makeBatch s eta gamma axis mask :: acc)
          s.incidences.length cap [] acc) s.domains [] acc) acc) s.domains [] []

def batches (s : Scheme I H) (cap : Nat) : List Batch := (batchesRev s cap).reverse

private theorem foldl_transport (m : β → γ) (f : β → α → β) (g : γ → α → γ)
    (h : ∀ a x, m (f a x) = g (m a) x) (xs : List α) (z : β) :
    m (xs.foldl f z) = xs.foldl g (m z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons,ih,h]

private theorem choices_transport (m : β → γ) (f : List α → β → β) (g : List α → γ → γ)
    (h : ∀ xs a, m (f xs a) = g xs (m a)) (ds : List (List α)) (pre : List α) (z : β) :
    m (foldChoices f ds pre z) = foldChoices g ds pre (m z) := by
  induction ds generalizing pre z with
  | nil => exact h _ _
  | cons dom rest ih =>
    simp only [foldChoices]
    apply foldl_transport
    intro a v
    exact ih (v::pre) a

private theorem masks_transport (m : β → γ) (f : Mask → β → β) (g : Mask → γ → γ)
    (h : ∀ xs a, m (f xs a) = g xs (m a)) (n cap : Nat) (pre : Mask) (z : β) :
    m (foldMasks f n cap pre z) = foldMasks g n cap pre (m z) := by
  induction n generalizing cap pre z with
  | zero => exact h _ _
  | succ n ih =>
    simp only [foldMasks]
    split <;> simp only [ih]

/-- Map the output of the existing collector by changing only its emitter.
The original traversal, including its order, remains unchanged. -/
theorem batches_map (s : Scheme I H) (cap : Nat) (m : Batch → β) :
    (batches s cap).map m =
      (foldChoices (fun etaFlat acc =>
        (List.range s.width).foldl (fun acc axis =>
          foldChoices (fun gammaFlat acc =>
            foldMasks (fun mask acc =>
              m (makeBatch s (s.unpack etaFlat) (s.unpack gammaFlat) axis mask) :: acc)
              s.incidences.length cap [] acc) s.domains [] acc) acc) s.domains [] []).reverse := by
  unfold batches batchesRev
  rw [List.map_reverse]
  congr 1
  apply choices_transport
  intro etaFlat acc
  apply foldl_transport
  intro a axis
  apply choices_transport
  intro gammaFlat z
  apply masks_transport
  intro mask bs
  rfl

#print axioms batches_map

private def sumValues (cap : Nat) (bs : List Batch) : Int := (bs.map (Batch.value cap)).sum

theorem batchesRev_value (s : Scheme I H) (cap : Nat) :
    sumValues cap (batchesRev s cap) = countWithScheme s cap := by
  unfold batchesRev countWithScheme
  apply choices_transport
  intro etaFlat acc
  apply foldl_transport
  intro a axis
  apply choices_transport
  intro gammaFlat z
  apply masks_transport
  intro mask bs
  simp only [sumValues,List.map_cons,List.sum_cons,makeBatch_value]
  omega

theorem batches_value (s : Scheme I H) (cap : Nat) :
    ((batches s cap).map (Batch.value cap)).sum = countWithScheme s cap := by
  unfold batches
  rw [List.map_reverse,List.sum_reverse]
  exact batchesRev_value s cap

#print axioms makeBatch_terms
#print axioms makeBatch_value
#print axioms batchesRev_value
#print axioms batches_value
end GIR.Complexity.SchemeBatches
