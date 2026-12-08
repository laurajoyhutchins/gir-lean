import GIR.Complexity.CoordinateVectorOutput
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-! Uniform local resource envelope for the actual serialized key
addition command. No cost is assigned to a semantic zip operation.
The input coordinate magnitude bound is supplied by the polynomial
degree invariant at the eventual call site. -/
namespace GIR.Complexity.CoordinateVectorResources
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open CoordinatePairWriter (Data stepBudget)

def perCoordinate (H : Nat) : Nat :=
  22*(H+1)+35+CoordinateAddition.budget (H+1) (H+1)+8*(H+2)

def allowance (H W : Nat) : Nat :=
  11+(perCoordinate H+2+11*(H+2)+19)*W

theorem sum_width (H x y : Nat) (hx : x ≤ 2^H) (hy : y ≤ 2^H) :
    (binaryNat (x+y)).length ≤ H+2 := by
  have h : x+y ≤ 2^(H+1) := by
    rw [Nat.pow_succ]
    omega
  exact binaryNat_length_le h

theorem stepBudget_le (H x y : Nat) (hx : x ≤ 2^H) (hy : y ≤ 2^H) :
    stepBudget x y ≤ perCoordinate H := by
  have h1 := binaryNat_length_le hx
  have h2 := binaryNat_length_le hy
  have h3 := sum_width H x y hx hy
  have h4 := CoordinateAddition.budget_le _ _ (H+1) h1 h2
  change 11*((binaryNat x).length+(binaryNat y).length)+35+
    CoordinateAddition.budget (binaryNat x).length (binaryNat y).length+
    8*(binaryNat (x+y)).length ≤
      22*(H+1)+35+CoordinateAddition.budget (H+1) (H+1)+8*(H+2)
  omega

theorem loopBudget_le (H : Nat) (xs ys : List Nat)
    (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x ≤ 2^H) (hy : ∀ y ∈ ys, y ≤ 2^H) :
    CoordinateVectorLoop.budget xs ys ≤ 1+(perCoordinate H+2)*xs.length := by
  induction xs generalizing ys with
  | nil => simp [CoordinateVectorLoop.budget]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      have hs := stepBudget_le H x y (hx x (by simp)) (hy y (by simp))
      have ht := ih ys hlen'
        (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun a ha => hy a (List.mem_cons_of_mem _ ha))
      simp only [CoordinateVectorLoop.budget,List.length_cons,Nat.mul_succ]
      omega

theorem outputWidths_le (H : Nat) (xs ys : List Nat)
    (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x ≤ 2^H) (hy : ∀ y ∈ ys, y ≤ 2^H) :
    let records := (List.zipWith (·+·) xs ys).map binaryNat
    records.length = xs.length ∧
    (records.map List.length).sum ≤ (H+2)*xs.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      have hs := sum_width H x y (hx x (by simp)) (hy y (by simp))
      obtain ⟨hl,ht⟩ := ih ys hlen'
        (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun a ha => hy a (List.mem_cons_of_mem _ ha))
      dsimp at hl ht
      simp only [List.zipWith,List.map_cons,List.length_cons,List.sum_cons,Nat.mul_succ]
      exact ⟨by omega,by omega⟩

theorem time_le (H W : Nat) (xs ys : List Nat)
    (hlen : xs.length = ys.length) (hw : xs.length ≤ W)
    (hx : ∀ x ∈ xs, x ≤ 2^H) (hy : ∀ y ∈ ys, y ≤ 2^H) :
    CoordinateVectorLoop.budget xs ys+10+
      11*(((List.zipWith (·+·) xs ys).map binaryNat).map List.length).sum+
      19*((List.zipWith (·+·) xs ys).map binaryNat).length ≤ allowance H W := by
  have hb := loopBudget_le H xs ys hlen hx hy
  obtain ⟨hl,hs⟩ := outputWidths_le H xs ys hlen hx hy
  dsimp at hl hs
  rw [hl]
  have hsum := Nat.mul_le_mul_left 11 hs
  have hmono := Nat.mul_le_mul_left (perCoordinate H+2+11*(H+2)+19) hw
  have he : (perCoordinate H+2+11*(H+2)+19)*xs.length =
      (perCoordinate H+2)*xs.length+11*((H+2)*xs.length)+19*xs.length := by
    simp only [Nat.add_mul,Nat.mul_assoc]
  rw [he] at hmono
  unfold allowance
  omega

def program := compiled CoordinateVectorOutput.command 8 0

/-- One fixed compiled instruction table, exact canonical output,
uniform time in vector width and coordinate bit width, and an
all-prefix space bound. The initial physical volume is not free. -/
theorem execution (H W : Nat) (xs ys : List Nat)
    (hlen : xs.length = ys.length) (hw : xs.length ≤ W)
    (hx : ∀ x ∈ xs, x ≤ 2^H) (hy : ∀ y ∈ ys, y ≤ 2^H)
    (d : Data) (leftSuffix rightSuffix : List Bool)
    (hl : d.stacks 8 = encodeRecords (xs.map binaryNat) ++ leftSuffix)
    (hr : d.stacks 9 = encodeRecords (ys.map binaryNat) ++ rightSuffix)
    (ha : d.stacks 12 = encodeRecords []) (hready : CoordinateVectorLoop.ready d) :
    ∃ t : Nat, ∃ e : Data, Trace program t
      (d.withPC (some program.entry)) (e.withPC none) ∧
      t ≤ allowance H W ∧
      e.stacks 0 = InsertionKeyMachine.keyPayload (List.zipWith (·+·) xs ys) ∧
      e.stacks 8 = leftSuffix ∧ e.stacks 9 = rightSuffix ∧ e.stacks 12 = [] ∧
      ∀ j c, j ≤ t → Trace program j (d.withPC (some program.entry)) c →
        dataBits c ≤ stackBits d.stacks+allowance H W := by
  obtain ⟨t,e,ht,hb,he0,he8,he9,he12⟩ :=
    CoordinateVectorOutput.command_eval xs ys hlen d leftSuffix rightSuffix hl hr ha hready
  have hbound := time_le H W xs ys hlen hw hx hy
  refine ⟨t+1,e,compiled_halt_trace ht 8 0,by omega,he0,he8,he9,he12,?_⟩
  intro j c hj htrace
  have h := trace_dataBits program htrace
  change dataBits c ≤ stackBits d.stacks+j at h
  omega

#print axioms sum_width
#print axioms stepBudget_le
#print axioms loopBudget_le
#print axioms outputWidths_le
#print axioms time_le
#print axioms execution
end GIR.Complexity.CoordinateVectorResources
