import GIR.Complexity.Machine.ProducerClusterReplay
import GIR.Complexity.Mathematical.ProducerResources

/-! Bound the concrete cluster admission service, not a semantic
precomputation. The old scratch lengths and the live serialized
prepared rows are explicit boundary invariants. -/
namespace GIR.Complexity.ProducerClusterResources
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.Counting GIR.Geography GIR.Scheme GIR.Algebra GIR.RobustRetrieval
open Mathematical.ProducerResources

private theorem sum_map_mono (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem mem_length_le (xs : List (List Bool)) (x : List Bool) (h : x ∈ xs) :
    x.length ≤ (xs.map List.length).sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    simp only [List.map_cons,List.sum_cons]
    rcases h with rfl|h
    · omega
    · have hy := ih h
      omega

/-- Extraction cannot enlarge the total coordinate payload relative to
the row payloads from which the coordinates are actually read. -/
theorem coordinateVolume_le (p : Prepared) (axis : Nat)
    (ha : ∀ row ∈ p.placement.variables, axis < row.length) :
    ((ProducerClusterWidth.coordinateRecords p axis).map List.length).sum ≤
      ((ProducerCoordinateColumn.preparedRows p).map List.length).sum := by
  unfold ProducerClusterWidth.coordinateRecords ProducerCoordinateColumn.preparedRows
  simp only [List.map_map,Function.comp_def]
  apply sum_map_mono
  intro row hr
  have hh := ha row hr
  have hm : binaryNat row[axis]! ∈ row.map binaryNat :=
    List.mem_map.mpr ⟨row[axis],List.getElem_mem hh,by rw [getElem!_pos row axis hh]⟩
  have hs := mem_length_le (row.map binaryNat) _ hm
  rw [encodeRecords_length]
  omega

theorem queryLength_le (c : Nat) : (binaryNat c).length ≤ c+1 := by
  have h : c ≤ 2^c := by
    induction c with
    | zero => decide
    | succ c ih =>
      have hp := Nat.two_pow_pos c
      rw [Nat.pow_succ]
      omega
  exact binaryNat_length_le h

/-- Width of the actual nested row archive, under the admitted coordinate
and row-count bounds. This does not assume a free runtime serializer. -/
theorem rowArchive_le (p : Prepared) (N W C : Nat)
    (hn : p.placement.variables.length ≤ N)
    (hw : ∀ a ∈ p.placement.variables, a.length ≤ W)
    (hc : ∀ a ∈ p.placement.variables, ∀ c ∈ a, c ≤ C) :
    (encodeRecords (ProducerCoordinateColumn.preparedRows p)).length ≤
      1+(4*W*(C+2)+4)*N := by
  have hrow : ∀ bits ∈ ProducerCoordinateColumn.preparedRows p,
      bits.length ≤ 1+(2*(C+1)+2)*W := by
    intro bits hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    have h := encodeRecords_length_le (a.map binaryNat) (C+1) (by
      intro b hb
      obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hb
      exact (queryLength_le c).trans (by have := hc a ha c hc'; omega))
    simp only [List.length_map] at h
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hw a ha)) 1)
  have h := encodeRecords_length_le _ _ hrow
  have hlen : (ProducerCoordinateColumn.preparedRows p).length = p.placement.variables.length := by
    simp [ProducerCoordinateColumn.preparedRows]
  rw [hlen] at h
  calc
    _ ≤ 1+(2*(1+(2*(C+1)+2)*W)+2)*N :=
      h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) 1)
    _ = _ := by ring

/-- A bound in terms of the real row archive A and numerical dimensions R.
The row-reader cost is linear in each payload; the quadratic digit
conversion is included. No width or membership value is preloaded. -/
theorem admission_le (p : Prepared) (axis color old R A : Nat)
    (ha : ∀ row ∈ p.placement.variables, axis < row.length)
    (haxis : axis ≤ R) (hcolor : color ≤ R) (hold : old ≤ R)
    (hwidth : ProducerClusterAdmission.width p axis color ≤ R)
    (hrows : (encodeRecords (ProducerCoordinateColumn.preparedRows p)).length ≤ A) :
    ProducerClusterAdmission.allowance p axis color old ≤
      (80*R+200)*A+8*R*R+100*R+100 := by
  let rows := ProducerCoordinateColumn.preparedRows p
  let coords := ProducerClusterWidth.coordinateRecords p axis
  let L := (rows.map List.length).sum
  let Q := (coords.map List.length).sum
  let N := rows.length
  have hn : coords.length = N := by
    simp [coords,N,rows,ProducerCoordinateColumn.preparedRows,ProducerClusterWidth.coordinateRecords]
  have hq : Q ≤ L := coordinateVolume_le p axis ha
  rw [encodeRecords_length] at hrows
  change 2*L+2*N+1 ≤ A at hrows
  have hcol := RecordPrograms.budget_le_linear (ProducerCoordinateColumn.rowCost axis) rows
    40 (40*(axis+1)+41) (by intro bits _; unfold ProducerCoordinateColumn.rowCost; ring_nf; omega)
  have hwidthCost := RecordPrograms.budget_le_linear
    (fun bits => 20*(bits.length+(binaryNat color).length+1)+5) coords
    20 (20*((binaryNat color).length+1)+5) (by intro bits _; ring_nf; omega)
  have hbin := queryLength_le color
  have hcoeff1 : 40*(axis+1)+41+7 ≤ 40*R+88 := by omega
  have hcoeff2 : 20*((binaryNat color).length+1)+5+7 ≤ 20*R+52 := by omega
  have hcol' : RecordPrograms.budget (ProducerCoordinateColumn.rowCost axis) rows ≤
      46*L+(40*R+88)*N :=
    hcol.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcoeff1) _)
  have hwidth' : RecordPrograms.budget
      (fun bits => 20*(bits.length+(binaryNat color).length+1)+5) coords ≤
      26*Q+(20*R+52)*N := by
    rw [← hn]
    exact hwidthCost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcoeff2) _)
  have hcolor2 := Nat.mul_le_mul hcolor hcolor
  have hterm : (40*R+88)*N+(20*R+52)*N ≤ (60*R+140)*A := by
    rw [← Nat.add_mul,show 40*R+88+(20*R+52) = 60*R+140 by omega]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold ProducerClusterAdmission.allowance ProducerClusterAdmission.columnCost
    ProducerClusterAdmission.digitCost ProducerClusterAdmission.widthCost
  change 4+RecordPrograms.budget (ProducerCoordinateColumn.rowCost axis) rows+
    (11*Q+19*N+6)+(8*color*color+40*color+61)+
    (4+RecordPrograms.budget
      (fun bits => 20*(bits.length+(binaryNat color).length+1)+5) coords)+
    4*old+14*ProducerClusterAdmission.width p axis color+19 ≤ _
  have hlinear' : 46*L+11*Q+19*N+26*Q ≤ 60*A := by omega
  have htotal' : (60*R+140)*A+60*A ≤ (80*R+200)*A := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have h8 : 8*color*color ≤ 8*R*R := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 8 hcolor2
  omega

/-- Charge the actual initial workspace cleanup, not just the fresh
row archive. The thirteen disposable words and three source words
are bounded at the entry of this command. -/
theorem replayPreparation_le (d : ProducerClusterReplay.Data) (A : Nat)
    (hs : ∀ i, (d.stacks i).length ≤ A) :
    ProducerClusterReplay.preparationCost d ≤ 47*A+56 := by
  have h := BatchVolumeArithmetic.sum_le_count_mul
    ProducerClusterReplay.scratchPorts
    (fun i => 2*(d.stacks i).length+3) (2*A+3)
    (by intro i _; have := hs i; omega)
  change _ ≤ 13*(2*A+3) at h
  have h16 := hs 16
  have h17 := hs 17
  have h18 := hs 18
  unfold ProducerClusterReplay.preparationCost
  omega

/-- Compose the bound with the actual measured replay command, retaining
the exact cluster membership and assignment readiness conclusion. -/
theorem replay_bounded (p : Prepared) (axis color old R A : Nat)
    (d : ProducerClusterReplay.Data)
    (ha : ∀ row ∈ p.placement.variables, axis < row.length)
    (haxis : axis ≤ R) (hcolor : color ≤ R) (hold : old ≤ R)
    (hwidth : ProducerClusterAdmission.width p axis color ≤ R)
    (h : ProducerClusterReplay.Ready p axis color old d)
    (hs : ∀ i, (d.stacks i).length ≤ A) :
    ∃ t e, Eval ProducerClusterReplay.command t d e ∧
      t ≤ (80*R+247)*A+8*R*R+100*R+157 ∧
      e.stacks 10 = ProducerClusterAdmission.membership p axis color ∧
      e.stacks 11 = List.replicate (ProducerClusterAdmission.width p axis color) true ∧
      ProducerControl.MaskReady ProducerClusterReplay.assignment
        (fun (_ : Unit) _ => True)
        (ProducerClusterAdmission.width p axis color)
        (ProducerClusterAdmission.width p axis color) () e ∧
      e.stacks 16 = d.stacks 16 ∧ e.stacks 17 = d.stacks 17 ∧ e.stacks 18 = d.stacks 18 := by
  have hrows := hs 16
  rw [h.rows] at hrows
  have hc := admission_le p axis color old R A ha haxis hcolor hold hwidth hrows
  have hp := replayPreparation_le d A hs
  obtain ⟨t,e,he,ht,hm,hw,hr,h16,h17,h18⟩ :=
    ProducerClusterReplay.command_eval p axis color old d ha h
  have hmul : (80*R+247)*A = (80*R+200)*A+47*A := by
    rw [← Nat.add_mul]
  refine ⟨t,e,he,?_,hm,hw,hr,h16,h17,h18⟩
  rw [hmul]
  omega

/-- The physical local replay is degree six in a common reserve when
the old workspace words satisfy the archive-size allowance. One extra
step covers the enclosing compiled lift. -/
theorem replay_allowance_polynomial (R A : Nat) (hR : 1 ≤ R)
    (hA : A ≤ 1000*(R+3)^5) :
    (80*R+247)*A+8*R*R+100*R+158 ≤ 400000*4^6*R^6 := by
  let X := R+3
  have hx : 0 < X := by dsimp [X]; omega
  have h1 : 1 ≤ X := by omega
  have hR' : R ≤ X := by dsimp [X]; omega
  have hcoef : 80*R+247 ≤ 327*X := by omega
  have hm := Nat.mul_le_mul hcoef hA
  have hm' : (80*R+247)*A ≤ 327000*X^6 := by
    calc
      _ ≤ (327*X)*(1000*X^5) := hm
      _ = _ := by rw [show X^6 = X^5*X by rfl]; ac_rfl
  have h2 : X^2 ≤ X^6 := Nat.pow_le_pow_right hx (by decide)
  have hR2 : R*R ≤ X^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul hR' hR'
  have hX6 : X ≤ X^6 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hx (show 1 ≤ 6 by decide)
  have hpos : 1 ≤ X^6 := Nat.one_le_pow _ _ hx
  have h8 : 8*R*R ≤ 8*X^6 := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 8 (hR2.trans h2)
  have h100 : 100*R ≤ 100*X^6 := Nat.mul_le_mul_left 100 (hR'.trans hX6)
  have ht : (80*R+247)*A+8*R*R+100*R+158 ≤ 400000*X^6 := by omega
  have hX : X ≤ 4*R := by dsimp [X]; omega
  calc
    _ ≤ 400000*X^6 := ht
    _ ≤ 400000*(4*R)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX 6)
    _ = _ := by rw [Nat.mul_pow,← Nat.mul_assoc]

#print axioms replayPreparation_le
#print axioms replay_bounded
#print axioms replay_allowance_polynomial

#print axioms coordinateVolume_le
#print axioms queryLength_le
#print axioms rowArchive_le
#print axioms admission_le
end GIR.Complexity.ProducerClusterResources
