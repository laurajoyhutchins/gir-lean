import GIR.Complexity.Machine.OccurrenceReductionTraversal
import GIR.Complexity.Composition.UnusedHeaderBoundary

namespace GIR.Complexity.OccurrenceReductionMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls StackRoutines
open SubexpNormalizeProgram (filterState reverseRecords_eval reverseRecords_budget)
open OccurrenceGroupProducer (groupWords scanCost)
open OccurrenceProducer (state10 rawRow originalWord numberedRows)

/-! Semantic boundary: identify the physically emitted records with the
already established occurrence reduction, rather than prove a different
reducer correct. -/
open GIR.CNF

def sourceFormula {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) : Formula :=
  F.map (List.map fun l => (l.variable.val,l.positive))

def encodeLiteral (l : Literal) : List Bool :=
  Encoding.encodeNat (2*l.1+if l.2 then 1 else 0)

def encodeRow (row : List Literal) : List Bool :=
  Encoding.encodeList encodeLiteral row

def encodeFormula (f : Formula) : List Bool :=
  Encoding.encodeList encodeRow f

private theorem sourceFormula_originals {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) :
    (sourceFormula F).flatten.map Prod.fst = F.flatten.map (fun l => l.variable.val) := by
  induction F with
  | nil => rfl
  | cons row F ih =>
    change ((row.map (fun l => (l.variable.val,l.positive)))++
      (sourceFormula F).flatten).map Prod.fst =
      (row++F.flatten).map (fun l => l.variable.val)
    simp only [List.map_append,List.map_map,Function.comp_def,ih]

private theorem sourceFormula_originalRecords {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) :
    originalRecords F = ((sourceFormula F).flatten.map Prod.fst).map Encoding.encodeNat := by
  rw [sourceFormula_originals,List.map_map] <;> rfl

private theorem numberedWords_encode {n : Nat} (row : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat) :
    OccurrenceProducer.numberedWords row i =
      (row.zipIdx i).map (fun p => encodeLiteral (p.2,p.1.positive)) := by
  induction row generalizing i with
  | nil => rfl
  | cons l row ih =>
    simp only [OccurrenceProducer.numberedWords,List.zipIdx_cons,List.map_cons,
      OccurrenceProducer.numberedWord,encodeLiteral,ih]

private theorem zipIdx_lift {α : Type} (f : α → Literal) (row : List α) (i : Nat) :
    ((row.map f).zipIdx i) = (row.zipIdx i).map (fun p => (f p.1,p.2)) := by
  induction row generalizing i with
  | nil => rfl
  | cons l row ih => simp only [List.map_cons,List.zipIdx_cons,ih]

private theorem numberRow_shift (row : List Literal) (i : Nat) :
    (row.zipIdx.map fun p => (i+p.2,p.1.2)) =
      (row.zipIdx i).map (fun p => (p.2,p.1.2)) := by
  have h := List.map_snd_add_zipIdx_eq_zipIdx (l := row) (n := i) (k := 0)
  rw [Nat.add_zero] at h
  rw [← h]
  simp [List.map_map,Function.comp_def,Nat.add_comm]

private theorem encodeRow_map (row : List Literal) :
    encodeRow row = Encoding.encodeList id (row.map encodeLiteral) := by
  induction row with
  | nil => rfl
  | cons l row ih =>
    change true :: (Encoding.frame (encodeLiteral l) ++ encodeRow row) = _
    rw [ih]
    rfl

theorem numberedRows_reduce {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) (i : Nat) :
    numberedRows F i = (GIR.SAT.Occurrence.numberRows (sourceFormula F) i).map encodeRow := by
  induction F generalizing i with
  | nil => rfl
  | cons row F ih =>
    simp only [numberedRows,sourceFormula,List.map_cons,GIR.SAT.Occurrence.numberRows,
      List.length_map,numberRow_shift]
    rw [← sourceFormula,← ih]
    congr 1
    unfold OccurrenceProducer.numberedRow
    rw [numberedWords_encode,encodeRow_map,zipIdx_lift,List.map_map,List.map_map] <;> rfl

/-- Exact group record order, including repeated original identifiers.
A query comparison is precisely equality of the original variable,
by injectivity of the actual unary representation. -/
theorem groupWords_reduce (orig : List Nat) (v i : Nat) :
    groupWords (Encoding.encodeNat v) (orig.map Encoding.encodeNat) i =
      ((orig.zipIdx i).filter (fun p => p.1 == v)).map
        (fun p => Encoding.encodeNat (2*p.2)) := by
  induction orig generalizing i with
  | nil => rfl
  | cons a orig ih =>
    by_cases h : a = v
    · subst a
      simp [groupWords,List.zipIdx_cons,ih]
    · have he : Encoding.encodeNat a ≠ Encoding.encodeNat v :=
        fun e => h (Encoding.encodeNat_injective e)
      simp [groupWords,List.zipIdx_cons,h,he,ih]

private def evenWord (i : Nat) : List Bool := Encoding.encodeNat (2*i)

private theorem groupWords_copyGroup (orig : List Nat) (j : Nat) :
    groupWords (Encoding.encodeNat j) (orig.map Encoding.encodeNat) 0 =
      (GIR.SAT.Occurrence.copyGroup orig j).map evenWord := by
  rw [groupWords_reduce]
  unfold GIR.SAT.Occurrence.copyGroup
  rw [List.map_map] <;> rfl

private theorem edgeWord_encode (a b : Nat) :
    edgeWord (evenWord a) (evenWord b) = encodeRow [(a,false),(b,true)] := by
  have he : true::Encoding.encodeNat (2*b) = Encoding.encodeNat (2*b+1) := by
    simp [Encoding.encodeNat,List.replicate_succ]
  simp [edgeWord,evenWord,encodeRow,encodeLiteral,Encoding.encodeList,he]

private theorem path_zip (a z : Nat) (ids : List Nat) :
    pathEdges (evenWord a) (ids.map evenWord) ++
      [edgeWord (pathEnd (evenWord a) (ids.map evenWord)) (evenWord z)] =
      ((a::ids).zip (ids++[z])).map
        (fun p => encodeRow [(p.1,false),(p.2,true)]) := by
  induction ids generalizing a with
  | nil => simp [pathEdges,pathEnd,edgeWord_encode]
  | cons b ids ih =>
    simp only [List.map_cons,pathEdges,pathEnd,List.cons_append,List.zip_cons_cons,
      edgeWord_encode,ih]

theorem cycleWords_reduce (ids : List Nat) :
    cycleWords (ids.map evenWord) = (GIR.SAT.Occurrence.cycle ids).map encodeRow := by
  cases ids with
  | nil => rfl
  | cons a ids =>
    cases ids with
    | nil => rfl
    | cons b ids =>
      simp only [cycleWords,GIR.SAT.Occurrence.cycle,List.map_cons,List.map_map,Function.comp_def]
      exact path_zip a a (b::ids)

theorem variableCycles_reduce (orig : List Nat) (j k : Nat) :
    variableCycles (orig.map Encoding.encodeNat) j k =
      (((List.range' j k).map (GIR.SAT.Occurrence.copyGroup orig)).flatMap GIR.SAT.Occurrence.cycle).map encodeRow := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [variableCycles,List.range'_succ,List.map_cons,List.flatMap_cons,List.map_append]
    rw [groupWords_copyGroup,cycleWords_reduce,ih]

private theorem usedMarks_group (orig : List Nat) (j k : Nat) :
    usedMarks (orig.map Encoding.encodeNat) j k =
      (((List.range' j k).map (GIR.SAT.Occurrence.copyGroup orig)).filter
        (fun g => !g.isEmpty)).map (fun _ => true) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [usedMarks,List.range'_succ,List.map_cons]
    rw [groupWords_copyGroup,List.isEmpty_map,ih]
    cases h : GIR.SAT.Occurrence.copyGroup orig j <;> simp [h]

private theorem usedMarks_reverse (words : List (List Bool)) (j k : Nat) :
    (usedMarks words j k).reverse = usedMarks words j k := by
  have h : ∃ m : Nat, usedMarks words j k = List.replicate m true := by
    induction k generalizing j with
    | zero => exact ⟨0,rfl⟩
    | succ k ih =>
      obtain ⟨m,hm⟩ := ih (j+1)
      by_cases he : (groupWords (Encoding.encodeNat j) words 0).isEmpty
      · exact ⟨m,by simp [usedMarks,he,hm]⟩
      · exact ⟨m+1,by simp [usedMarks,he,hm,List.replicate_succ]⟩
  obtain ⟨m,hm⟩ := h
  rw [hm,List.reverse_replicate]

private theorem encodeFormula_map (f : Formula) :
    encodeFormula f = Encoding.encodeList id (f.map encodeRow) := by
  induction f with
  | nil => rfl
  | cons row f ih =>
    change true :: (Encoding.frame (encodeRow row) ++ encodeFormula f) = _
    rw [ih]
    rfl

/-- The one execution now has the exact four outputs specified by the
existing reference reduction and marker boundary, with the same
physical input-length polynomial. -/
theorem reduction_execution {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) :
    let f := sourceFormula F
    let L := (Encoding.encodeNat n).length+(Encoding.encodeList rawRow F).length
    ∃ t e, t ≤ 3000*(L+1)^4 ∧
      Eval command t (inputState n (Encoding.encodeList rawRow F)) e ∧
      e.stacks 31 = encodeFormula (GIR.SAT.Occurrence.reduce n f).formula ∧
      e.stacks 22 = UnusedHeaderBoundary.markers n f++[false] ∧
      e.stacks 2 = List.replicate (2*(GIR.SAT.Occurrence.reduce n f).n) true ∧
      e.stacks 10 = Encoding.encodeList Encoding.encodeNat (GIR.SAT.Occurrence.reduce n f).originals := by
  let f := sourceFormula F
  let orig := f.flatten.map Prod.fst
  obtain ⟨t,e,ht,he,h31,h22,h2,h10⟩ := command_polynomial F
  have horig : originalRecords F = orig.map Encoding.encodeNat := sourceFormula_originalRecords F
  refine ⟨t,e,ht,he,?_,?_,?_,?_⟩
  · rw [h31,numberedRows_reduce,horig,variableCycles_reduce,← List.range_eq_range',
      ← List.map_append,← encodeFormula_map]
    exact congrArg encodeFormula (GIR.SAT.Occurrence.reduce_formula_copyGroups n f).symm
  · rw [h22,usedMarks_reverse,horig,usedMarks_group,← List.range_eq_range']
    rfl
  · rw [h2]
    have h := congrArg List.length (sourceFormula_originals F)
    simp only [List.length_map] at h
    change List.replicate (2*F.flatten.length) true = List.replicate (2*orig.length) true
    change f.flatten.length = F.flatten.length at h
    simp only [orig,List.length_map,h]
  · rw [h10,horig]
    change Encoding.encodeList id (orig.map Encoding.encodeNat) = Encoding.encodeList Encoding.encodeNat orig
    induction orig with
    | nil => rfl
    | cons a orig ih =>
      change true :: (Encoding.frame (Encoding.encodeNat a) ++
        Encoding.encodeList id (orig.map Encoding.encodeNat)) =
        true :: (Encoding.frame (Encoding.encodeNat a) ++ Encoding.encodeList Encoding.encodeNat orig)
      rw [ih]

/-- Only the two actual input ports are populated. -/
private theorem inputState_bits (n : Nat) (body : List Bool) :
    stackBits (inputState n body).stacks = (Encoding.encodeNat n).length+body.length := by
  classical
  unfold stackBits
  have h (j : Fin 32) : ((inputState n body).stacks j).length =
      (if j = 7 then body.length else 0)+(if j = 11 then (Encoding.encodeNat n).length else 0) := by
    by_cases h7 : j = 7
    · subst j; simp [inputState]
    by_cases h11 : j = 11
    · subst j; simp [inputState]
    simp [inputState,h7,h11]
  simp only [h,Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq',Nat.add_comm]

/-- The existing prefix growth lemma derives the space bound from the
same execution length. There is no separate space-optimized algorithm. -/
theorem reduction_trace_prefix {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) :
    let f := sourceFormula F
    let d := inputState n (Encoding.encodeList rawRow F)
    let L := (Encoding.encodeNat n).length+(Encoding.encodeList rawRow F).length
    ∃ (t : Nat) (e : Data), t ≤ 3000*(L+1)^4+1 ∧
      Trace program t (d.withPC (some program.entry)) (e.withPC none) ∧
      e.stacks 31 = encodeFormula (GIR.SAT.Occurrence.reduce n f).formula ∧
      e.stacks 22 = UnusedHeaderBoundary.markers n f++[false] ∧
      e.stacks 2 = List.replicate (2*(GIR.SAT.Occurrence.reduce n f).n) true ∧
      e.stacks 10 = Encoding.encodeList Encoding.encodeNat (GIR.SAT.Occurrence.reduce n f).originals ∧
      ∀ p c, p ≤ t → Trace program p (d.withPC (some program.entry)) c →
        dataBits c ≤ L + 3000*(L+1)^4+1 := by
  obtain ⟨t,e,ht,he,h31,h22,h2,h10⟩ := reduction_execution F
  refine ⟨t+1,e,by omega,compiled_halt_trace he 7 31,h31,h22,h2,h10,?_⟩
  intro p c hp hc
  have h := trace_dataBits program hc
  change dataBits c ≤ stackBits (inputState n (Encoding.encodeList rawRow F)).stacks + p at h
  rw [inputState_bits] at h
  omega

#print axioms groupWords_reduce
#print axioms cycleWords_reduce
#print axioms numberedRows_reduce
#print axioms reduction_execution
#print axioms reduction_trace_prefix

end GIR.Complexity.OccurrenceReductionMachine
