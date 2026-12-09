import GIR.Complexity.Machine.LeafCopy
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCountProgram
import GIR.Complexity.Machine.OccurrenceReductionMachine
import GIR.SAT.Sparsification.Bridge
import OAI.Algorithms.SubexponentialSAT.RegisterResetProgram
import GIR.Complexity.Machine.RegisterDFSCore

/-! Native DFS leaf input routing. The ambient header and raw body are
copied by finite commands. The reducer is called in a disjoint low bank;
its output is not reconstructed or re-encoded by a semantic oracle.
All bounds are local to touched ports, not total DFS frontier storage. -/
namespace GIR.Complexity.LeafReduction
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open GIR.Complexity.RegisterDFS (BoundedEval bounded_call)

private abbrev Data := RegisterDFS.Data 80
private abbrev Code := RegisterDFS.Code 80
private def registers (r : Nat) (hr : r ≤ 80) : Fin r ↪ Fin 80 := Fin.castLEEmb hr

/-- Generic native leaf call with a proof of local prefix space and a
separate unchanged caller-frame bound. -/
theorem lifted_call {r s l t bound : Nat}
    (p : Program r s l) (reg : Fin r ↪ Fin 80) (ports : Fin s ↪ Fin 1220)
    (d : Data) (b : StructuredProgram.State r s)
    (ht : Trace p t ((projectState reg ports d).withPC (some p.entry)) (b.withPC none))
    (hlocal : ∀ j q, j ≤ t →
      Trace p j ((projectState reg ports d).withPC (some p.entry)) q →
      ∀ i, (q.stacks i).length ≤ bound)
    (hframe : ∀ i, (d.stacks i).length ≤ bound) :
    BoundedEval (.call (ProgramLinking.liftProgram p reg ports)) t d
      (embedState reg ports d b) bound := by
  have h := GIR.Complexity.RegisterDFS.bounded_call p reg ports d b ht hlocal hframe
  exact ⟨h.eval,h.space⟩


def reducerPorts : Fin 32 ↪ Fin 1220 where
  toFun i := ⟨i.val+64,by omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change i.val+64 = j.val+64 at hv
    omega

def bodyPorts : Fin 3 ↪ Fin 1220 where
  toFun := ![265,71,63]
  inj' := by decide

def headerPorts : Fin 3 ↪ Fin 1220 where
  toFun := ![258,75,63]
  inj' := by decide

def reducerLocal : Cmd 12 32 :=
  .seq RegisterResetProgram.all OccurrenceReductionMachine.command

def reducerProgram := compiled reducerLocal 7 31

def runReducer : Code :=
  .call (ProgramLinking.liftProgram reducerProgram (registers 12 (by decide)) reducerPorts)

def command : Code := .seq (copyAt bodyPorts) (.seq (copyAt headerPorts) runReducer)

def inputLength {n : Nat} (F : RawCNF n) : Nat :=
  (Encoding.encodeNat n).length + (SparseCountProgram.encodeBody F).length

def allowance {n : Nat} (F : RawCNF n) : Nat :=
  3000*(inputLength F+1)^4 + 7*inputLength F+23

/-- The native body is literally the reducer's input serialization,
including its empty rows and literal ordering. -/
theorem rawBody_eq {n : Nat} (F : RawCNF n) :
    SparseCountProgram.encodeBody F = Encoding.encodeList OccurrenceProducer.rawRow F := by
  have hrow (row : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) :
      Encoding.encodeList Encoding.encodeNat (row.map Encoding.literalCode) =
        OccurrenceProducer.rawRow row := by
    induction row with
    | nil => rfl
    | cons l row ih =>
      change true :: (Encoding.frame (Encoding.encodeNat (Encoding.literalCode l)) ++ _) = _
      rw [ih]
      rfl
  induction F with
  | nil => rfl
  | cons row F ih =>
    change true :: (Encoding.frame
      (Encoding.encodeList Encoding.encodeNat (row.map Encoding.literalCode)) ++
      SparseCountProgram.encodeBody F) = _
    rw [hrow,ih]
    rfl

/-- The actual native leaf input is reduced in a separate bank, with
all high ports preserved. The resulting three ports are the physical
formula, used-variable markers, and double-unary occurrence count. -/
theorem execution {n : Nat} (F : RawCNF n) (d : Data) (bound : Nat)
    (hbody : d.stacks 265 = SparseCountProgram.encodeBody F)
    (hheader : d.stacks 258 = Encoding.encodeNat n)
    (hlow : ∀ i, i.val < 256 → d.stacks i = [])
    (hbound : ∀ i, (d.stacks i).length ≤ bound)
    (hroom : inputLength F+allowance F ≤ bound) :
    ∃ t e, t ≤ allowance F ∧ BoundedEval command t d e bound ∧
      e.stacks 95 = OccurrenceReductionMachine.encodeFormula
        (GIR.SAT.Occurrence.reduce n (GIR.SAT.Sparsification.toGIR F)).formula ∧
      e.stacks 86 = UnusedHeaderBoundary.markers n (GIR.SAT.Sparsification.toGIR F)++[false] ∧
      e.stacks 66 = List.replicate
        (2*(GIR.SAT.Occurrence.reduce n (GIR.SAT.Sparsification.toGIR F)).n) true ∧
      (∀ i, 256 ≤ i.val → e.stacks i = d.stacks i) := by
  have hroom1 : 8*(d.stacks 265).length+5 ≤ bound := by
    rw [hbody]
    unfold allowance inputLength at hroom
    omega
  obtain ⟨a,ha,ha71,haf⟩ := copyAt_execution bodyPorts d bound
    (hlow 71 (by decide)) (hlow 63 (by decide)) hbound hroom1
  have ha258 : a.stacks 258 = Encoding.encodeNat n :=
    (haf 258 (by decide)).trans hheader
  have hroom2 : 8*(a.stacks 258).length+5 ≤ bound := by
    rw [ha258]
    unfold allowance inputLength at hroom
    omega
  obtain ⟨b,hb,hb75,hbf⟩ := copyAt_execution headerPorts a bound
    ((haf 75 (by decide)).trans (hlow 75 (by decide)))
    ((haf 63 (by decide)).trans (hlow 63 (by decide))) ha.final_bound hroom2
  let reg := registers 12 (by decide)
  let p := projectState reg reducerPorts b
  let L := inputLength F
  let start := OccurrenceReductionMachine.inputState n (Encoding.encodeList OccurrenceProducer.rawRow F)
  have hstart : RegisterResetProgram.zeroed p = start := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      change b.stacks (reducerPorts i) = _
      by_cases h7 : i = 7
      · subst i
        exact (hbf 71 (by decide)).trans (ha71.trans (hbody.trans (rawBody_eq F)))
      by_cases h11 : i = 11
      · subst i
        exact hb75.trans ha258
      have hne71 : reducerPorts i ≠ 71 := by
        intro h; apply h7; apply Fin.ext
        have hv := congrArg Fin.val h
        change i.val+64 = 71 at hv
        omega
      have hne75 : reducerPorts i ≠ 75 := by
        intro h; apply h11; apply Fin.ext
        have hv := congrArg Fin.val h
        change i.val+64 = 75 at hv
        omega
      have hlow' : (reducerPorts i).val < 256 := by
        change i.val+64 < 256
        omega
      simpa [start,OccurrenceReductionMachine.inputState,h7,h11] using
        (hbf _ hne75).trans ((haf _ hne71).trans (hlow _ hlow'))
  obtain ⟨u,out,hu,he,hout,hmarkers,hdim,_⟩ :=
    OccurrenceReductionMachine.reduction_execution F
  have hreducer : Eval reducerLocal (12+u) p out := by
    have h := RegisterResetProgram.all_eval p
    rw [hstart] at h
    exact h.seq he
  have htrace := compiled_halt_trace hreducer 7 31
  have hbits : dataBits (p.withPC (some reducerProgram.entry)) = L := by
    change stackBits p.stacks = _
    have hh0 := congrArg (fun x : StructuredProgram.State 12 32 => x.stacks) hstart
    have hh : p.stacks = start.stacks := hh0
    rw [hh]
    unfold stackBits
    have hs (j : Fin 32) : (start.stacks j).length =
      (if j = 7 then (Encoding.encodeList OccurrenceProducer.rawRow F).length else 0)+
      (if j = 11 then (Encoding.encodeNat n).length else 0) := by
      by_cases h7 : j = 7
      · subst j; simp [start,OccurrenceReductionMachine.inputState]
      by_cases h11 : j = 11
      · subst j; simp [start,OccurrenceReductionMachine.inputState]
      simp [start,OccurrenceReductionMachine.inputState,h7,h11]
    simp only [hs,Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq',L,inputLength,rawBody_eq,Nat.add_comm]
  have hu' : u ≤ 3000*(L+1)^4 := by
    simpa [L,inputLength,rawBody_eq] using hu
  have hlocal : ∀ j q, j ≤ 12+u+1 →
      Trace reducerProgram j (p.withPC (some reducerProgram.entry)) q →
      ∀ i, (q.stacks i).length ≤ bound := by
    intro j q hj hq i
    have h := StructuredSpace.local_stack_bound reducerProgram hbits.le j q hj hq i
    have hr : L+(12+u+1) ≤ bound := by
      unfold allowance at hroom
      change L+(3000*(L+1)^4+7*L+23) ≤ bound at hroom
      omega
    exact h.trans hr
  let e := embedState reg reducerPorts b out
  have hrun : GIR.Complexity.RegisterDFS.BoundedEval runReducer (12+u+1) b e bound :=
    GIR.Complexity.RegisterDFS.bounded_call reducerProgram reg reducerPorts b out htrace hlocal hb.final_bound
  have hwhole := ha.seq (hb.seq hrun)
  refine ⟨_,e,?_,⟨hwhole.eval,hwhole.space⟩,?_,?_,?_,?_⟩
  · change 7*(d.stacks 265).length+5+(7*(a.stacks 258).length+5+(12+u+1)) ≤ allowance F
    rw [hbody,ha258]
    unfold allowance
    change 7*(SparseCountProgram.encodeBody F).length+5+
      (7*(Encoding.encodeNat n).length+5+(12+u+1)) ≤
      3000*(L+1)^4+7*L+23
    unfold L inputLength at *
    omega
  · exact (embedState_stack reg reducerPorts b out reducerPorts.injective 31).trans hout
  · exact (embedState_stack reg reducerPorts b out reducerPorts.injective 22).trans hmarkers
  · exact (embedState_stack reg reducerPorts b out reducerPorts.injective 2).trans hdim
  · intro i hi
    have hn : ¬ ∃ j, reducerPorts j = i := by
      rintro ⟨j,rfl⟩
      change 256 ≤ j.val+64 at hi
      omega
    have h71 : i ≠ 71 := by intro h; subst i; omega
    have h75 : i ≠ 75 := by intro h; subst i; omega
    exact (embedState_stack_frame reg reducerPorts b out i hn).trans
      ((hbf i h75).trans (haf i h71))

#print axioms lifted_call
#print axioms copyAt_execution
#print axioms rawBody_eq
#print axioms execution
end GIR.Complexity.LeafReduction
