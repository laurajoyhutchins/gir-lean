import GIR.Complexity.Machine.PacketProducer
import GIR.Complexity.Machine.MachineComposition
import GIR.Complexity.Machine.PolynomialAssemblyAdmission
import GIR.Complexity.Machine.OrderedPolynomialFold

/-! A reusable measured polynomial producer/consumer. Local dimensions
and packet ports are independent of the arithmetic fold. Nesting a
literal, clause or cluster machine requires only its packet execution
contract, not another traversal or workspace cleanup proof. -/
namespace GIR.Complexity.FusedPolynomialProducer
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open PolynomialAssembly.Fold (word ready step admitted visitCost)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev Data (r s : Nat) := StructuredProgram.State ((r+6)+77) ((s+3)+58)
abbrev Code (r s : Nat) := Cmd ((r+6)+77) ((s+3)+58)
def streamRegs (r : Nat) : Fin (r+6) → Fin ((r+6)+77) := Fin.castAdd 77
def streamStacks (s : Nat) : Fin (s+3) → Fin ((s+3)+58) := Fin.castAdd 58
def assemblyAliases (s : Nat) (i : Fin 58) : Option (Fin (s+3)) :=
  if i = 56 then some (PacketProducer.payload s) else none
def assemblyRegs (r : Nat) : Fin 77 → Fin ((r+6)+77) := MachineComposition.registers
def assemblyStacks (s : Nat) : Fin 58 → Fin ((s+3)+58) := MachineComposition.stackMap (assemblyAliases s)
theorem streamRegs_inj (r : Nat) : Function.Injective (streamRegs r) :=
  Fin.castAdd_injective (r+6) 77
theorem streamStacks_inj (s : Nat) : Function.Injective (streamStacks s) :=
  Fin.castAdd_injective (s+3) 58
theorem assemblyRegs_inj (r : Nat) : Function.Injective (assemblyRegs r) :=
  MachineComposition.registers_inj
theorem assemblyStacks_inj (s : Nat) : Function.Injective (assemblyStacks s) := by
  apply MachineComposition.stackMap_inj
  intro i j k hi hj
  by_cases h : i = 56 <;> by_cases h' : j = 56 <;> simp_all [assemblyAliases]

theorem sharedPort (s : Nat) : assemblyStacks s 56 = streamStacks s (PacketProducer.payload s) :=
  MachineComposition.stackMap_shared (assemblyAliases s) 56 (PacketProducer.payload s) (by simp [assemblyAliases])

theorem disjointStack (s : Nat) (i : Fin 58) (hi : i ≠ 56) (j : Fin (s+3)) :
    assemblyStacks s i ≠ streamStacks s j :=
  MachineComposition.stackMap_frame (assemblyAliases s) i (by simp [assemblyAliases,hi]) j

theorem producerPrivate (s : Nat) (j : Fin (s+3)) (hj : j ≠ PacketProducer.payload s) (i : Fin 58) :
    streamStacks s j ≠ assemblyStacks s i := by
  by_cases hi : i = 56
  · subst i
    rw [sharedPort]
    exact fun h => hj (streamStacks_inj s h)
  · exact (disjointStack s i hi j).symm

def streamView {r s : Nat} (a : Data r s) := projectState (streamRegs r) (streamStacks s) a
def assemblyView {r s : Nat} (a : Data r s) := projectState (assemblyRegs r) (assemblyStacks s) a

def source (s : Nat) := streamStacks s (PacketProducer.source s)
def payload (s : Nat) := streamStacks s (PacketProducer.payload s)
def tag (r : Nat) := streamRegs r (PacketProducer.tag r)
def present (r : Nat) := streamRegs r (PacketProducer.recordPresent r)
def found (r : Nat) := streamRegs r (PacketProducer.found r)

def outer (r s : Nat) : RecordPrograms.Ports ((r+6)+77) ((s+3)+58) where
  source := source s
  payload := payload s
  tag := tag r
  present := present r
  found := found r
  tag_ne_present := fun h => (PacketProducer.outer r s).tag_ne_present (streamRegs_inj r h)
  found_ne_tag := fun h => (PacketProducer.outer r s).found_ne_tag (streamRegs_inj r h)
  found_ne_present := fun h => (PacketProducer.outer r s).found_ne_present (streamRegs_inj r h)
  source_ne_payload := fun h => (PacketProducer.outer r s).source_ne_payload (streamStacks_inj s h)

def produceWith {r s : Nat} (kernel : Cmd r s) (inputPort outputPort : Fin s) : Code r s :=
  liftCommand (PacketProducer.command kernel inputPort outputPort) (PacketProducer.payload s)
    (PacketProducer.payload s) (streamRegs r) (streamStacks s)
def consume (r s : Nat) (mode : Bool) : Code r s :=
  liftCommand (PolynomialAssembly.Fold.callback mode) 56 0 (assemblyRegs r) (assemblyStacks s)
def callbackWith {r s : Nat} (kernel : Cmd r s) (inputPort outputPort : Fin s) (mode : Bool) : Code r s :=
  .seq (produceWith kernel inputPort outputPort) (consume r s mode)
def commandWith {r s : Nat} (kernel : Cmd r s) (inputPort outputPort : Fin s) (mode : Bool) : Code r s :=
  RecordPrograms.iterate (outer r s) (callbackWith kernel inputPort outputPort mode)

def invariant {r s : Nat} (W : Nat) (a : Data r s) (p : Poly) : Prop :=
  PacketProducer.clean (streamView a) ∧ ready W (assemblyView a) p

def visitAllowance (s : Nat) (input : List Bool) (q : Poly) (T U : Nat) : Nat :=
  PacketProducer.allowance s input (word q) T + U + 2

/-- One physical packet-to-accumulator update. The input parser controls
and unread packet source survive both calls. The producer and arithmetic
workspaces are restored without ever serializing a collection. -/
theorem callbackWith_eval {r s : Nat} (kernel : Cmd r s) (inputPort outputPort : Fin s) (mode : Bool) (H W C D E B : Nat)
    (input : List Bool) (p q : Poly) (T U : Nat) (a : Data r s)
    (hr : invariant W a p) (hp : a.stacks (payload s) = input.reverse)
    (ha : admitted mode H W C D E B p q)
    (hu : visitCost mode H W C D E B p q ≤ U)
    (hfactor : ∀ b : State r s, b.stacks inputPort = input →
      (∀ i : Fin s, i ≠ inputPort → b.stacks i = []) →
      ∃ n z, Eval kernel n b z ∧
        n ≤ T ∧ z.stacks outputPort = word q) :
    ∃ n b, Eval (callbackWith kernel inputPort outputPort mode) n a b ∧ n ≤ visitAllowance s input q T U ∧
      invariant W b (step mode p q) ∧ b.stacks (source s) = a.stacks (source s) ∧
      b.stacks (payload s) = [] ∧ (∀ j : Fin (r+6), r+3 ≤ j.val →
        b.regs (streamRegs r j) = a.regs (streamRegs r j)) := by
  obtain ⟨t,z,he,ht,hclean,hpayload,hframe,hctrl⟩ :=
    PacketProducer.command_eval kernel inputPort outputPort input (word q) T (streamView a)
      hr.1 hp hfactor
  let c := embedState (streamRegs r) (streamStacks s) a z
  have hf (i : Fin 58) (hi : i ≠ 56) :
      (assemblyView c).stacks i = (assemblyView a).stacks i :=
    MachineComposition.stack_frame (streamRegs r) (streamStacks s) (assemblyRegs r) (assemblyStacks s)
      a z i (disjointStack s i hi)
  have hready : ready W (assemblyView c) p := by
    refine ⟨(hf 0 (by decide)).trans hr.2.1,
      (hf 52 (by decide)).trans hr.2.2.1,(hf 57 (by decide)).trans hr.2.2.2.1,?_⟩
    intro i hi
    have hl := ((PolynomialAssembly.Fold.scratch_mem i).mp hi).1
    have hn : i ≠ 56 := by intro h; subst i; omega
    exact (hf i hn).trans (hr.2.2.2.2 i hi)
  have hq : (assemblyView c).stacks 56 = (word q).reverse :=
    (MachineComposition.stack_shared (streamRegs r) (streamStacks s) (assemblyRegs r) (assemblyStacks s)
      a z (streamStacks_inj s) 56 (PacketProducer.payload s) (sharedPort s)).trans hpayload
  obtain ⟨u,y,hy,hycost,hyready,_,hy56,_⟩ :=
    PolynomialAssembly.Fold.callback_eval mode H W C D E B p q
      (assemblyView c) hready hq ha
  let b := embedState (assemblyRegs r) (assemblyStacks s) c y
  obtain ⟨hb,hview⟩ := MachineComposition.seq_eval
    (PacketProducer.command kernel inputPort outputPort) (PolynomialAssembly.Fold.callback mode)
    (PacketProducer.payload s) (PacketProducer.payload s) 56 0 (streamRegs r) (streamStacks s) (assemblyRegs r) (assemblyStacks s)
    (streamRegs_inj r) (streamStacks_inj s) (assemblyRegs_inj r) (assemblyStacks_inj s)
    a z y t u he hy
  have hleft (i : Fin (s+3)) (hi : i ≠ PacketProducer.payload s) :
      (streamView b).stacks i = z.stacks i := by
    rw [MachineComposition.stack_frame (assemblyRegs r) (assemblyStacks s) (streamRegs r) (streamStacks s)
      c y i (producerPrivate s i hi)]
    exact embedState_stack (streamRegs r) (streamStacks s) a z (streamStacks_inj s) i
  have hright : assemblyView b = y := hview
  have hclean' : PacketProducer.clean (streamView b) := by
    intro i
    rw [hleft (PacketProducer.localStacks s i) (PacketProducer.local_ne_external i _ (by change s ≤ s+1; omega))]
    exact hclean i
  have hsrc : b.stacks (source s) = a.stacks (source s) :=
    (hleft (PacketProducer.source s) ((PacketProducer.outer r s).source_ne_payload)).trans
      (hframe (PacketProducer.source s) (by change s ≤ s; omega) (PacketProducer.outer r s).source_ne_payload)
  have hpay : b.stacks (payload s) = [] := by
    change b.stacks (streamStacks s (PacketProducer.payload s)) = []
    rw [← sharedPort s]
    exact (embedState_stack (assemblyRegs r) (assemblyStacks s) c y (assemblyStacks_inj s) 56).trans hy56
  have hregs (j : Fin (r+6)) (hj : r+3 ≤ j.val) :
      b.regs (streamRegs r j) = a.regs (streamRegs r j) := by
    have h := MachineComposition.register_frame (assemblyRegs r) (assemblyStacks s)
      (streamRegs r) (streamStacks s) c y j
      (fun i => (MachineComposition.registers_frame i j).symm)
    exact h.trans ((embedState_register (streamRegs r) (streamStacks s) a z (streamRegs_inj r) j).trans
      (hctrl j hj))
  refine ⟨_,b,hb,?_,⟨hclean',by rw [hright]; exact hyready⟩,hsrc,hpay,hregs⟩
  unfold visitAllowance
  omega

/-- Framing the parser changes neither the producer's scratch nor the
arithmetic accumulator/width. The only shared port is the payload. -/
theorem invariant_state {r s : Nat} (W : Nat) (a : Data r s) (p : Poly) (v pr f : Bool)
    (src payload : List Bool) (h : invariant W a p) :
    invariant W (RecordPrograms.state (outer r s) a v pr f src payload) p := by
  have hf (i : Fin ((s+3)+58)) (hsrc : i ≠ source s) (hpay : i ≠ FusedPolynomialProducer.payload s) :=
    RecordPrograms.state_stack_frame (outer r s) a v pr f src payload i hsrc hpay
  have hfirst (i : Fin s) :
      (RecordPrograms.state (outer r s) a v pr f src payload).stacks
        (streamStacks s (PacketProducer.localStacks s i)) =
      a.stacks (streamStacks s (PacketProducer.localStacks s i)) := by
    apply hf
    · intro he
      exact PacketProducer.local_ne_external i (PacketProducer.source s) (by change s ≤ s; omega)
        (streamStacks_inj s he)
    · intro he
      exact PacketProducer.local_ne_external i (PacketProducer.payload s) (by change s ≤ s+1; omega)
        (streamStacks_inj s he)
  have hsecond (i : Fin 58) (hi : i ≠ 56) :
      (assemblyView (RecordPrograms.state (outer r s) a v pr f src payload)).stacks i =
        (assemblyView a).stacks i := by
    apply hf
    · exact disjointStack s i hi (PacketProducer.source s)
    · exact disjointStack s i hi (PacketProducer.payload s)
  refine ⟨fun i => (hfirst i).trans (h.1 i),
    (hsecond 0 (by decide)).trans h.2.1,
    (hsecond 52 (by decide)).trans h.2.2.1,
    (hsecond 57 (by decide)).trans h.2.2.2.1,?_⟩
  intro i hi
  have hl := ((PolynomialAssembly.Fold.scratch_mem i).mp hi).1
  have hn : i ≠ 56 := by intro he; subst i; omega
  exact (hsecond i hn).trans (h.2.2.2.2 i hi)

/-- The existing ordered-prefix iterator directly folds geographic jobs,
rather than first constructing the list of their polynomial outputs. -/
theorem fold_eval {r s : Nat} {Job : Type} (kernel : Cmd r s) (inputPort outputPort : Fin s) (mode : Bool) (H W C D E B U : Nat)
    (jobs : List Job) (payload : Job → List Bool) (factor : Job → Poly)
    (cost : Job → Nat) (initial : Poly)
    (hfactor : ∀ j ∈ jobs, ∀ a : State r s,
      a.stacks inputPort = payload j → (∀ i : Fin s, i ≠ inputPort → a.stacks i = []) →
      ∃ t z, Eval kernel t a z ∧
        t ≤ cost j ∧ z.stacks outputPort = word (factor j))
    (hadm : ∀ pre j rest, jobs = pre++j::rest →
      admitted mode H W C D E B
        (pre.foldl (fun p x => step mode p (factor x)) initial) (factor j) ∧
      visitCost mode H W C D E B
        (pre.foldl (fun p x => step mode p (factor x)) initial) (factor j) ≤ U)
    (a : Data r s) (hr : invariant W a initial) (suffix : List Bool) (v pr f : Bool) :
    ∃ n b, Eval (commandWith kernel inputPort outputPort mode) n
        (RecordPrograms.state (outer r s) a v pr f (encodeRecords (jobs.map payload)++suffix) []) b ∧
      n ≤ 3+MeasuredPolynomialFold.budget payload
        (fun j => visitAllowance s (payload j) (factor j) (cost j) U) jobs ∧
      invariant W b (jobs.foldl (fun p x => step mode p (factor x)) initial) ∧
      b.stacks (source s) = suffix ∧ b.stacks (FusedPolynomialProducer.payload s) = [] := by
  let advance := fun p j => step mode p (factor j)
  let allowance := fun j => visitAllowance s (payload j) (factor j) (cost j) U
  have hc : OrderedPolynomialFold.PrefixContract (outer r s) (callbackWith kernel inputPort outputPort mode)
      payload advance (invariant W) allowance jobs initial := by
    intro pre j rest hsplit base tail hb
    let d := RecordPrograms.state (outer r s) base false true false tail (payload j).reverse
    have hmem : j ∈ jobs := by rw [hsplit]; simp
    obtain ⟨ha,hu⟩ := hadm pre j rest hsplit
    obtain ⟨t,z,he,ht,hz,hsrc,hpay,hregs⟩ :=
      callbackWith_eval kernel inputPort outputPort mode H W C D E B (payload j) _ (factor j) (cost j) U d
        (invariant_state W base _ false true false tail (payload j).reverse hb)
        (RecordPrograms.state_payload _ _ _ _ _ _ _) ha hu (hfactor j hmem)
    refine ⟨t,z,ht,hz,?_⟩
    rw [RecordPrograms.state_eq_self (outer r s) z false true false tail []
      ((hregs (PacketProducer.tag r) (by change r+3 ≤ r+3; omega)).trans (RecordPrograms.state_tag _ _ _ _ _ _ _))
      ((hregs (PacketProducer.recordPresent r) (by change r+3 ≤ r+4; omega)).trans (RecordPrograms.state_present _ _ _ _ _ _ _))
      ((hregs (PacketProducer.found r) (by change r+3 ≤ r+5; omega)).trans (RecordPrograms.state_found _ _ _ _ _ _ _))
      (hsrc.trans (RecordPrograms.state_source _ _ _ _ _ _ _)) hpay]
    exact he
  obtain ⟨n,next,hn,hnext,he⟩ := OrderedPolynomialFold.iterate_eval (outer r s) (callbackWith kernel inputPort outputPort mode)
    payload advance (invariant W) allowance jobs initial hc suffix a hr v pr f
  let b := RecordPrograms.state (outer r s) next false true false suffix []
  exact ⟨n,b,he,hn,invariant_state W next _ false true false suffix [] hnext,
    RecordPrograms.state_source _ _ _ _ _ _ _,RecordPrograms.state_payload _ _ _ _ _ _ _⟩

/-- Uniform product specialization of the fused loop. This is shared
by literal products and cluster clause products. The only producer
assumption is an actual execution of the fixed packet kernel, with its
measured cost and exact output. -/
theorem product_eval {r s : Nat} {Job : Type} (kernel : Cmd r s) (inputPort outputPort : Fin s)
    (W D A : Nat) (jobs : List Job) (payload : Job → List Bool)
    (factor : Job → Poly) (cost : Job → Nat)
    (hfactor : ∀ j ∈ jobs, ∀ a : State r s,
      a.stacks inputPort = payload j → (∀ i : Fin s, i ≠ inputPort → a.stacks i = []) →
      ∃ t z, Eval kernel t a z ∧ t ≤ cost j ∧ z.stacks outputPort = word (factor j))
    (hf : ∀ j ∈ jobs, KeysWithin (BoundedKey W D) (factor j) ∧
      (keys (factor j)).Nodup ∧ coefficientMass (factor j) ≤ 2^A)
    (a : Data r s) (hr : invariant W a (scalar W 1))
    (suffix : List Bool) (v pr found : Bool) :
    let G := jobs.length*D
    let B := A*jobs.length
    let H := BatchVolumeArithmetic.upperExponent G
    let U := PolynomialAssembly.Fold.uniformVisit true H W B G D B
      ((G+1)^W) ((D+1)^W) (PolynomialAssembly.Fold.archiveBound W G B)
      (PolynomialAssembly.Fold.archiveBound W D A)
    ∃ n b, Eval (commandWith kernel inputPort outputPort true) n
        (RecordPrograms.state (outer r s) a v pr found (encodeRecords (jobs.map payload)++suffix) []) b ∧
      n ≤ 3+MeasuredPolynomialFold.budget payload
        (fun j => visitAllowance s (payload j) (factor j) (cost j) U) jobs ∧
      invariant W b (product W (jobs.map factor)) ∧
      b.stacks (source s) = suffix ∧ b.stacks (FusedPolynomialProducer.payload s) = [] := by
  let G := jobs.length*D
  let B := A*jobs.length
  let H := BatchVolumeArithmetic.upperExponent G
  let U := PolynomialAssembly.Fold.uniformVisit true H W B G D B
    ((G+1)^W) ((D+1)^W) (PolynomialAssembly.Fold.archiveBound W G B)
    (PolynomialAssembly.Fold.archiveBound W D A)
  have hitems : ∀ p ∈ jobs.map factor, KeysWithin (BoundedKey W D) p ∧
      (keys p).Nodup ∧ coefficientMass p ≤ 2^A := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact hf j hj
  have hadm : ∀ pre j rest, jobs = pre++j::rest →
      admitted true H W B G D B
        (pre.foldl (fun p x => step true p (factor x)) (scalar W 1)) (factor j) ∧
      visitCost true H W B G D B
        (pre.foldl (fun p x => step true p (factor x)) (scalar W 1)) (factor j) ≤ U := by
    intro pre j rest h
    have hm : jobs.map factor = pre.map factor ++ factor j :: rest.map factor := by
      rw [h,List.map_append,List.map_cons]
    have hp := PolynomialAssembly.Fold.product_prefix_uniform W D A (jobs.map factor)
      hitems (pre.map factor) (factor j) (rest.map factor) hm
    simpa only [List.length_map,List.foldl_map,G,B,H,U] using hp
  obtain ⟨n,b,he,hn,hb,hs,hp⟩ := fold_eval kernel inputPort outputPort true H W B G D B U jobs payload
    factor cost (scalar W 1) hfactor hadm a hr suffix v pr found
  exact ⟨n,b,he,hn,by simpa only [product,List.foldl_map,step,if_true] using hb,hs,hp⟩


/-- Uniform summation uses exactly the same physical producer loop as
multiplication. Each visit consumes one admitted assignment contribution.
The sum may cancel, but its prefix cost is bounded using absolute mass. -/
theorem sum_eval {r s : Nat} {Job : Type} (kernel : Cmd r s) (inputPort outputPort : Fin s)
    (W D A B : Nat) (jobs : List Job) (payload : Job → List Bool)
    (factor : Job → Poly) (cost : Job → Nat)
    (hfactor : ∀ j ∈ jobs, ∀ a : State r s,
      a.stacks inputPort = payload j → (∀ i : Fin s, i ≠ inputPort → a.stacks i = []) →
      ∃ t z, Eval kernel t a z ∧ t ≤ cost j ∧ z.stacks outputPort = word (factor j))
    (hf : ∀ j ∈ jobs, KeysWithin (BoundedKey W D) (factor j) ∧
      (keys (factor j)).Nodup ∧ coefficientMass (factor j) ≤ 2^A)
    (hm : jobs.length*2^A ≤ 2^B)
    (a : Data r s) (hr : invariant W a [])
    (suffix : List Bool) (v pr found : Bool) :
    let H := BatchVolumeArithmetic.upperExponent D
    let U := PolynomialAssembly.Fold.uniformVisit false H W B D D B
      ((D+1)^W) ((D+1)^W) (PolynomialAssembly.Fold.archiveBound W D B)
      (PolynomialAssembly.Fold.archiveBound W D A)
    ∃ n b, Eval (commandWith kernel inputPort outputPort false) n
        (RecordPrograms.state (outer r s) a v pr found (encodeRecords (jobs.map payload)++suffix) []) b ∧
      n ≤ 3+MeasuredPolynomialFold.budget payload
        (fun j => visitAllowance s (payload j) (factor j) (cost j) U) jobs ∧
      invariant W b ((jobs.map factor).foldl add []) ∧
      b.stacks (source s) = suffix ∧ b.stacks (FusedPolynomialProducer.payload s) = [] := by
  let H := BatchVolumeArithmetic.upperExponent D
  let U := PolynomialAssembly.Fold.uniformVisit false H W B D D B
    ((D+1)^W) ((D+1)^W) (PolynomialAssembly.Fold.archiveBound W D B)
    (PolynomialAssembly.Fold.archiveBound W D A)
  have hitems : ∀ p ∈ jobs.map factor, KeysWithin (BoundedKey W D) p ∧
      (keys p).Nodup ∧ coefficientMass p ≤ 2^A := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact hf j hj
  have hadm : ∀ pre j rest, jobs = pre++j::rest →
      admitted false H W B D D B
        (pre.foldl (fun p x => step false p (factor x)) []) (factor j) ∧
      visitCost false H W B D D B
        (pre.foldl (fun p x => step false p (factor x)) []) (factor j) ≤ U := by
    intro pre j rest h
    have he : jobs.map factor = pre.map factor ++ factor j :: rest.map factor := by
      rw [h,List.map_append,List.map_cons]
    have hp := PolynomialAssembly.Fold.sum_prefix_uniform W D A B (jobs.map factor)
      hitems (by simpa only [List.length_map] using hm) (pre.map factor) (factor j)
      (rest.map factor) he
    simpa only [List.foldl_map,H,U] using hp
  obtain ⟨n,b,he,hn,hb,hs,hp⟩ := fold_eval kernel inputPort outputPort false H W B D D B U jobs payload
    factor cost [] hfactor hadm a hr suffix v pr found
  exact ⟨n,b,he,hn,by simpa only [List.foldl_map,step,Bool.false_eq_true,if_false] using hb,hs,hp⟩


#print axioms callbackWith_eval
#print axioms fold_eval
#print axioms product_eval
#print axioms sum_eval
end GIR.Complexity.FusedPolynomialProducer
