import GIR.Complexity.Machine.RawInputPreparation
import GIR.Complexity.Machine.RegisterDFSProjection

/-! Compose physical raw input preparation with a measured parameter bank.
The bank receipt refers to fixed code; no semantic parameter is preloaded. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open ScheduledDFS (rawInputWord)

/-- Raw input, the computed schedule words, and the persistent frame are
carried by a single physical evaluation. The bank's measured receipt
is instantiated by the concrete schedule bank in the DFS composition. -/
theorem raw_preparation_execution {R n : Nat} (hR : 80 ≤ R)
    (F : RawCNF n) (d : Data R) (bank : Code 80) (K threshold bound : Nat)
    (hbank : ∀ a : Data 80,
      BinaryArithmetic.toNat (a.stacks 267) = n →
      (a.stacks 267).length ≤ n → a.stacks 259 = [] → a.stacks 264 = [] →
      (∀ i, i.val < 256 → a.stacks i = []) →
      ∃ t e M B, Eval bank t a e ∧ t ≤ K*(n+5)^3 ∧
        e.stacks 259 = M ∧ e.stacks 264 = B ∧
        BinaryArithmetic.toNat M = threshold ∧
        BinaryArithmetic.toNat B = 4*BinaryArithmetic.toNat M^2 ∧
        M.length ≤ K*(n+5)^3 ∧ B.length ≤ K*(n+5)^3 ∧
        (∀ i, i.val < 256 → e.stacks i = []) ∧
        (∀ i, 256 ≤ i.val → i ≠ 259 → i ≠ 264 → e.stacks i = a.stacks i))
    (hsource : d.stacks 256 = rawInputWord F)
    (hbody : d.stacks 265 = []) (hheader : d.stacks 258 = [])
    (hambient : d.stacks 267 = []) (h259 : d.stacks 259 = [])
    (h264 : d.stacks 264 = []) (hlow : ∀ i, i.val < 256 → d.stacks i = [])
    (hroom : stackBits d.stacks + RawInputDFS.preparationTime F + K*(n+5)^3 ≤ bound) :
    ∃ t e M B, t ≤ RawInputDFS.preparationTime F + K*(n+5)^3+1 ∧
      BoundedEval (lift hR (.seq RawInputDFS.preparation bank)) t d e bound ∧
      stackBits e.stacks ≤ stackBits d.stacks + RawInputDFS.preparationTime F + K*(n+5)^3 ∧
      e.stacks 265 = SparseCountProgram.encodeBody F ∧ e.stacks 258 = Encoding.encodeNat n ∧
      BinaryArithmetic.toNat (e.stacks 267) = n ∧ (e.stacks 267).length ≤ n ∧
      e.stacks 259 = M ∧ e.stacks 264 = B ∧ BinaryArithmetic.toNat M = threshold ∧
      BinaryArithmetic.toNat B = 4*BinaryArithmetic.toNat M^2 ∧
      M.length ≤ K*(n+5)^3 ∧ B.length ≤ K*(n+5)^3 ∧
      (∀ i, i.val < 256 → e.stacks i = []) ∧
      (∀ i, 256 ≤ i.val → i ≠ 259 → i ≠ 264 → i ≠ 265 → i ≠ 258 → i ≠ 267 →
        e.stacks i = d.stacks i) := by
  obtain ⟨tp,a,htp,hp,habody,haheader,haambient,halen,halow,haframe⟩ :=
    RawInputDFS.preparation_execution F (project hR d) hsource hbody hheader hambient hlow
  obtain ⟨tb,b,M,B,hb,htb,hbM,hbB,hm,hB,hml,hbl,hblow,hbframe⟩ :=
    hbank a haambient halen
      ((haframe 259 (by decide) (by decide) (by decide) (by decide)).trans h259)
      ((haframe 264 (by decide) (by decide) (by decide) (by decide)).trans h264) halow
  let c : Code 80 := .seq RawInputDFS.preparation bank
  have he : Eval c (tp+tb) (project hR d) b := hp.seq hb
  have hbits := trace_dataBits (compiled c 256 256) (compiled_trace he 256 256)
  change stackBits b.stacks ≤ stackBits d.stacks + (tp+tb) at hbits
  have hpre : BoundedEval c (tp+tb) (project hR d) b bound := by
    refine ⟨he,?_⟩
    intro j q hj hq i
    have hg := trace_dataBits (compiled c 256 256) hq
    change stackBits q.stacks ≤ stackBits d.stacks + j at hg
    have hi : (q.stacks i).length ≤ stackBits q.stacks :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((q.stacks j).length)) (Finset.mem_univ i)
    omega
  let e := install hR d b
  have hwide : BoundedEval (lift hR c) (tp+tb+1) d e bound :=
    lift_bounded_registers (regs hR) d b hpre
  have hs : e.stacks = b.stacks := funext (install_stack hR d b)
  have h267 := hbframe 267 (by decide) (by decide) (by decide)
  refine ⟨tp+tb+1,e,M,B,by omega,hwide,?_,?_,?_,?_,?_,?_,?_,hm,hB,hml,hbl,?_,?_⟩
  · rw [hs]; omega
  · rw [hs]; exact (hbframe 265 (by decide) (by decide) (by decide)).trans habody
  · rw [hs]; exact (hbframe 258 (by decide) (by decide) (by decide)).trans haheader
  · rw [hs,h267]; exact haambient
  · rw [hs,h267]; exact halen
  · rw [hs]; exact hbM
  · rw [hs]; exact hbB
  · rw [hs]; exact hblow
  · intro i hi h1 h2 h3 h4 h5
    rw [hs]
    exact (hbframe i hi h1 h2).trans (haframe i hi h3 h4 h5)

#print axioms raw_preparation_execution
end GIR.Complexity.RegisterDFS
