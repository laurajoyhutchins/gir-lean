import GIR.Complexity.Machine.RawInputLoader
import GIR.Complexity.Machine.AmbientHeader

/-! The external raw CNF word physically supplies its body and both ambient
headers. The command and exact frame contract do not depend on DFS. -/
namespace GIR.Complexity.RawInputDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open ScheduledDFS

private abbrev Data := RegisterDFS.Data 80
private abbrev Code := RegisterDFS.Code 80

def preparation : Code := .seq loadInput AmbientHeader.command

def preparationTime {n : Nat} (F : RawCNF n) : Nat :=
  7 * (rawInputWord F).length + 4*n + 11 + AmbientHeader.timeBound n

/-- The external input, not a preconstructed raw-body frame, supplies both
ambient ports. Preserve all unrelated ports, including the parameter bank. -/
theorem preparation_execution {n : Nat} (F : RawCNF n) (d : Data)
    (hsource : d.stacks 256 = rawInputWord F)
    (hbody : d.stacks 265 = []) (hheader : d.stacks 258 = [])
    (hambient : d.stacks 267 = [])
    (hlow : ∀ i, i.val < 256 → d.stacks i = []) :
    ∃ t e, t ≤ preparationTime F ∧ Eval preparation t d e ∧
      e.stacks 265 = SparseCountProgram.encodeBody F ∧
      e.stacks 258 = Encoding.encodeNat n ∧
      BinaryArithmetic.toNat (e.stacks 267) = n ∧
      (e.stacks 267).length ≤ n ∧
      (∀ i, i.val < 256 → e.stacks i = []) ∧
      (∀ i, 256 ≤ i.val → i ≠ 265 → i ≠ 258 → i ≠ 267 →
        e.stacks i = d.stacks i) := by
  obtain ⟨a, ha, habody, haheader, haframe⟩ :=
    loadInput_execution F d hsource (hlow 0 (by decide)) hbody hheader
  obtain ⟨t,e,w,ht,he,hew,hw,hlen,he0,he1,heframe⟩ :=
    AmbientHeader.execution n a haheader
      ((haframe 0 (by decide) (by decide)).trans (hlow 0 (by decide)))
      ((haframe 1 (by decide) (by decide)).trans (hlow 1 (by decide)))
      ((haframe 267 (by decide) (by decide)).trans hambient)
  refine ⟨_,e,?_,ha.eval.seq he.eval,?_,?_,?_,?_,?_,?_⟩
  · unfold preparationTime
    omega
  · exact (heframe 265 (by decide) (by decide) (by decide)).trans habody
  · exact (heframe 258 (by decide) (by decide) (by decide)).trans haheader
  · rw [hew]; exact hw
  · rw [hew]; exact hlen
  · intro i hi
    by_cases h0 : i = 0
    · subst i; exact he0
    by_cases h1 : i = 1
    · subst i; exact he1
    have h265 : i ≠ 265 := by intro h; subst i; omega
    have h258 : i ≠ 258 := by intro h; subst i; omega
    have h267 : i ≠ 267 := by intro h; subst i; omega
    exact (heframe i h0 h1 h267).trans ((haframe i h265 h258).trans (hlow i hi))
  · intro i hi h265 h258 h267
    have h0 : i ≠ 0 := by intro h; subst i; omega
    have h1 : i ≠ 1 := by intro h; subst i; omega
    exact (heframe i h0 h1 h267).trans (haframe i h265 h258)

#print axioms preparation_execution
end GIR.Complexity.RawInputDFS
