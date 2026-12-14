import GIR.Complexity.Composition.PolyTDFSResources
import GIR.Complexity.Composition.ContractGIRBridge

/-! One word-input counter. The unary header supplies the actual ambient list;
no uncharged expansion of a binary integer is used. -/
namespace GIR.Complexity.PolyTContractCounter
open Groundwork Stepped GIR.Contract.V1
open GIR.Complexity.ContractInput GIR.Complexity.RawCounter GIR.Complexity.ContractGIRBridge
open GIR.Complexity.PolyTDFS
open GIR.Complexity.PolyTUniformHost
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def ambient (w : Word) : List Unit := (w.takeWhile id).map fun _ => ()

theorem ambient_poly : PolyT ambient := by
  unfold ambient
  exact PolyT.map (PolyT.const ()) (PolyT.takeWhile (f := fun (_ : Word) (b : Bool) => b) PolyT.id'.snd PolyT.id')

private theorem header_take (n : Nat) (w : Word) :
    ((List.replicate n true ++ false :: w).takeWhile id).length = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ]

theorem ambient_length (F : CNF) : (ambient (encodeCNF F)).length = F.n := by
  unfold ambient encodeCNF unary
  simp only [List.length_map, List.append_assoc, List.cons_append, List.nil_append]
  exact header_take _ _

def entry (w : Word) : PolyTDFS.Input := (ambient w, (parse w).2)

theorem entry_poly : PolyT entry := PolyT.prodMk ambient_poly parse_poly.snd

def wordCounter : Stepped Word Nat := RawCounter.counter sparsifiedCounter entry

@[instance_reducible] noncomputable def wordCounterCompiler : IsPolyT wordCounter := by
  letI : IsPolyT sparsifiedCounter := sparsifiedCounterCompiler
  exact counterPoly sparsifiedCounter entry entry_poly

theorem wordCounter_exact_above_width3 (F : CNF) (hw : ¬ width3 F) :
    ∃ T S, wordCounter.Runs (encodeCNF F) T S (cnfCount F) := by
  obtain ⟨S,h⟩ := wide_runs F
  have hn : narrow (raw F) = false := by
    cases he : narrow (raw F)
    · rfl
    · exact False.elim (hw ((narrow_exact F).mp he))
  refine ⟨F.n,S+1,?_⟩
  change wordCounter.Reaches (S+1) (cnfCount F) (if narrow (parse (encodeCNF F)) then .inl (sparsifiedCounter.init (entry (encodeCNF F))) else .inr (wide.init (parse (encodeCNF F)))) F.n
  rw [parse_exact, hn]
  exact right_reaches sparsifiedCounter entry h

private theorem body_transport (K d : Nat) (H G : Nat → Nat)
    (hr : ∀ (a : List Unit) (F : OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.RawCNF a.length),
      (∀ C ∈ F, C.length ≤ 3) →
        sparsifiedCounter.Runs (a,GIR.SAT.Sparsification.toGIR F)
          (K*(a.length+2)^d*2^(H a.length)) (K*(a.length+2)^d*2^(G a.length))
          (OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.rawCount F))
    (a : List Unit) (F : CNF) (ha : a.length = F.n) (hw : width3 F) :
    sparsifiedCounter.Runs (a,(raw F).2)
      (K*(F.n+2)^d*2^(H F.n)) (K*(F.n+2)^d*2^(G F.n)) (cnfCount F) := by
  rcases F with ⟨n,cs⟩
  change a.length = n at ha
  subst n
  rw [← input_eq, ← count_eq]
  exact hr a (girInput ⟨a.length,cs⟩) (gir_width _ hw)

-- The typed input is transported only in the proof, not in the executable.
def wordCounterWitness
    (bound : UniformTimeSpaceWitness fun time space =>
      ∀ (a : List Unit) (F : OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.RawCNF a.length),
        (∀ C ∈ F, C.length ≤ 3) →
        sparsifiedCounter.Runs (a,GIR.SAT.Sparsification.toGIR F)
          (time a.length (a.length+2)) (space a.length (a.length+2))
          (OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.rawCount F)) :
    ExactTimeSpaceWitness wordCounter width3 encodeCNF cnfCount
      CNF.n (fun F => F.n + (encodeCNF F).length + 3) := by
  let K := bound.coefficient
  let d := bound.degree
  let H := bound.timeExponent
  let G := bound.spaceExponent
  have hH := bound.timeSublinear
  have hG := bound.spaceSublinear
  have hr := bound.sound
  refine ⟨K+1,d,H,G,hH,hG,?_⟩
  intro F hw
  have hbody := body_transport K d H G hr (ambient (encodeCNF F)) F (ambient_length F) hw
  have he : entry (encodeCNF F) = (ambient (encodeCNF F),(raw F).2) := by simp [entry,parse_exact]
  rw [← he] at hbody
  let B := K*(F.n+2)^d*2^(H F.n)
  let S := K*(F.n+2)^d*2^(G F.n)
  refine ⟨B,S+1,?_,?_,?_⟩
  · change wordCounter.Reaches _ _ (if narrow (parse (encodeCNF F)) then .inl (sparsifiedCounter.init (entry (encodeCNF F))) else .inr (wide.init (parse (encodeCNF F)))) _
    rw [parse_exact, (narrow_exact F).mpr hw]
    exact left_reaches sparsifiedCounter entry hbody
  · change B ≤ (K+1)*(F.n+(encodeCNF F).length+3)^d*2^(H F.n)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))
  · change S+1 ≤ (K+1)*(F.n+(encodeCNF F).length+3)^d*2^(G F.n)
    have hp : 1 ≤ (F.n+(encodeCNF F).length+3)^d*2^(G F.n) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
    have hb : S ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(G F.n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    omega

theorem wordCounter_exact_subexponential_on_width3_of_raw
    (bound : UniformSubexponentialTimeSpace fun time space =>
      ∀ (a : List Unit) (F : OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.RawCNF a.length),
        (∀ C ∈ F, C.length ≤ 3) →
        sparsifiedCounter.Runs (a,GIR.SAT.Sparsification.toGIR F)
          (time a.length (a.length+2)) (space a.length (a.length+2))
          (OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.rawCount F)) :
    ExactSubexponentialTimeSpaceOn wordCounter width3 encodeCNF cnfCount
      CNF.n (fun F => F.n + (encodeCNF F).length + 3) := by
  obtain ⟨K,d,H,G,hH,hG,hr⟩ := bound
  exact (wordCounterWitness ⟨K,d,H,G,hH,hG,hr⟩).toUniform

theorem wordCounter_exact_subexponential_on_width3 :
    ExactSubexponentialTimeSpaceOn wordCounter width3 encodeCNF cnfCount
      CNF.n (fun F => F.n + (encodeCNF F).length + 3) :=
  wordCounter_exact_subexponential_on_width3_of_raw
    sparsifiedCounter_exact_subexponential_on_rawCNF

#print axioms ambient_poly
#print axioms wordCounterCompiler
#print axioms wordCounter_exact_above_width3
#print axioms wordCounter_exact_subexponential_on_width3
end GIR.Complexity.PolyTContractCounter
