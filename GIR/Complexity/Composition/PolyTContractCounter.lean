import GIR.Complexity.Composition.PolyTDFSArtifact
import ContractGIRBridge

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

def wordCounter : Stepped Word Nat where
  σ := concreteCounter.σ ⊕ WideState
  init w := if narrow (parse w) then .inl (concreteCounter.init (entry w)) else .inr (wide.init (parse w))
  step s := s.elim (fun a => .inl (concreteCounter.step a)) (fun b => .inr (wide.step b))
  out s := s.elim concreteCounter.out wide.out

@[instance_reducible] noncomputable def wordCounterCompiler : IsPolyT wordCounter := by
  letI : IsPolyT concreteCounter := concreteCounterCompiler
  letI : IsPolyT wide := widePoly
  letI : Enc wordCounter.σ := inferInstanceAs (Enc (concreteCounter.σ ⊕ WideState))
  letI : Carried wordCounter.σ := inferInstanceAs (Carried (concreteCounter.σ ⊕ WideState))
  refine {
    enc := inferInstance
    carried := inferInstance
    init := ?_
    step := ?_
    out := ?_ }
  · have hi := PolyT.comp (IsPolyT.init (M := concreteCounter)) entry_poly
    have hw := PolyT.comp widePoly.init parse_poly
    have hn := PolyT.comp narrow_poly parse_poly
    change PolyT (fun w : Word => if narrow (parse w) then (Sum.inl (concreteCounter.init (entry w)) : concreteCounter.σ ⊕ WideState) else .inr (wide.init (parse w)))
    exact (PolyT.cond' hn (PolyT.inl' hi) (PolyT.inr' hw)).congr (fun w => by cases narrow (parse w) <;> rfl)
  · change PolyT (fun s : concreteCounter.σ ⊕ WideState => s.elim (fun a => (Sum.inl (concreteCounter.step a) : concreteCounter.σ ⊕ WideState)) (fun b => .inr (wide.step b)))
    exact PolyT.sumCore (PolyT.inl' (IsPolyT.step (M := concreteCounter))) (PolyT.inr' widePoly.step)
  · change PolyT (fun s : concreteCounter.σ ⊕ WideState => s.elim concreteCounter.out wide.out)
    exact PolyT.sumCore (IsPolyT.out (M := concreteCounter)) widePoly.out

private theorem left_run {z : concreteCounter.σ} {T S b : Nat}
    (h : concreteCounter.Reaches S b z T) : wordCounter.Reaches (S+1) b (.inl z) T := by
  induction h with
  | halt ho hs => exact .halt ho (Nat.succ_le_succ hs)
  | step ho hs _ ih => exact .step ho (Nat.succ_le_succ hs) ih

private theorem right_run {z : wide.σ} {T S b : Nat}
    (h : wide.Reaches S b z T) : wordCounter.Reaches (S+1) b (.inr z) T := by
  induction h with
  | halt ho hs => exact .halt ho (Nat.succ_le_succ hs)
  | step ho hs _ ih => exact .step ho (Nat.succ_le_succ hs) ih

/-- The same counter also returns the exact count for wider formulas.
No subexponential resource bound is asserted for this branch. -/
theorem wordCounter_exact_above_width3 (F : CNF) (hw : ¬ width3 F) :
    ∃ T S, wordCounter.Runs (encodeCNF F) T S (cnfCount F) := by
  obtain ⟨S,h⟩ := wide_runs F
  have hn : narrow (raw F) = false := by
    cases he : narrow (raw F)
    · rfl
    · exact False.elim (hw ((narrow_exact F).mp he))
  refine ⟨F.n,S+1,?_⟩
  change wordCounter.Reaches (S+1) (cnfCount F) (if narrow (parse (encodeCNF F)) then .inl (concreteCounter.init (entry (encodeCNF F))) else .inr (wide.init (parse (encodeCNF F)))) F.n
  rw [parse_exact, hn]
  exact right_run h

private theorem body_transport (K d : Nat) (H : Nat → Nat)
    (hr : ∀ (a : List Unit) (F : OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.RawCNF a.length),
      (∀ C ∈ F, C.length ≤ 3) →
        concreteCounter.Runs (a,GIR.SAT.Sparsification.toGIR F)
          (K*(a.length+2)^d*2^(H a.length)) (K*(a.length+2)^d*2^(H a.length))
          (OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.rawCount F))
    (a : List Unit) (F : CNF) (ha : a.length = F.n) (hw : width3 F) :
    concreteCounter.Runs (a,(raw F).2)
      (K*(F.n+2)^d*2^(H F.n)) (K*(F.n+2)^d*2^(H F.n)) (cnfCount F) := by
  rcases F with ⟨n,cs⟩
  change a.length = n at ha
  subst n
  rw [← input_eq, ← count_eq]
  exact hr a (girInput ⟨a.length,cs⟩) (gir_width _ hw)

/-- On every width-at-most-three CNF, the actual encoded counter returns
its exact model count. One sublinear exponent and fixed polynomial bound
both the stepped time and the sizes of all reachable states.
The typed input is transported only in the proof, not in the executable. -/
theorem wordCounter_exact_subexponential_on_width3 :
    ∃ K d : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
    ∀ F : CNF, width3 F → ∃ T S,
      wordCounter.Runs (encodeCNF F) T S (cnfCount F) ∧
      T ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n) ∧
      S ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n) := by
  obtain ⟨K,d,H,hH,hr⟩ := sparsifiedCounter_exact_subexponential_on_rawCNF
  refine ⟨K+1,d,H,hH,?_⟩
  intro F hw
  have hbody := body_transport K d H hr (ambient (encodeCNF F)) F (ambient_length F) hw
  have he : entry (encodeCNF F) = (ambient (encodeCNF F),(raw F).2) := by simp [entry,parse_exact]
  rw [← he] at hbody
  let B := K*(F.n+2)^d*2^(H F.n)
  refine ⟨B,B+1,?_,?_,?_⟩
  · change wordCounter.Reaches _ _ (if narrow (parse (encodeCNF F)) then .inl (concreteCounter.init (entry (encodeCNF F))) else .inr (wide.init (parse (encodeCNF F)))) _
    rw [parse_exact, (narrow_exact F).mpr hw]
    exact left_run hbody
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))
  · have hp : 1 ≤ (F.n+(encodeCNF F).length+3)^d*2^(H F.n) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
    have hb : B ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    omega

#print axioms ambient_poly
#print axioms wordCounterCompiler
#print axioms wordCounter_exact_above_width3
#print axioms wordCounter_exact_subexponential_on_width3
end GIR.Complexity.PolyTContractCounter
