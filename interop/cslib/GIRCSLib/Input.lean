import GIR.Complexity.Composition.ETHCorollary
import GIR.Complexity.Composition.ETHInput
import CslibFrontier.Computability.Complexity.FineGrained
import CslibFrontier.Logics.Propositional.CNF.ModelCount.DenseRelabel
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Polynomial translation from the exact CSLib input encoding to the
frozen GIR wire. Finite-index witnesses exist only in the correctness
proof. The executable uses natural-number dense relabeling and a width
guard. Repeated clauses are kept; wide formulas are mapped to one empty
clause, and hence rejected, without invoking a wide exponential counter. -/
namespace GIR.CSLibBridge

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime
abbrev Formula := Cslib.Logic.PL.CNF Nat
abbrev Frozen := GIR.Contract.V1.CNF
abbrev Word := List Bool
open GIR.Complexity.ContractInput

def widthFlag (φ : Formula) : Bool := φ.all fun c => decide (c.length ≤ 3)
def guardedRaw (φ : Formula) : Formula :=
  if widthFlag φ then φ.denseRelabel else [[]]

private def frozenDense (φ : Formula) : Frozen :=
  ⟨φ.numVars, φ.denseRelabel.attach.map fun c =>
    c.val.attach.map fun l =>
      (⟨l.val.1, CNF.mem_vars_denseRelabel_lt φ
        (CNF.mem_vars.mpr ⟨c.val,c.property,l.val.2,by
          simpa only [Prod.eta] using l.property⟩)⟩,l.val.2)⟩

def frozen (φ : Formula) : Frozen :=
  if widthFlag φ then frozenDense φ else ⟨φ.numVars,[[]]⟩

@[simp] theorem frozen_n (φ : Formula) : (frozen φ).n = φ.numVars := by
  unfold frozen
  split <;> rfl

private theorem map_attach_project {α β : Type} (xs : List α)
    (f : {x // x ∈ xs} → β) (g : α → β)
    (h : ∀ x, f x = g x.val) : xs.attach.map f = xs.map g := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,h]
    simp

private theorem raw_dense (φ : Formula) :
    raw (frozenDense φ) = (φ.numVars,φ.denseRelabel) := by
  unfold raw frozenDense
  congr 1
  rw [List.map_map]
  calc
    _ = φ.denseRelabel.map id := by
      apply map_attach_project
      intro c
      simp only [Function.comp_apply,id_eq,List.map_map]
      calc
        _ = c.val.map id := by
          apply map_attach_project
          intro l
          exact Prod.eta _
        _ = c.val := List.map_id _
    _ = φ.denseRelabel := List.map_id _

theorem raw_frozen (φ : Formula) :
    raw (frozen φ) = (φ.numVars,guardedRaw φ) := by
  by_cases h : widthFlag φ = true
  · simpa only [frozen,guardedRaw,if_pos h] using raw_dense φ
  · have hf : frozen φ = (⟨φ.numVars,[[]]⟩ : Frozen) := by
      unfold frozen
      exact if_neg h
    have hg : guardedRaw φ = ([[]] : Formula) := by
      unfold guardedRaw
      exact if_neg h
    rw [hf,hg]
    rfl

theorem frozen_width (φ : Formula) : GIR.Contract.V1.width3 (frozen φ) := by
  apply (narrow_exact _).mp
  rw [raw_frozen]
  unfold narrow guardedRaw
  by_cases h : widthFlag φ = true
  · have hw : ∀ c ∈ φ, c.length ≤ 3 := by
      simpa [widthFlag,List.all_eq_true] using h
    have hd := (CNF.all_length_le_denseRelabel φ).mpr hw
    simp [h,List.all_eq_true]
    exact hd
  · have h' : widthFlag φ = false := Bool.eq_false_of_not_eq_true h
    simp [h']

private theorem raw_sat_iff (ψ : Formula) :
    Groundwork.Decode.SatN ψ ↔ ψ.Satisfiable := by
  simp only [Groundwork.Decode.SatN,CNF.Satisfiable,CNF.eval_eq_true_iff,
    Clause.eval_eq_true_iff]

theorem satisfiable_frozen (φ : Formula) :
    Sat3.Satisfiable (frozen φ).clauses ↔ φ ∈ ThreeSAT := by
  have h := Groundwork.Decode.satN_toN (frozen φ).clauses
  have he : Groundwork.Decode.toN (frozen φ).clauses = guardedRaw φ :=
    congrArg Prod.snd (raw_frozen φ)
  rw [he,raw_sat_iff] at h
  rw [← h]
  by_cases hw : widthFlag φ = true
  · have hw' : ∀ c ∈ φ, c.length ≤ 3 := by
      simpa [widthFlag,List.all_eq_true] using hw
    simp [guardedRaw,hw,ThreeSAT,CNF.satisfiable_denseRelabel]
    exact fun _ => hw'
  · have hf : widthFlag φ = false := Bool.eq_false_of_not_eq_true hw
    have hn : ¬ (∀ c ∈ φ, c.length ≤ 3) := by
      intro hh
      exact hw (by simpa [widthFlag,List.all_eq_true] using hh)
    simp [guardedRaw,hf,ThreeSAT,hn,CNF.Satisfiable]

abbrev encULit : (Nat × Bool) ↪ Word := encProd encUnary encBool
abbrev encUClause : List (Nat × Bool) ↪ Word := encList encULit
abbrev encUFormula : Formula ↪ Word := encList encUClause

def rawWire (p : Nat × Formula) : Word :=
  GIR.Contract.V1.unary p.1 ++ GIR.Contract.V1.unary p.2.length ++ p.2.flatMap rowWord

def wire (φ : Formula) : Word := rawWire (φ.numVars,guardedRaw φ)

theorem wire_exact (φ : Formula) : wire φ = GIR.Contract.V1.encodeCNF (frozen φ) := by
  rw [wire,← raw_frozen]
  simp [rawWire,raw,GIR.Contract.V1.encodeCNF,rowWord,litWord,
    GIR.Contract.V1.signBit,List.flatMap_map]

private theorem unary_poly :
    ComputableInPolyTime GIR.Contract.V1.unary encUnary (encList encBool) := by
  unfold GIR.Contract.V1.unary
  exact (listAppend encBool).comp ((replicate id' (const true)).prod (const [false]))

private theorem bits_step (n : Nat) (hn : n ≠ 0) :
    Nat.bits n = (n % 2 == 1) :: Nat.bits (n / 2) := by
  have h : Nat.bit (n % 2 == 1) (n / 2) = n := by
    rw [Nat.bit_val]
    have hm := Nat.mod_lt n (by decide : 0 < 2)
    have hd := Nat.mod_add_div n 2
    by_cases he : n % 2 = 1
    · simp [he]; omega
    · have hz : n % 2 = 0 := by omega
      simp [hz]; omega
  conv_lhs => rw [← h]
  apply Nat.bits_append_bit
  intro hz
  by_contra hf
  apply hn
  rw [← h, hz]
  have hb : (n % 2 == 1) = false := by cases hb : (n % 2 == 1) <;> simp_all
  simp [hb, Nat.bit_val]

private theorem aux_bits (fuel n : Nat) (h : n < 2 ^ fuel) :
    GIR.Contract.V1.binaryAux fuel n = Nat.bits n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    subst n
    rfl
  | succ fuel ih =>
    by_cases hn : n = 0
    · subst n
      rfl
    · have hd : n / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
      simp only [GIR.Contract.V1.binaryAux, beq_iff_eq, ite_eq_right hn,
        GIR.Contract.V1.signBit, bits_step n hn]
      rw [ih _ hd]

private theorem binaryIndex_poly :
    ComputableInPolyTime GIR.Contract.V1.binaryIndex encUnary (encList encBool) := by
  have hb : ComputableInPolyTime Nat.bits encUnary (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (natBits.comp unary_to_binary)
  have hp : ComputableInPolyTime (fun b : Bool => [true,b]) encBool (encList encBool) :=
    of_finite _
  have hd := (flatten encBool).comp ((map hp).comp hb)
  refine ((listAppend encBool).comp (hd.prod (const [false]))).of_enc_eq fun n => ?_
  apply congrArg (encList encBool)
  simp [GIR.Contract.V1.binaryIndex, aux_bits _ _ (Nat.lt_size_self n),
    List.flatMap_def, Function.comp_def]

private theorem literal_poly :
    ComputableInPolyTime litWord encULit (encList encBool) := by
  unfold litWord
  exact (listAppend encBool).comp
    ((binaryIndex_poly.comp (fst encUnary encBool)).prod (by polytime))

private theorem row_poly :
    ComputableInPolyTime rowWord encUClause (encList encBool) := by
  have h := (listAppend encBool).comp
    ((unary_poly.comp (length_list encULit)).prod
      ((flatten encBool).comp (map literal_poly)))
  exact h.of_enc_eq (fun p => by
    apply congrArg (encList encBool)
    simp [rowWord,List.flatMap_def,Function.comp_def])

private theorem rawWire_poly :
    ComputableInPolyTime rawWire (encProd encUnary encUFormula) (encList encBool) := by
  have h1 := unary_poly.comp (fst encUnary encUFormula)
  have h2 := unary_poly.comp ((length_list encUClause).comp (snd encUnary encUFormula))
  have h3 := ((flatten encBool).comp (map row_poly)).comp (snd encUnary encUFormula)
  have h := (listAppend encBool).comp (((listAppend encBool).comp (h1.prod h2)).prod h3)
  exact h.of_enc_eq (fun p => by
    apply congrArg (encList encBool)
    simp [rawWire,List.flatMap_def,Function.comp_def,List.append_assoc])

theorem wire_poly : ComputableInPolyTime wire encCNF (encList encBool) := by
  have h : ComputableInPolyTime guardedRaw encCNF encUFormula :=
    (computableInPolyTime_all_length_le 3).ite
      (CNF.computableInPolyTime_denseRelabel_unary encNat) (const [[]])
  exact rawWire_poly.comp (SAT.computableInPolyTime_numVars.prod h)

end GIR.CSLibBridge
