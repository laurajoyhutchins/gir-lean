import GIR.Complexity.Machine.ProducerFieldLoader

/-! Ordered physical loading of a fixed sequence of distinct field
destinations. Each field is decoded using the existing real reader and
transfer program. The residual terminator is explicit; the caller may
consume it or retain it as a frame boundary. -/
namespace GIR.Complexity.ProducerFieldLoader
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding

def loadFields {r s : Nat} (p : RecordPrograms.Ports r s) : List (Fin s) → Cmd r s
  | [] => .base .skip
  | i::is => .seq (readField p i) (loadFields p is)

def loadCost {s : Nat} (fields : List (Fin s × List Bool)) : Nat :=
  (fields.map fun e => 9*e.2.length+8).sum

/-- The actual list of framed words is read in order. All destinations
are distinct and initially empty, and every unrelated stack is framed.
Neither record lengths nor contents are used to construct the command. -/
theorem loadFields_eval {r s : Nat} (p : RecordPrograms.Ports r s)
    (fields : List (Fin s × List Bool)) (a : State r s) (suffix : List Bool)
    (hsrc : a.stacks p.source = encodeRecords (fields.map Prod.snd)++suffix)
    (hpay : a.stacks p.payload = [])
    (hnd : (fields.map Prod.fst).Nodup)
    (hport : ∀ e ∈ fields, e.1 ≠ p.source ∧ e.1 ≠ p.payload)
    (hclean : ∀ e ∈ fields, a.stacks e.1 = []) :
    ∃ b, Eval (loadFields p (fields.map Prod.fst)) (loadCost fields) a b ∧
      b.stacks p.source = encodeRecords []++suffix ∧ b.stacks p.payload = [] ∧
      (∀ e ∈ fields, b.stacks e.1 = e.2) ∧
      (∀ i : Fin s, i ≠ p.source → i ≠ p.payload →
        i ∉ fields.map Prod.fst → b.stacks i = a.stacks i) ∧
      (∀ i : Fin r, i ≠ p.tag → i ≠ p.present → i ≠ p.found → b.regs i = a.regs i) := by
  induction fields generalizing a with
  | nil =>
    exact ⟨a,.base (.skip _),hsrc,hpay,by simp,by intros; rfl,by intros; rfl⟩
  | cons e es ih =>
    rcases e with ⟨dst,bits⟩
    have hnd' := List.nodup_cons.mp (show (dst::es.map Prod.fst).Nodup from hnd)
    obtain ⟨hs,hp⟩ := hport (dst,bits) (by simp)
    let tail := encodeRecords (es.map Prod.snd)++suffix
    have hsrc' : a.stacks p.source = true::(Encoding.frame bits++tail) := by
      rw [hsrc]
      change (true::(Encoding.frame bits++encodeRecords (es.map Prod.snd)))++suffix = _
      simp [tail,List.append_assoc]
    obtain ⟨c,hc,hcs,hcp,hcd,hcf,hcr⟩ :=
      readField_eval_frame p dst hs hp a bits tail hsrc' hpay (hclean (dst,bits) (by simp))
    have hclean' : ∀ e ∈ es, c.stacks e.1 = [] := by
      intro e he
      have h := hport e (List.mem_cons_of_mem _ he)
      have hne : e.1 ≠ dst := by
        intro heq
        apply hnd'.1
        exact List.mem_map.mpr ⟨e,he,heq⟩
      exact (hcf e.1 h.1 h.2 hne).trans (hclean e (List.mem_cons_of_mem _ he))
    obtain ⟨b,hb,hbs,hbp,hbd,hbf,hbr⟩ := ih c hcs hcp hnd'.2
      (fun e he => hport e (List.mem_cons_of_mem _ he)) hclean'
    refine ⟨b,hc.seq hb,hbs,hbp,?_,?_,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact (hbf dst hs hp hnd'.1).trans hcd
      · exact hbd e he
    · intro i his hip him
      have hid : i ≠ dst := by intro h; apply him; simp [h]
      have him' : i ∉ es.map Prod.fst := by intro h; apply him; simp [h]
      exact (hbf i his hip him').trans (hcf i his hip hid)
    · intro i ht hpr hf
      exact (hbr i ht hpr hf).trans (hcr i ht hpr hf)

#print axioms loadFields_eval
end GIR.Complexity.ProducerFieldLoader
