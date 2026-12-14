import GIR.Complexity.Composition.PolyTDenseTraversalCompiler

/-! Actual four-level run composition. Its only computational premise is
an admitted signed contraction run with common time, space and bit bounds. -/
namespace GIR.Complexity.PolyTDenseTraversal
open Groundwork Groundwork.Stepped PolyTTraversal ProducerControl GIR.Counting GIR.RobustRetrieval
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def digits (p : PreparedOutput) := choices ((radices p).map List.range)
def selections (p : PreparedOutput) := boundedWeightMasks (incidences p) p.2
def maskVisits (p : PreparedOutput) := 2*maskNodeCount (incidences p) p.2
def adviceVisits (p : PreparedOutput) := 2*choiceNodes (radices p)
def sumBudget (J B : Nat) :=
  min (len (0 : Int)+J*(B+len (0 : Int)))
    (3*(B+len (0 : Int)+Nat.size J+1)+5)

private theorem selections_length (p : PreparedOutput) : (selections p).length ≤ maskVisits p := by
  obtain ⟨xs,hL,_,hP,_⟩ := mask_orbit (incidences p) p.2
  unfold selections maskVisits
  rw [← hP,← hL]
  exact List.length_filterMap_le _ _
private theorem digits_length (p : PreparedOutput) : (digits p).length ≤ adviceVisits p := by
  obtain ⟨xs,hL,_,hP,_⟩ := choice_orbit (radices p)
  unfold digits adviceVisits
  rw [← hP,← hL]
  exact List.length_filterMap_le _ _
private theorem sum_len {α : Type} (v : α → Int) (xs : List α) (J B : Nat)
    (hJ : xs.length ≤ J) (hB : ∀ x ∈ xs, len (v x) ≤ B) :
    len (xs.foldl (fun z x => z+v x) 0) ≤ sumBudget J B := by
  have h := PolyTContextLoop.fold_add_len v xs 0 B hB
  exact le_min (h.trans (Nat.add_le_add_left (Nat.mul_le_mul hJ (Nat.le_add_right _ _)) _))
    (PolyTContextLoop.fold_add_len_log v xs J (B+len (0 : Int)) hJ
      (fun x hx => (hB x hx).trans (Nat.le_add_right _ _)))

structure Budget where
  time : Nat
  space : Nat
  bits : Nat

def contextBudget (p : PreparedOutput) := size p+2*size (radices p)+size (width p)+4

/-- Shared arithmetic of a guarded cursor fold: visit count, context,
cursor overhead and the certified child budget. -/
def cursorBudget (J C R : Nat) (b : Budget) : Budget :=
  ⟨J*(b.time+1),C+R+sumBudget J b.bits+b.space+2,sumBudget J b.bits⟩

def maskBudget (p : PreparedOutput) (b : Budget) : Budget :=
  cursorBudget (maskVisits p) (contextBudget p+size ((incidences p,p.2,[],true,true) : MaskControl))
    (min (4*maskVisits p) (maskCursorBound (incidences p) p.2)) b
def choiceBudget (p : PreparedOutput) (b : Budget) : Budget :=
  cursorBudget (adviceVisits p) (contextBudget p+size ((radices p,[],[],true,true) : ChoiceControl))
    (min (5*adviceVisits p) (choiceCursorBound (radices p))) b
def axisBudget (p : PreparedOutput) (b : Budget) : Budget :=
  cursorBudget (width p) (contextBudget p+size (width p)) 0 b
/-- The existing cursor constructors, in child-to-parent composition order.
This is a resource description of the actual nested body, not a new machine. -/
inductive CursorLayer where
  | mask
  | advice
  | axis

def traversalLayers : List CursorLayer := [.mask,.advice,.axis,.advice]

def layerBudget (p : PreparedOutput) (b : Budget) : CursorLayer → Budget
  | .mask => maskBudget p b
  | .advice => choiceBudget p b
  | .axis => axisBudget p b

def layerVisits (p : PreparedOutput) : CursorLayer → Nat
  | .mask => maskVisits p
  | .advice => adviceVisits p
  | .axis => width p

/-- Evaluate the resource composition using the same local budgets that
the run certificates use. -/
def totalBudget (p : PreparedOutput) (b : Budget) : Budget :=
  traversalLayers.foldl (layerBudget p) b

/-- Cumulative nested phase budgets, beginning with the admitted
contraction budget. Uses exactly the same layer sequence as totalBudget. -/
def traversalBudgetProfile (p : PreparedOutput) (b : Budget) : List Budget :=
  traversalLayers.scanl (layerBudget p) b

def ContractRuns (D : Contraction) (p : PreparedOutput) (v : ContractInput → Int) (b : Budget) : Prop :=
  ∀ e ∈ digits p, ∀ i ∈ List.range (width p), ∀ g ∈ digits p, ∀ m ∈ selections p,
    D.Runs ((((p,e),i),g),m) b.time b.space (v ((((p,e),i),g),m)) ∧
    len (v ((((p,e),i),g),m)) ≤ b.bits

private theorem context_eta (p : PreparedOutput) (e : List Nat) (he : e ∈ digits p) :
    size ((p,e) : EtaInput) ≤ contextBudget p := by
  have h := choices_size (radices p) e he
  simp only [contextBudget,size_prod]; omega
private theorem context_axis (p : PreparedOutput) (e : List Nat) (he : e ∈ digits p) (i : Nat) (hi : i ∈ List.range (width p)) :
    size (((p,e),i) : AxisInput) ≤ contextBudget p := by
  have h := choices_size (radices p) e he
  have h' := size_nat_mono (Nat.le_of_lt (List.mem_range.mp hi))
  simp only [contextBudget,size_prod]; omega
private theorem context_gamma (p : PreparedOutput) (e : List Nat) (he : e ∈ digits p) (i : Nat) (hi : i ∈ List.range (width p)) (g : List Nat) (hg : g ∈ digits p) :
    size ((((p,e),i),g) : GammaInput) ≤ contextBudget p := by
  have h := choices_size (radices p) e he
  have h' := size_nat_mono (Nat.le_of_lt (List.mem_range.mp hi))
  have h'' := choices_size (radices p) g hg
  simp only [contextBudget,size_prod]; omega

theorem mask_run (D : Contraction) (p : PreparedOutput) (v : ContractInput → Int) (b : Budget)
    (h : ContractRuns D p v b) (e : List Nat) (he : e ∈ digits p) (i : Nat) (hi : i ∈ List.range (width p)) (g : List Nat) (hg : g ∈ digits p) :
    (maskBody D).Runs (((p,e),i),g) (maskBudget p b).time (maskBudget p b).space (maskValue v (((p,e),i),g)) ∧
    len (maskValue v (((p,e),i),g)) ≤ (maskBudget p b).bits := by
  let x : GammaInput := (((p,e),i),g)
  have hr := masks_runs_log (fun x : GammaInput => incidences x.1.1.1) (fun x => x.1.1.1.2) Prod.mk D x v b.time b.space b.bits
    (fun m hm => (h e he i hi g hg m hm).1) (fun m hm => (h e he i hi g hg m hm).2)
  have hs := context_gamma p e he i hi g hg
  change size x ≤ contextBudget p at hs
  refine ⟨hr.mono le_rfl (by
    change size x+size ((incidences p,p.2,[],true,true) : MaskControl)+min (4*maskVisits p) (maskCursorBound (incidences p) p.2)+sumBudget (maskVisits p) b.bits+b.space+2 ≤ contextBudget p+size ((incidences p,p.2,[],true,true) : MaskControl)+min (4*maskVisits p) (maskCursorBound (incidences p) p.2)+sumBudget (maskVisits p) b.bits+b.space+2
    omega),?_⟩
  unfold maskValue
  rw [foldMasks_eq_boundedWeightMasks_foldl]
  simp only [List.reverse_nil,List.nil_append]
  exact sum_len (fun m => v (x,m)) (selections p) (maskVisits p) b.bits (selections_length p) (fun m hm => (h e he i hi g hg m hm).2)

theorem gamma_run (D : Contraction) (p : PreparedOutput) (v : ContractInput → Int) (b : Budget)
    (h : ContractRuns D p v b) (e : List Nat) (he : e ∈ digits p) (i : Nat) (hi : i ∈ List.range (width p)) :
    (gammaBody D).Runs ((p,e),i) (choiceBudget p (maskBudget p b)).time (choiceBudget p (maskBudget p b)).space (gammaValue v ((p,e),i)) ∧
    len (gammaValue v ((p,e),i)) ≤ (choiceBudget p (maskBudget p b)).bits := by
  let x : AxisInput := ((p,e),i)
  let mb := maskBudget p b
  have hr := advice_runs_log (fun x : AxisInput => radices x.1.1) Prod.mk (maskBody D) x (maskValue v) mb.time mb.space mb.bits
    (fun g hg => (mask_run D p v b h e he i hi g hg).1) (fun g hg => (mask_run D p v b h e he i hi g hg).2)
  have hs := context_axis p e he i hi
  change size x ≤ contextBudget p at hs
  refine ⟨hr.mono le_rfl (by
    change size x+size ((radices p,[],[],true,true) : ChoiceControl)+min (5*adviceVisits p) (choiceCursorBound (radices p))+sumBudget (adviceVisits p) mb.bits+mb.space+2 ≤ contextBudget p+size ((radices p,[],[],true,true) : ChoiceControl)+min (5*adviceVisits p) (choiceCursorBound (radices p))+sumBudget (adviceVisits p) mb.bits+mb.space+2
    omega),?_⟩
  unfold gammaValue
  rw [choice_fold]
  simp only [List.reverse_nil,List.nil_append]
  exact sum_len (fun g => maskValue v (x,g)) (digits p) (adviceVisits p) mb.bits (digits_length p) (fun g hg => (mask_run D p v b h e he i hi g hg).2)

theorem axis_run (D : Contraction) (p : PreparedOutput) (v : ContractInput → Int) (b : Budget)
    (h : ContractRuns D p v b) (e : List Nat) (he : e ∈ digits p) :
    (axisBody D).Runs (p,e) (axisBudget p (choiceBudget p (maskBudget p b))).time (axisBudget p (choiceBudget p (maskBudget p b))).space (axisValue v (p,e)) ∧
    len (axisValue v (p,e)) ≤ (axisBudget p (choiceBudget p (maskBudget p b))).bits := by
  let x : EtaInput := (p,e)
  let gb := choiceBudget p (maskBudget p b)
  have hr := axes_runs_log (fun x : EtaInput => width x.1) Prod.mk (gammaBody D) x (gammaValue v) gb.time gb.space gb.bits
    (fun i hi => (gamma_run D p v b h e he i hi).1) (fun i hi => (gamma_run D p v b h e he i hi).2)
  have hs := context_eta p e he
  change size x ≤ contextBudget p at hs
  refine ⟨hr.mono le_rfl (by
    change size x+size (width p)+sumBudget (width p) gb.bits+gb.space+2 ≤ contextBudget p+size (width p)+sumBudget (width p) gb.bits+gb.space+2
    omega),?_⟩
  exact sum_len (fun i => gammaValue v (x,i)) (List.range (width p)) (width p) gb.bits (by simp) (fun i hi => (gamma_run D p v b h e he i hi).2)

theorem body_runs (D : Contraction) (p : PreparedOutput) (v : ContractInput → Int) (b : Budget)
    (h : ContractRuns D p v b) :
    (body D).Runs p (totalBudget p b).time (totalBudget p b).space (signedValue v p).toNat := by
  let ab := axisBudget p (choiceBudget p (maskBudget p b))
  have hr := advice_runs_log radices Prod.mk (axisBody D) p (axisValue v) ab.time ab.space ab.bits
    (fun e he => (axis_run D p v b h e he).1) (fun e he => (axis_run D p v b h e he).2)
  have hs : size p ≤ contextBudget p := by unfold contextBudget; omega
  exact mapOut_runs (hr.mono le_rfl (by
    change size p+size ((radices p,[],[],true,true) : ChoiceControl)+min (5*adviceVisits p) (choiceCursorBound (radices p))+sumBudget (adviceVisits p) ab.bits+ab.space+2 ≤ contextBudget p+size ((radices p,[],[],true,true) : ChoiceControl)+min (5*adviceVisits p) (choiceCursorBound (radices p))+sumBudget (adviceVisits p) ab.bits+ab.space+2
    omega))

theorem body_runs_exact (D : Contraction) (p : GIR.Geography.Prepared) (cap : Nat) (b : Budget)
    (h : ContractRuns D (PolyTPreparationRun.encodePrepared p,cap) (specification p cap) b) :
    let q := (PolyTPreparationRun.encodePrepared p,cap)
    (body D).Runs q (totalBudget q b).time (totalBudget q b).space
      (countWithScheme (GIR.Geography.preparedView p) cap).toNat := by
  dsimp only
  rw [← signedValue_eq p cap]
  exact body_runs D _ _ b h

#print axioms body_runs
#print axioms body_runs_exact
end GIR.Complexity.PolyTDenseTraversal
