import GIR.Complexity.Enumeration.PolyTTraversal
import GIR.Complexity.Geography.PolyTPreparationRun
import GIR.Geography.PreparedView

/-! The outer executable of the prepared dense counter, with one explicit
remaining machine parameter: a single signed contraction. All advice,
axis and bounded-mask visits are generated internally in source order.
No function-valued oracle or precomputed advice/selection archive is data. -/
namespace GIR.Complexity.PolyTDenseTraversal
open Groundwork Groundwork.Stepped GIR.RobustRetrieval GIR.Counting GIR.Geography
open PolyTTraversal ProducerControl
set_option maxHeartbeats 500000

abbrev PreparedOutput := PolyTPreparationRun.Output
abbrev EtaInput := PreparedOutput × List Nat
abbrev AxisInput := EtaInput × Nat
abbrev GammaInput := AxisInput × List Nat
abbrev ContractInput := GammaInput × Mask
abbrev Contraction := Stepped ContractInput Int

/-- Same radices as ProducerControl.adviceRadices, computed from the
actual encoded block list and keys, not supplied by the caller. -/
def radices (p : PreparedOutput) : List Nat :=
  p.1.2.2.1.flatMap fun b => p.1.2.1.map fun _ => b.length+1

def width (p : PreparedOutput) : Nat := 2*p.1.1.2.1
def incidences (p : PreparedOutput) : Nat := p.1.2.2.2.1.length

def axisStart (w : Nat) : Option Nat := if 0<w then some 0 else none
def axisNext (w i : Nat) : Option Nat := if i+1<w then some (i+1) else none

def axes {α β : Type} [HasSize α] (w : α → Nat) (build : α → Nat → β)
    (D : Stepped β Int) : Stepped α Int :=
  PolyTContextLoop.machine (fun a => axisStart (w a))
    (fun a i => axisNext (w a) i) (fun a i => some (build a i)) D

def maskBody (D : Contraction) : Stepped GammaInput Int :=
  masks (fun x => incidences x.1.1.1) (fun x => x.1.1.1.2) Prod.mk D

def gammaBody (D : Contraction) : Stepped AxisInput Int :=
  advice (fun x => radices x.1.1) Prod.mk (maskBody D)

def axisBody (D : Contraction) : Stepped EtaInput Int :=
  axes (fun x => width x.1) Prod.mk (gammaBody D)

def signedBody (D : Contraction) : Stepped PreparedOutput Int :=
  advice radices Prod.mk (axisBody D)

def body (D : Contraction) : Stepped PreparedOutput Nat :=
  (signedBody D).mapOut Int.toNat

/-- Reference result of each of the same four nested computations. -/
def maskValue (v : ContractInput → Int) (x : GammaInput) : Int :=
  foldMasks (fun m z => z+v (x,m)) (incidences x.1.1.1) x.1.1.1.2 [] 0

def gammaValue (v : ContractInput → Int) (x : AxisInput) : Int :=
  foldChoices (fun g z => z+maskValue v (x,g)) ((radices x.1.1).map List.range) [] 0

def axisValue (v : ContractInput → Int) (x : EtaInput) : Int :=
  (List.range (width x.1)).foldl (fun z i => z+gammaValue v (x,i)) 0

def signedValue (v : ContractInput → Int) (p : PreparedOutput) : Int :=
  foldChoices (fun e z => z+axisValue v (p,e)) ((radices p).map List.range) [] 0

/-- All axes are data counters, not an externally generated unary width. -/
private theorem axis_orbit_from (i n : Nat) :
    Orbit (axisNext (i+n)) (if n=0 then none else some i) (List.range' i n) := by
  induction n generalizing i with
  | zero => simp only [List.range'_zero]; exact .nil
  | succ n ih =>
    rw [ite_eq_right (by omega),List.range'_succ]
    apply Orbit.cons
    have h := ih (i+1)
    rw [show i+1+n = i+(n+1) by omega] at h
    have he : axisNext (i+(n+1)) i = if n=0 then none else some (i+1) := by
      unfold axisNext
      by_cases hn : n=0 <;> simp [hn]
    rw [he]
    exact h

theorem axis_orbit (w : Nat) : Orbit (axisNext w) (axisStart w) (List.range w) := by
  have h := axis_orbit_from 0 w
  rw [Nat.zero_add,← List.range_eq_range'] at h
  by_cases hw : w=0
  · simp [axisStart,hw] at h ⊢; exact h
  · have hp : 0<w := by omega
    simpa [axisStart,hw,hp] using h

theorem axes_runs {α β : Type} [HasSize α] (w : α → Nat) (build : α → Nat → β)
    (D : Stepped β Int) (a : α) (v : β → Int) (T S B : Nat)
    (hD : ∀ i ∈ List.range (w a), D.Runs (build a i) T S (v (build a i)))
    (hB : ∀ i ∈ List.range (w a), len (v (build a i)) ≤ B) :
    (axes w build D).Runs a (w a*(T+1))
      (size a+size (w a)+(len (0 : Int)+w a*(B+len (0 : Int)))+S+2)
      ((List.range (w a)).foldl (fun z i => z+v (build a i)) 0) := by
  have h := PolyTContextLoop.runs (fun a => axisStart (w a))
    (fun a i => axisNext (w a) i) (fun a i => some (build a i)) D a (List.range (w a)) v T S (size (w a)) B
    (axis_orbit _) (fun i hi => size_nat_mono (Nat.le_of_lt (List.mem_range.mp hi)))
    (fun i hi b hb => by cases hb; exact hD i hi)
    (fun i hi b hb => by cases hb; exact hB i hi)
  simpa only [axes,List.length_range,Option.elim_some] using h

theorem axes_runs_log {α β : Type} [HasSize α] (w : α → Nat) (build : α → Nat → β)
    (D : Stepped β Int) (a : α) (v : β → Int) (T S B : Nat)
    (hD : ∀ i ∈ List.range (w a), D.Runs (build a i) T S (v (build a i)))
    (hB : ∀ i ∈ List.range (w a), len (v (build a i)) ≤ B) :
    (axes w build D).Runs a (w a*(T+1))
      (size a+size (w a)+(min (len (0 : Int)+w a*(B+len (0 : Int))) (3*(B+len (0 : Int)+Nat.size (w a)+1)+5))+S+2)
      ((List.range (w a)).foldl (fun z i => z+v (build a i)) 0) := by
  have h := PolyTContextLoop.runs_with_log_sum (fun a => axisStart (w a))
    (fun a i => axisNext (w a) i) (fun a i => some (build a i)) D a (List.range (w a)) v T S (size (w a)) B
    (axis_orbit _) (fun i hi => size_nat_mono (Nat.le_of_lt (List.mem_range.mp hi)))
    (fun i hi b hb => by cases hb; exact hD i hi)
    (fun i hi b hb => by cases hb; exact hB i hi)
  simpa only [axes,List.length_range,Option.elim_some] using h

/-- The ordered selected digits are bounded by the original radix data. -/
theorem choices_size (ds : List Nat) (d : List Nat) (hd : d ∈ choices (ds.map List.range)) : size d ≤ size ds := by
  induction ds generalizing d with
  | nil =>
    have h : d=[] := by simpa [choices] using hd
    subst d
    exact Nat.le_refl _
  | cons m ds ih =>
    simp only [List.map_cons,GIR.cartesianWords] at hd
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hd
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    have h₁ := size_nat_mono (Nat.le_of_lt (List.mem_range.mp hj))
    have h₂ := ih t ht
    rw [size_cons,size_cons]
    omega

/-- The exact ordered traversal on prepared data, with the source scheme's
natural advice domains transported through the integer cast. -/
theorem radices_eq (p : Prepared) (cap : Nat) :
    (radices (PolyTPreparationRun.encodePrepared p,cap)).map (fun m => (List.range m).map Int.ofNat) = hintDomains p := by
  unfold radices PolyTPreparationRun.encodePrepared hintDomains
  simp [List.map_flatMap,List.flatMap_map]

private theorem foldChoices_cast {γ : Type} (f : List Int → γ → γ)
    (ds : List (List Nat)) (pre : List Nat) (z : γ) :
    foldChoices f (ds.map (List.map Int.ofNat)) (pre.map Int.ofNat) z =
      foldChoices (fun d a => f (d.map Int.ofNat) a) ds pre z := by
  induction ds generalizing pre z with
  | nil => simp [foldChoices,List.map_reverse]
  | cons d ds ih =>
    simp only [List.map_cons,foldChoices,List.foldl_map]
    induction d generalizing z with
    | nil => rfl
    | cons j js hd =>
      simp only [List.foldl_cons]
      rw [← List.map_cons,ih]
      exact hd _

private theorem foldl_base {α : Type} (f : α → Int) (xs : List α) (z : Int) :
    xs.foldl (fun a d => a+f d) z = z+xs.foldl (fun a d => a+f d) 0 := by
  rw [foldl_int_sum,foldl_int_sum,Int.zero_add]

private theorem mask_base (f : Mask → Int) (n cap : Nat) (z : Int) :
    foldMasks (fun m a => a+f m) n cap [] z = z+foldMasks (fun m a => a+f m) n cap [] 0 := by
  rw [foldMasks_eq_boundedWeightMasks_sum,foldMasks_eq_boundedWeightMasks_sum,Int.zero_add]

private theorem advice_base {α : Type} (f : List α → Int) (ds : List (List α)) (z : Int) :
    foldChoices (fun d a => a+f d) ds [] z = z+foldChoices (fun d a => a+f d) ds [] 0 := by
  rw [choice_fold,choice_fold]
  simp only [List.reverse_nil,List.nil_append]
  exact foldl_base f _ z

/-- Per-contraction correctness target; this is the existing sparse
specification of the dense contraction, not an executable fallback. -/
def specification (p : Prepared) (cap : Nat) (x : ContractInput) : Int :=
  let s := preparedView p
  schemeContract s (s.unpack (x.1.1.1.2.map Int.ofNat))
    (s.unpack (x.1.2.map Int.ofNat)) x.1.1.2 cap x.2

/-- The outer executable sums exactly the existing scheme count once
its actual contraction body has the stated value. No commutativity of
contraction computations is assumed; the traversal order is preserved. -/
theorem signedValue_eq (p : Prepared) (cap : Nat) :
    signedValue (specification p cap) (PolyTPreparationRun.encodePrepared p,cap) =
      countWithScheme (preparedView p) cap := by
  let q := (PolyTPreparationRun.encodePrepared p,cap)
  let s := preparedView p
  let ds := (radices q).map List.range
  have hds : ds.map (List.map Int.ofNat) = s.domains := by
    simpa [ds,q,s,preparedView,List.map_map,Function.comp_def] using radices_eq p cap
  have hw : width q = s.width := rfl
  have hi : incidences q = s.incidences.length := by simp [incidences,q,PolyTPreparationRun.encodePrepared,s,preparedView]
  let inner := fun (e g : List Int) (i : Nat) (z : Int) =>
    foldMasks (fun m a => a+schemeContract s (s.unpack e) (s.unpack g) i cap m)
      s.incidences.length cap [] z
  let gamma := fun (e : List Int) (i : Nat) (z : Int) =>
    foldChoices (fun g a => inner e g i a) s.domains [] z
  have hm (e g : List Nat) (i : Nat) (z : Int) :
      inner (e.map Int.ofNat) (g.map Int.ofNat) i z =
        z+maskValue (specification p cap) (((q,e),i),g) := by
    unfold inner
    rw [mask_base]
    unfold maskValue
    simp only [hi]
    rfl
  have hg (e : List Nat) (i : Nat) (z : Int) :
      gamma (e.map Int.ofNat) i z = z+gammaValue (specification p cap) ((q,e),i) := by
    unfold gamma
    rw [← hds,show ([] : List Int) = ([] : List Nat).map Int.ofNat from rfl,foldChoices_cast]
    simp only [hm]
    rw [advice_base]
    rfl
  let axis := fun (e : List Int) (z : Int) => (List.range s.width).foldl (fun a i => gamma e i a) z
  have ha (e : List Nat) (z : Int) : axis (e.map Int.ofNat) z = z+axisValue (specification p cap) (q,e) := by
    unfold axis
    simp only [hg]
    rw [foldl_base]
    unfold axisValue
    rw [hw]
  change signedValue (specification p cap) q = foldChoices (fun e z => axis e z) s.domains [] 0
  rw [← hds,show ([] : List Int) = ([] : List Nat).map Int.ofNat from rfl,foldChoices_cast]
  simp only [ha]
  rfl

#print axioms axes_runs
#print axioms axes_runs_log
#print axioms choices_size
#print axioms radices_eq
#print axioms signedValue_eq
end GIR.Complexity.PolyTDenseTraversal
