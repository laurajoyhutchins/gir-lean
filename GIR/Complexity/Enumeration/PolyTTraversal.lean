import GIR.Complexity.Enumeration.PolyTContextLoop
import GIR.Counting.MaskEnumeration

/-! The actual choice and bounded-mask controllers are lifted into the
shared signed stepped fold. The orbit is proof-side only; no Cartesian
archive, rejected-mask scan or preloaded contraction batch is introduced. -/
namespace GIR.Complexity.PolyTTraversal
open Groundwork Groundwork.Stepped GIR.Counting ProducerControl
open GIR.RobustRetrieval
set_option maxHeartbeats 500000

private theorem size_nat_inc (n : Nat) : size (n+1) ≤ size n+1 := by
  have h := PolyT.len_le_of_le_dbl (a:=n+1) (c:=n) (by omega)
  rw [len_nat,len_nat] at h
  rw [size_nat,size_nat]
  omega
theorem size_nat_mono {n m : Nat} (h : n ≤ m) : size n ≤ size m := by
  simp only [size_nat]; exact Nat.add_le_add_right (Nat.size_le_size h) 1
theorem size_cons {α : Type} [HasSize α] (a : α) (xs : List α) :
    size (a::xs) = size a+size xs+1 := by
  simp only [size_list,List.map_cons,List.sum_cons]; omega

/-- An all-state bound follows from actual transitions, not the number
of bits in a guessed encoding of a cursor. -/
theorem maskNext_size (c : MaskControl) : size (maskControlNext c) ≤ size c+4 := by
  rw [← maskNext_eq]
  rcases c with ⟨n,k,p,d,r⟩
  have hn := size_nat_inc n
  have hk := size_nat_inc k
  have hn' := size_nat_mono (Nat.sub_le n 1)
  have hk' := size_nat_mono (Nat.sub_le k 1)
  simp only [size_nat] at hn hk hn' hk'
  by_cases hn0 : n = 0 <;> by_cases hk0 : k = 0 <;> cases d <;> cases p with
  | nil => first | (simp [maskNext,hn0,hk0,size_prod,size_list]; done) | (simp [maskNext,hn0,hk0,size_prod,size_list]; omega)
  | cons b bs => cases b <;> simp [maskNext,hn0,hk0,size_prod,size_list] <;> omega

theorem choiceNext_size (c : ChoiceControl) : size (choiceControlNext c) ≤ size c+5 := by
  rw [← choiceNext_eq]
  rcases c with ⟨rs,bs,ds,d,r⟩
  cases d with
  | true =>
    cases rs with
    | nil => simp [choiceNext,size_prod,size_list]
    | cons m ms =>
      have hm := size_nat_mono (Nat.sub_le m 1)
      by_cases hz : m = 0 <;> simp [choiceNext,hz,size_prod,size_nat] at *
      omega
  | false =>
    cases bs with
    | nil => simp [choiceNext,size_prod,size_list]
    | cons m ms =>
      cases ds with
      | nil => simp [choiceNext,size_prod,size_list]
      | cons j js =>
        have hm := size_nat_mono (Nat.sub_le m 1)
        have hj := size_nat_inc j
        by_cases hz : m = 0 <;> simp [choiceNext,hz,size_prod] at * <;> omega

private theorem orbit_size {τ : Type} [HasSize τ] {next : τ → Option τ}
    {o : Option τ} {xs : List τ} (h : Orbit next o xs) (K : Nat)
    (hg : ∀ c c', next c = some c' → size c' ≤ size c+K) :
    ∀ c ∈ xs, size c ≤ o.elim 0 size + K*xs.length := by
  induction h with
  | nil => simp
  | @cons a as h ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · have hh := ih c hc
      have hs : (next a).elim 0 size ≤ size a+K := by
        cases he : next a with
        | none => simp
        | some b => exact hg a b he
      simp only [Option.elim_some,List.length_cons,Nat.mul_succ]
      omega

/-- A predicate preserved by the actual successor holds throughout
the proof-side orbit, without charging the orbit length as storage. -/
private theorem orbit_invariant {τ : Type} {next : τ → Option τ}
    {o : Option τ} {xs : List τ} (ho : Orbit next o xs) (P : τ → Prop)
    (hnext : ∀ c d, next c = some d → P c → P d)
    (hstart : ∀ c, o = some c → P c) : ∀ c ∈ xs, P c := by
  induction ho with
  | nil => simp
  | @cons a as h ih =>
    intro c hc
    have ha : P a := hstart a rfl
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ha
    · exact ih (fun d hd => hnext a d hd ha) c hc

/-- Remaining depth plus path length is conserved. Remaining budget
plus the number of selected true bits is also conserved. -/
def MaskInvariant (n cap : Nat) (c : MaskControl) : Prop :=
  c.1+c.2.2.1.length = n ∧ c.2.1+c.2.2.1.count true = cap

private theorem maskInvariant_next (n cap : Nat) (c : MaskControl)
    (h : MaskInvariant n cap c) : MaskInvariant n cap (maskControlNext c) := by
  rw [← maskNext_eq]
  rcases c with ⟨r,k,p,d,l⟩
  unfold MaskInvariant at h ⊢
  cases d <;> cases r <;> cases k <;> cases p with
  | nil => simp [maskNext] at h ⊢ <;> omega
  | cons b bs => cases b <;> simp [maskNext,List.count_cons] at h ⊢ <;> omega

/-- A depth-dependent, not visit-dependent, encoded control allowance. -/
def maskCursorBound (n cap : Nat) : Nat :=
  size n + size cap + 2*n+3

private theorem maskInvariant_size (n cap : Nat) (c : MaskControl)
    (h : MaskInvariant n cap c) : size c ≤ maskCursorBound n cap := by
  rcases c with ⟨r,k,p,d,l⟩
  change r+p.length = n ∧ k+p.count true = cap at h
  have hr := size_nat_mono (show r ≤ n by omega)
  have hk := size_nat_mono (show k ≤ cap by omega)
  have hp := EncodedSize.size_mask p
  unfold maskCursorBound
  simp only [size_prod,size_bool]
  omega

/-- A mixed-radix cursor splits its input into remaining and consumed
radices; a consumed radix is represented as budget + digit + one. -/
def ChoiceInvariant (ds : List Nat) (c : ChoiceControl) : Prop :=
  c.1.length+c.2.1.length = ds.length ∧
  c.2.1.length = c.2.2.1.length ∧
  c.1.sum+c.2.1.sum+c.2.2.1.sum+c.2.1.length = ds.sum

private theorem choiceInvariant_next (ds : List Nat) (c : ChoiceControl)
    (h : ChoiceInvariant ds c) : ChoiceInvariant ds (choiceControlNext c) := by
  rw [← choiceNext_eq]
  rcases c with ⟨rs,bs,vs,d,l⟩
  unfold ChoiceInvariant at h ⊢
  cases d with
  | true =>
    cases rs with
    | nil => simpa [choiceNext] using h
    | cons r rs =>
      cases r <;> simp [choiceNext,List.sum_cons] at h ⊢ <;> omega
  | false =>
    cases bs with
    | nil => simpa [choiceNext] using h
    | cons b bs =>
      cases vs with
      | nil => simpa [choiceNext] using h
      | cons v vs =>
        cases b <;> simp [choiceNext,List.sum_cons] at h ⊢ <;> omega

private theorem size_nat_list_sum (ds : List Nat) :
    size ds ≤ ds.sum+2*ds.length+1 := by
  induction ds with
  | nil => simp [size_list]
  | cons a as ih =>
    have h := EncodedSize.size_nat_value a
    rw [size_cons,List.sum_cons,List.length_cons]
    omega

/-- A conservative numeric-radix allowance independent of leaf count.
A later refinement can replace the numeric sum by encoded radix widths. -/
def choiceCursorBound (ds : List Nat) : Nat :=
  ds.sum+4*ds.length+5

private theorem choiceInvariant_size (ds : List Nat) (c : ChoiceControl)
    (h : ChoiceInvariant ds c) : size c ≤ choiceCursorBound ds := by
  rcases c with ⟨rs,bs,vs,d,l⟩
  change rs.length+bs.length = ds.length ∧ bs.length = vs.length ∧
    rs.sum+bs.sum+vs.sum+bs.length = ds.sum at h
  have hr := size_nat_list_sum rs
  have hb := size_nat_list_sum bs
  have hv := size_nat_list_sum vs
  unfold choiceCursorBound
  simp only [size_prod,size_bool]
  omega

def maskStart (n cap : Nat) : Option MaskControl := some (n,cap,[],true,true)
def maskNextOption (c : MaskControl) : Option MaskControl := cursorStart maskControlLive (maskControlNext c)
def maskPayload (c : MaskControl) : Option Mask :=
  if c.2.2.2.1 && (c.1 == 0) then some c.2.2.1.reverse else none

def choiceStart (ds : List Nat) : Option ChoiceControl := some (ds,[],[],true,true)
def choiceNextOption (c : ChoiceControl) : Option ChoiceControl := cursorStart choiceControlLive (choiceControlNext c)
def choicePayload (c : ChoiceControl) : Option (List Nat) :=
  if c.2.2.2.1 && c.1.isEmpty then some c.2.2.1.reverse else none

/-- General ordered Cartesian list used solely as an induction witness. -/
abbrev choices := @GIR.cartesianWords

theorem choice_fold {β γ : Type} (f : List β → γ → γ) (ds : List (List β))
    (pre : List β) (z : γ) :
    foldChoices f ds pre z = (choices ds).foldl (fun a d => f (pre.reverse++d) a) z :=
  foldChoices_cartesian f ds pre z

theorem mask_orbit (n cap : Nat) : ∃ xs : List MaskControl,
    xs.length = 2*maskNodeCount n cap ∧ Orbit maskNextOption (maskStart n cap) xs ∧
    xs.filterMap maskPayload = boundedWeightMasks n cap ∧
    ∀ c ∈ xs, size c ≤ size ((n,cap,[],true,true) : MaskControl)+4*xs.length := by
  let f := fun (m : Mask) (a : List Mask) => a++[m]
  have hw := mask_root f n cap []
  obtain ⟨xs,hl,ho,hv⟩ := mask_walk_orbit f hw rfl
  change Orbit maskNextOption (maskStart n cap) xs at ho
  have he : xs.foldl (maskControlUpdate f) [] = xs.filterMap maskPayload := by
    rw [← List.nil_append (xs.filterMap maskPayload),← GIR.foldl_collect_option maskPayload xs []]
    congr 1
    funext a c
    unfold maskControlUpdate maskPayload f
    split <;> rfl
  change xs.foldl (maskControlUpdate f) [] = foldMasks f n cap [] [] at hv
  rw [he,foldMasks_eq_boundedWeightMasks_foldl] at hv
  simp only [List.reverse_nil,List.nil_append,f,GIR.foldl_collect] at hv
  refine ⟨xs,hl,ho,hv,?_⟩
  apply orbit_size ho 4
  intro c c' hc
  unfold maskNextOption cursorStart at hc
  split at hc
  · cases hc
    exact maskNext_size c
  · contradiction

theorem choice_orbit (ds : List Nat) : ∃ xs : List ChoiceControl,
    xs.length = 2*choiceNodes ds ∧ Orbit choiceNextOption (choiceStart ds) xs ∧
    xs.filterMap choicePayload = choices (ds.map List.range) ∧
    ∀ c ∈ xs, size c ≤ size ((ds,[],[],true,true) : ChoiceControl)+5*xs.length := by
  let f := fun (m : List Nat) (a : List (List Nat)) => a++[m]
  have hw := choice_root f ds []
  obtain ⟨xs,hl,ho,hv⟩ := choice_walk_orbit f hw rfl
  change Orbit choiceNextOption (choiceStart ds) xs at ho
  have he : xs.foldl (choiceControlUpdate f) [] = xs.filterMap choicePayload := by
    rw [← List.nil_append (xs.filterMap choicePayload),← GIR.foldl_collect_option choicePayload xs []]
    congr 1
    funext a c
    unfold choiceControlUpdate choicePayload f
    split <;> rfl
  change xs.foldl (choiceControlUpdate f) [] = foldChoices f (ds.map List.range) [] [] at hv
  rw [he,choice_fold] at hv
  simp only [List.reverse_nil,List.nil_append,f,GIR.foldl_collect] at hv
  refine ⟨xs,hl,ho,hv,?_⟩
  apply orbit_size ho 5
  intro c c' hc
  unfold choiceNextOption cursorStart at hc
  split at hc
  · cases hc
    exact choiceNext_size c
  · contradiction

theorem mask_orbit_cursor_bound (n cap : Nat) {xs : List MaskControl}
    (ho : Orbit maskNextOption (maskStart n cap) xs) :
    ∀ c ∈ xs, size c ≤ maskCursorBound n cap := by
  have h := orbit_invariant ho (MaskInvariant n cap)
    (fun c d hd hc => by
      unfold maskNextOption cursorStart at hd
      split at hd
      · cases hd
        exact maskInvariant_next n cap c hc
      · contradiction)
    (fun c hc => by
      unfold maskStart at hc
      cases hc
      simp [MaskInvariant])
  exact fun c hc => maskInvariant_size n cap c (h c hc)

theorem choice_orbit_cursor_bound (ds : List Nat) {xs : List ChoiceControl}
    (ho : Orbit choiceNextOption (choiceStart ds) xs) :
    ∀ c ∈ xs, size c ≤ choiceCursorBound ds := by
  have h := orbit_invariant ho (ChoiceInvariant ds)
    (fun c d hd hc => by
      unfold choiceNextOption cursorStart at hd
      split at hd
      · cases hd
        exact choiceInvariant_next ds c hc
      · contradiction)
    (fun c hc => by
      unfold choiceStart at hc
      cases hc
      simp [ChoiceInvariant])
  exact fun c hc => choiceInvariant_size ds c (h c hc)

variable {α β τ γ : Type}

/-- All layers of the actual traversal use these contextual machines. -/
def masks [HasSize α] (n cap : α → Nat) (build : α → Mask → β)
    (D : Stepped β Int) : Stepped α Int :=
  PolyTContextLoop.machine (fun a => maskStart (n a) (cap a))
    (fun _ => maskNextOption) (fun a c => (maskPayload c).map (build a)) D

def advice [HasSize α] (radices : α → List Nat) (build : α → List Nat → β)
    (D : Stepped β Int) : Stepped α Int :=
  PolyTContextLoop.machine (fun a => choiceStart (radices a))
    (fun _ => choiceNextOption) (fun a c => (choicePayload c).map (build a)) D

/-- No callback on a rejected selection; the exact order and multiplicity
are inherited from the existing mask walk. -/
theorem masks_runs [HasSize α] (n cap : α → Nat) (build : α → Mask → β)
    (D : Stepped β Int) (a : α) (v : β → Int) (T S B : Nat)
    (hD : ∀ m ∈ boundedWeightMasks (n a) (cap a), D.Runs (build a m) T S (v (build a m)))
    (hB : ∀ m ∈ boundedWeightMasks (n a) (cap a), len (v (build a m)) ≤ B) :
    let J := 2*maskNodeCount (n a) (cap a)
    (masks n cap build D).Runs a (J*(T+1))
      (size a+size ((n a,cap a,[],true,true) : MaskControl)+4*J+(len (0 : Int)+J*(B+len (0 : Int)))+S+2)
      (foldMasks (fun m z => z+v (build a m)) (n a) (cap a) [] 0) := by
  obtain ⟨xs,hL,hO,hP,hX⟩ := mask_orbit (n a) (cap a)
  have hm : ∀ c ∈ xs, ∀ b, (maskPayload c).map (build a) = some b →
      ∃ m ∈ boundedWeightMasks (n a) (cap a), b = build a m := by
    intro c hc b hb
    cases he : maskPayload c with
    | none => simp [he] at hb
    | some m =>
      have h := List.mem_filterMap.mpr ⟨c,hc,he⟩
      rw [hP] at h
      exact ⟨m,h,by simpa [he] using hb.symm⟩
  have hr := PolyTContextLoop.runs (fun a => maskStart (n a) (cap a))
    (fun _ => maskNextOption) (fun a c => (maskPayload c).map (build a)) D a xs v T S
    (size ((n a,cap a,[],true,true) : MaskControl)+4*xs.length) B hO hX
    (fun c hc b hb => by obtain ⟨m,hm,rfl⟩ := hm c hc b hb; exact hD m hm)
    (fun c hc b hb => by obtain ⟨m,hm,rfl⟩ := hm c hc b hb; exact hB m hm)
  have he : (fun z c => z+((maskPayload c).map (build a)).elim 0 v) =
      (fun z c => z+(maskPayload c).elim 0 (fun m => v (build a m))) := by
    funext z c; cases maskPayload c <;> rfl
  rw [he,GIR.foldl_option_sum,hP,hL] at hr
  rw [foldMasks_eq_boundedWeightMasks_foldl]
  simp only [List.reverse_nil,List.nil_append]
  exact hr.mono le_rfl (by omega)

theorem advice_runs [HasSize α] (radices : α → List Nat) (build : α → List Nat → β)
    (D : Stepped β Int) (a : α) (v : β → Int) (T S B : Nat)
    (hD : ∀ d ∈ choices ((radices a).map List.range), D.Runs (build a d) T S (v (build a d)))
    (hB : ∀ d ∈ choices ((radices a).map List.range), len (v (build a d)) ≤ B) :
    let J := 2*choiceNodes (radices a)
    (advice radices build D).Runs a (J*(T+1))
      (size a+size ((radices a,[],[],true,true) : ChoiceControl)+5*J+(len (0 : Int)+J*(B+len (0 : Int)))+S+2)
      (foldChoices (fun d z => z+v (build a d)) ((radices a).map List.range) [] 0) := by
  obtain ⟨xs,hL,hO,hP,hX⟩ := choice_orbit (radices a)
  have hm : ∀ c ∈ xs, ∀ b, (choicePayload c).map (build a) = some b →
      ∃ d ∈ choices ((radices a).map List.range), b = build a d := by
    intro c hc b hb
    cases he : choicePayload c with
    | none => simp [he] at hb
    | some d =>
      have h := List.mem_filterMap.mpr ⟨c,hc,he⟩
      rw [hP] at h
      exact ⟨d,h,by simpa [he] using hb.symm⟩
  have hr := PolyTContextLoop.runs (fun a => choiceStart (radices a))
    (fun _ => choiceNextOption) (fun a c => (choicePayload c).map (build a)) D a xs v T S
    (size ((radices a,[],[],true,true) : ChoiceControl)+5*xs.length) B hO hX
    (fun c hc b hb => by obtain ⟨d,hm,rfl⟩ := hm c hc b hb; exact hD d hm)
    (fun c hc b hb => by obtain ⟨d,hm,rfl⟩ := hm c hc b hb; exact hB d hm)
  have he : (fun z c => z+((choicePayload c).map (build a)).elim 0 v) =
      (fun z c => z+(choicePayload c).elim 0 (fun d => v (build a d))) := by
    funext z c; cases choicePayload c <;> rfl
  rw [he,GIR.foldl_option_sum,hP,hL] at hr
  rw [choice_fold]
  simp only [List.reverse_nil,List.nil_append]
  exact hr.mono le_rfl (by omega)

theorem masks_runs_log [HasSize α] (n cap : α → Nat) (build : α → Mask → β)
    (D : Stepped β Int) (a : α) (v : β → Int) (T S B : Nat)
    (hD : ∀ m ∈ boundedWeightMasks (n a) (cap a), D.Runs (build a m) T S (v (build a m)))
    (hB : ∀ m ∈ boundedWeightMasks (n a) (cap a), len (v (build a m)) ≤ B) :
    let J := 2*maskNodeCount (n a) (cap a)
    (masks n cap build D).Runs a (J*(T+1))
      (size a+size ((n a,cap a,[],true,true) : MaskControl)+min (4*J) (maskCursorBound (n a) (cap a))+(min (len (0 : Int)+J*(B+len (0 : Int))) (3*(B+len (0 : Int)+Nat.size J+1)+5))+S+2)
      (foldMasks (fun m z => z+v (build a m)) (n a) (cap a) [] 0) := by
  obtain ⟨xs,hL,hO,hP,hX⟩ := mask_orbit (n a) (cap a)
  have hm : ∀ c ∈ xs, ∀ b, (maskPayload c).map (build a) = some b →
      ∃ m ∈ boundedWeightMasks (n a) (cap a), b = build a m := by
    intro c hc b hb
    cases he : maskPayload c with
    | none => simp [he] at hb
    | some m =>
      have h := List.mem_filterMap.mpr ⟨c,hc,he⟩
      rw [hP] at h
      exact ⟨m,h,by simpa [he] using hb.symm⟩
  have hX' : ∀ c ∈ xs, size c ≤ size ((n a,cap a,[],true,true) : MaskControl)+
      min (4*xs.length) (maskCursorBound (n a) (cap a)) := by
    intro c hc
    have h1 := hX c hc
    have h2 := mask_orbit_cursor_bound (n a) (cap a) hO c hc
    by_cases hle : 4*xs.length ≤ maskCursorBound (n a) (cap a)
    · rw [min_eq_left hle]; exact h1
    · rw [min_eq_right (by omega)]; omega
  have hr := PolyTContextLoop.runs_with_log_sum (fun a => maskStart (n a) (cap a))
    (fun _ => maskNextOption) (fun a c => (maskPayload c).map (build a)) D a xs v T S
    (size ((n a,cap a,[],true,true) : MaskControl)+min (4*xs.length) (maskCursorBound (n a) (cap a))) B hO hX'
    (fun c hc b hb => by obtain ⟨m,hm,rfl⟩ := hm c hc b hb; exact hD m hm)
    (fun c hc b hb => by obtain ⟨m,hm,rfl⟩ := hm c hc b hb; exact hB m hm)
  have he : (fun z c => z+((maskPayload c).map (build a)).elim 0 v) =
      (fun z c => z+(maskPayload c).elim 0 (fun m => v (build a m))) := by
    funext z c; cases maskPayload c <;> rfl
  rw [he,GIR.foldl_option_sum,hP,hL] at hr
  rw [foldMasks_eq_boundedWeightMasks_foldl]
  simp only [List.reverse_nil,List.nil_append]
  exact hr.mono le_rfl (by omega)

theorem advice_runs_log [HasSize α] (radices : α → List Nat) (build : α → List Nat → β)
    (D : Stepped β Int) (a : α) (v : β → Int) (T S B : Nat)
    (hD : ∀ d ∈ choices ((radices a).map List.range), D.Runs (build a d) T S (v (build a d)))
    (hB : ∀ d ∈ choices ((radices a).map List.range), len (v (build a d)) ≤ B) :
    let J := 2*choiceNodes (radices a)
    (advice radices build D).Runs a (J*(T+1))
      (size a+size ((radices a,[],[],true,true) : ChoiceControl)+min (5*J) (choiceCursorBound (radices a))+(min (len (0 : Int)+J*(B+len (0 : Int))) (3*(B+len (0 : Int)+Nat.size J+1)+5))+S+2)
      (foldChoices (fun d z => z+v (build a d)) ((radices a).map List.range) [] 0) := by
  obtain ⟨xs,hL,hO,hP,hX⟩ := choice_orbit (radices a)
  have hm : ∀ c ∈ xs, ∀ b, (choicePayload c).map (build a) = some b →
      ∃ d ∈ choices ((radices a).map List.range), b = build a d := by
    intro c hc b hb
    cases he : choicePayload c with
    | none => simp [he] at hb
    | some d =>
      have h := List.mem_filterMap.mpr ⟨c,hc,he⟩
      rw [hP] at h
      exact ⟨d,h,by simpa [he] using hb.symm⟩
  have hX' : ∀ c ∈ xs, size c ≤ size ((radices a,[],[],true,true) : ChoiceControl)+
      min (5*xs.length) (choiceCursorBound (radices a)) := by
    intro c hc
    have h1 := hX c hc
    have h2 := choice_orbit_cursor_bound (radices a) hO c hc
    by_cases hle : 5*xs.length ≤ choiceCursorBound (radices a)
    · rw [min_eq_left hle]; exact h1
    · rw [min_eq_right (by omega)]; omega
  have hr := PolyTContextLoop.runs_with_log_sum (fun a => choiceStart (radices a))
    (fun _ => choiceNextOption) (fun a c => (choicePayload c).map (build a)) D a xs v T S
    (size ((radices a,[],[],true,true) : ChoiceControl)+min (5*xs.length) (choiceCursorBound (radices a))) B hO hX'
    (fun c hc b hb => by obtain ⟨d,hm,rfl⟩ := hm c hc b hb; exact hD d hm)
    (fun c hc b hb => by obtain ⟨d,hm,rfl⟩ := hm c hc b hb; exact hB d hm)
  have he : (fun z c => z+((choicePayload c).map (build a)).elim 0 v) =
      (fun z c => z+(choicePayload c).elim 0 (fun d => v (build a d))) := by
    funext z c; cases choicePayload c <;> rfl
  rw [he,GIR.foldl_option_sum,hP,hL] at hr
  rw [choice_fold]
  simp only [List.reverse_nil,List.nil_append]
  exact hr.mono le_rfl (by omega)

#print axioms mask_orbit_cursor_bound
#print axioms choice_orbit_cursor_bound
#print axioms mask_orbit
#print axioms choice_orbit
#print axioms masks_runs
#print axioms advice_runs
#print axioms masks_runs_log
#print axioms advice_runs_log
end GIR.Complexity.PolyTTraversal
