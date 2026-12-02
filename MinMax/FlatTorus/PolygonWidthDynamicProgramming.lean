import MinMax.FlatTorus.RigiditySpectrumRecovery
import Mathlib.Data.List.Sort

/-! # Dynamic programming for the lattice-zonotope width problem -/

namespace MinMax.FlatTorus.DirectionFamily

open PrimitiveDirection
open Set
open scoped ENNReal

/-- The signed determinant of two canonically oriented lattice directions. -/
def signedDet (e f : PrimitiveDirection) : ℤ :=
  e.horizontal * (f.vertical : ℤ) - f.horizontal * (e.vertical : ℤ)

/-- The comparison used to sort directions through the upper half-plane. -/
def angleLE (e f : PrimitiveDirection) : Prop := 0 ≤ signedDet e f

instance (e f : PrimitiveDirection) : Decidable (angleLE e f) :=
  inferInstanceAs (Decidable (0 ≤ signedDet e f))

theorem angleLE_refl (e : PrimitiveDirection) : angleLE e e := by
  simp [angleLE, signedDet]

theorem angleLE_total (e f : PrimitiveDirection) : angleLE e f ∨ angleLE f e := by
  unfold angleLE signedDet
  omega

theorem angleLE_trans {e f g : PrimitiveDirection} (he : angleLE e f) (hf : angleLE f g) : angleLE e g := by
  by_cases hz : f.vertical = 0
  · have h : f = unitHorizontal := eq_unitHorizontal_of_vertical_eq_zero f hz
    have he0 : e.vertical = 0 := by
      rw [h] at he
      simpa [angleLE, signedDet, unitHorizontal] using he
    rw [eq_unitHorizontal_of_vertical_eq_zero e he0]
    simp [angleLE, signedDet, unitHorizontal]
  · have hPos : (0 : ℤ) < f.vertical := by exact_mod_cast Nat.pos_of_ne_zero hz
    have he' : 0 ≤ signedDet e f := he
    have hf' : 0 ≤ signedDet f g := hf
    have h : (f.vertical : ℤ) * signedDet e g =
        (g.vertical : ℤ) * signedDet e f + (e.vertical : ℤ) * signedDet f g := by
      unfold signedDet
      ring
    apply nonneg_of_mul_nonneg_left _ hPos
    rw [mul_comm, h]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) he') (mul_nonneg (Int.natCast_nonneg _) hf')

private theorem cast_sum_detAbs_eq_of_angleLE (e : PrimitiveDirection) (r : List PrimitiveDirection)
    (h : ∀ f ∈ r, angleLE e f) :
    (((r.map e.detAbs).sum : ℕ) : ℤ) =
      e.horizontal * (height r : ℤ) - horizontalSum r * (e.vertical : ℤ) := by
  induction r with
  | nil => simp [horizontalSum]
  | cons f r ih =>
    have hf : 0 ≤ signedDet e f := h f (List.mem_cons_self)
    have hDet : (e.detAbs f : ℤ) = signedDet e f := by
      change (Int.natAbs (signedDet e f) : ℤ) = _
      omega
    have hTail := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, height_cons, horizontalSum] at *
    rw [hDet, hTail]
    unfold signedDet
    ring

/-- Adding a direction before all previous directions raises the index by
one plus its determinant against their cumulative displacement. -/
theorem pointIndex_cons_of_angleLE (e : PrimitiveDirection) (r : List PrimitiveDirection)
    (h : ∀ f ∈ r, angleLE e f) :
    pointIndex (e :: r) = pointIndex r + 1 +
      (e.horizontal * (height r : ℤ) - horizontalSum r * (e.vertical : ℤ)).toNat := by
  have hDet := congrArg Int.toNat (cast_sum_detAbs_eq_of_angleLE e r h)
  change (r.map e.detAbs).sum = _ at hDet
  simp only [pointIndex, List.length_cons, determinantSum, hDet]
  omega

/-- The finite table records both displacement coordinates and the index
clipped at the largest width being computed. -/
@[ext] structure WidthDPState where
  horizontal : ℤ
  vertical : ℕ
  index : ℕ

def widthDPState (limit : ℕ) (r : List PrimitiveDirection) : WidthDPState :=
  ⟨horizontalSum r, height r, min limit (pointIndex r)⟩

def WidthDPState.prepend (limit : ℕ) (e : PrimitiveDirection) (s : WidthDPState) : WidthDPState :=
  ⟨e.horizontal + s.horizontal, e.vertical + s.vertical,
    min limit (s.index + 1 + (e.horizontal * (s.vertical : ℤ) - s.horizontal * (e.vertical : ℤ)).toNat)⟩

/-- The transition depends only on the current state and the next direction. -/
theorem widthDPState_cons_of_angleLE (limit : ℕ) (e : PrimitiveDirection) (r : List PrimitiveDirection)
    (h : ∀ f ∈ r, angleLE e f) :
    widthDPState limit (e :: r) = (widthDPState limit r).prepend limit e := by
  apply WidthDPState.ext <;> try rfl
  dsimp only [widthDPState, WidthDPState.prepend]
  rw [pointIndex_cons_of_angleLE e r h]
  omega

/-- The length objective is incremented by the length of the new direction. -/
theorem cost_cons (A x : ℝ) (e : PrimitiveDirection) (r : List PrimitiveDirection) :
    cost A x (e :: r) = reducedLatticeVectorLength A x e.horizontal e.vertical + cost A x r := rfl

/-- The cumulative displacement strictly increases in lexicographic order
on `(vertical, horizontal)` at every transition. -/
theorem widthDPState_prepend_coordinate_lt (limit : ℕ) (e : PrimitiveDirection) (s : WidthDPState) :
    s.vertical < (s.prepend limit e).vertical ∨
      s.vertical = (s.prepend limit e).vertical ∧ s.horizontal < (s.prepend limit e).horizontal := by
  by_cases h : e.vertical = 0
  · rw [eq_unitHorizontal_of_vertical_eq_zero e h]
    simp [WidthDPState.prepend, unitHorizontal, add_comm]
  · exact Or.inl (by change s.vertical < e.vertical + s.vertical; omega)

/-- Candidate directions sorted by their signed determinant comparison. -/
def sortWidthDirections (r : List PrimitiveDirection) : List PrimitiveDirection :=
  r.mergeSort fun e f => decide (angleLE e f)

theorem sortWidthDirections_perm (r : List PrimitiveDirection) : (sortWidthDirections r).Perm r :=
  List.mergeSort_perm _ _

theorem pairwise_sortWidthDirections (r : List PrimitiveDirection) :
    (sortWidthDirections r).Pairwise angleLE := by
  simpa only [sortWidthDirections, decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun e f => decide (angleLE e f))
      (fun e f g h₁ h₂ => by simpa using angleLE_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂))
      (fun e f => by simpa using angleLE_total e f) r

/-- A table entry is reached by skipping directions or by adding another
copy of the current direction inside the allowed state window. -/
inductive WidthDPSelection (limit : ℕ) (window : WidthDPState → Prop) :
    List PrimitiveDirection → List PrimitiveDirection → Prop
  | nil : window (widthDPState limit []) → WidthDPSelection limit window [] []
  | skip {e ds r} : WidthDPSelection limit window ds r → WidthDPSelection limit window (e :: ds) r
  | take {e ds r} : WidthDPSelection limit window (e :: ds) r → window (widthDPState limit (e :: r)) →
      WidthDPSelection limit window (e :: ds) (e :: r)

theorem WidthDPSelection.mem_directions {limit : ℕ} {window : WidthDPState → Prop}
    {ds r : List PrimitiveDirection} (h : WidthDPSelection limit window ds r) : r ⊆ ds := by
  induction h with
  | nil => exact List.Subset.refl _
  | @skip e ds r _ ih => exact fun _ hf => List.mem_cons_of_mem e (ih hf)
  | @take e ds r _ _ ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact List.mem_cons_self
    · exact ih hf

theorem WidthDPSelection.mem_window {limit : ℕ} {window : WidthDPState → Prop}
    {ds r : List PrimitiveDirection} (h : WidthDPSelection limit window ds r) :
    window (widthDPState limit r) := by
  induction h with
  | nil h => exact h
  | skip _ ih => exact ih
  | take _ h _ => exact h

private theorem WidthDPSelection.angleLE_head {limit : ℕ} {window : WidthDPState → Prop}
    {e : PrimitiveDirection} {ds r : List PrimitiveDirection} (h : WidthDPSelection limit window (e :: ds) r)
    (hD : (e :: ds).Pairwise angleLE) : ∀ f ∈ r, angleLE e f := by
  intro f hf
  rcases List.mem_cons.mp (h.mem_directions hf) with rfl | hm
  · exact angleLE_refl _
  · exact (List.pairwise_cons.mp hD).1 f hm

/-- The best length cost for one state. Infinity records an unreachable entry. -/
noncomputable def widthDPValue (A x : ℝ) (limit : ℕ) (window : WidthDPState → Prop)
    (ds : List PrimitiveDirection) (s : WidthDPState) : ℝ≥0∞ :=
  sInf {v | ∃ r : List PrimitiveDirection,
    WidthDPSelection limit window ds r ∧ widthDPState limit r = s ∧ v = ENNReal.ofReal (cost A x r)}

theorem widthDPValue_eq_top_of_not_mem_window (A x : ℝ) (limit : ℕ) (window : WidthDPState → Prop)
    (ds : List PrimitiveDirection) (s : WidthDPState) (hs : ¬ window s) :
    widthDPValue A x limit window ds s = ∞ := by
  apply top_unique
  apply le_sInf
  rintro _ ⟨r, hr, rfl, _⟩
  exact (hs hr.mem_window).elim

open Classical in
/-- Before any direction is available only the zero state has finite cost. -/
theorem widthDPValue_nil (A x : ℝ) (limit : ℕ) (window : WidthDPState → Prop)
    (s : WidthDPState) (hWin : window (widthDPState limit [])) :
    widthDPValue A x limit window [] s = if s = widthDPState limit [] then 0 else ∞ := by
  split
  · rename_i h
    subst s
    exact le_antisymm (sInf_le ⟨[], .nil hWin, rfl, by simp [cost]⟩) bot_le
  · rename_i h
    apply top_unique
    apply le_sInf
    rintro _ ⟨r, hr, hS, _⟩
    cases hr
    exact (h hS.symm).elim

private theorem ofReal_cost_cons (A x : ℝ) (e : PrimitiveDirection) (r : List PrimitiveDirection) :
    ENNReal.ofReal (cost A x (e :: r)) =
      ENNReal.ofReal (reducedLatticeVectorLength A x e.horizontal e.vertical) + ENNReal.ofReal (cost A x r) := by
  rw [cost_cons, ENNReal.ofReal_add _ (cost_nonneg A x r)]
  change 0 ≤ Real.sqrt _
  positivity

/-- The dynamic-programming recurrence. The two terms skip the direction
or take one copy from an earlier displacement in the current table. -/
theorem widthDPValue_cons (A x : ℝ) (limit : ℕ) (window : WidthDPState → Prop)
    (e : PrimitiveDirection) (ds : List PrimitiveDirection) (hD : (e :: ds).Pairwise angleLE)
    (s : WidthDPState) (hs : window s) :
    widthDPValue A x limit window (e :: ds) s =
      min (widthDPValue A x limit window ds s)
        (⨅ t : {t : WidthDPState // t.prepend limit e = s},
          ENNReal.ofReal (reducedLatticeVectorLength A x e.horizontal e.vertical) +
            widthDPValue A x limit window (e :: ds) t.val) := by
  let c := ENNReal.ofReal (reducedLatticeVectorLength A x e.horizontal e.vertical)
  apply le_antisymm
  · apply le_min
    · apply le_sInf
      rintro _ ⟨r, hr, hS, rfl⟩
      exact sInf_le ⟨r, hr.skip, hS, rfl⟩
    · apply le_iInf
      rintro ⟨t, ht⟩
      change _ ≤ c + sInf {v | ∃ r : List PrimitiveDirection, WidthDPSelection limit window (e :: ds) r ∧
        widthDPState limit r = t ∧ v = ENNReal.ofReal (cost A x r)}
      rw [ENNReal.add_sInf]
      refine le_iInf₂ fun v hv => ?_
      obtain ⟨r, hr, hS, rfl⟩ := hv
      have hNew := (widthDPState_cons_of_angleLE limit e r (hr.angleLE_head hD)).trans (by rw [hS, ht])
      have hWindow : window (widthDPState limit (e :: r)) := by rwa [hNew]
      rw [← ofReal_cost_cons A x e r]
      exact sInf_le ⟨e :: r, hr.take hWindow, hNew, rfl⟩
  · apply le_sInf
    rintro _ ⟨r, hr, hS, rfl⟩
    cases hr with
    | skip h => exact (min_le_left _ _).trans (sInf_le ⟨r, h, hS, rfl⟩)
    | @take _ _ t h _ =>
      let u : {t : WidthDPState // t.prepend limit e = s} :=
        ⟨widthDPState limit t, (widthDPState_cons_of_angleLE limit e t (h.angleLE_head hD)).symm.trans hS⟩
      have hLower : widthDPValue A x limit window (e :: ds) u.val ≤ ENNReal.ofReal (cost A x t) :=
        sInf_le ⟨t, h, rfl, rfl⟩
      calc
        _ ≤ c + widthDPValue A x limit window (e :: ds) u.val :=
          (min_le_right _ _).trans (iInf_le _ u)
        _ ≤ c + ENNReal.ofReal (cost A x t) := add_le_add le_rfl hLower
        _ = _ := (ofReal_cost_cons A x e t).symm

/-- With no state restriction, every finite family drawn from the direction
list can be selected after reordering its occurrences. -/
theorem exists_widthDPSelection_perm (limit : ℕ) (ds r : List PrimitiveDirection) (h : r ⊆ ds) :
    ∃ t, r.Perm t ∧ WidthDPSelection limit (fun _ => True) ds t := by
  classical
  induction ds generalizing r with
  | nil =>
    have hr : r = [] := by
      cases r with
      | nil => rfl
      | cons e es => exact (List.not_mem_nil (h List.mem_cons_self)).elim
    subst r
    exact ⟨[], List.Perm.nil, .nil trivial⟩
  | cons e ds ih =>
    let p (v : PrimitiveDirection) : Bool := decide (v = e)
    let u := r.filter p
    let v := r.filter (fun w => !p w)
    have hU : u = List.replicate u.length e := by
      apply List.eq_replicate_length.mpr
      intro w hw
      simpa [p] using (List.mem_filter.mp hw).2
    have hV : v ⊆ ds := by
      intro w hw
      obtain ⟨hR, hNe⟩ := List.mem_filter.mp hw
      rcases List.mem_cons.mp (h hR) with rfl | hDs
      · simp [p] at hNe
      · exact hDs
    obtain ⟨s, hs, hsD⟩ := ih v hV
    have hSel (k : ℕ) : WidthDPSelection limit (fun _ => True) (e :: ds) (List.replicate k e ++ s) := by
      induction k with
      | zero => exact hsD.skip
      | succ k ih => exact ih.take trivial
    have hPerm := (List.filter_append_perm p r).symm
    change r.Perm (u ++ v) at hPerm
    rw [hU] at hPerm
    exact ⟨_, hPerm.trans (hs.append_left _), hSel u.length⟩

/-- A window that contains every state below the length budget retains
each selected family within that budget. -/
theorem WidthDPSelection.restrict_window {limit : ℕ} {ds r : List PrimitiveDirection}
    (h : WidthDPSelection limit (fun _ => True) ds r) (A x M : ℝ) (window : WidthDPState → Prop)
    (hWindow : ∀ t, cost A x t ≤ M → window (widthDPState limit t)) (hCost : cost A x r ≤ M) :
      WidthDPSelection limit window ds r := by
  induction h with
  | nil => exact .nil (hWindow [] hCost)
  | skip _ ih => exact (ih hCost).skip
  | @take e _ t _ _ ih =>
    have hTail : cost A x t ≤ M := by
      have hLen : 0 ≤ reducedLatticeVectorLength A x e.horizontal e.vertical := shearLength_nonneg _ _
      rw [cost_cons] at hCost
      exact (le_add_of_nonneg_left hLen).trans hCost
    exact (ih hTail).take (hWindow _ hCost)

/-- Read the requested width from admissible states whose clipped index
meets the lattice-point threshold. -/
noncomputable def widthDPResult (A x : ℝ) (limit : ℕ) (window : WidthDPState → Prop)
    (ds : List PrimitiveDirection) (p : ℕ) : ℝ≥0∞ :=
  ⨅ s : {s : WidthDPState // Even s.horizontal ∧ Even s.vertical ∧ p ≤ s.index},
    widthDPValue A x limit window ds s.val

/-- If the candidate directions and state window contain an optimal
family and its smaller-cost states, the table gives the exact polygon width. -/
theorem widthDPResult_eq_of_optimalFamily (A x M : ℝ) (limit p : ℕ) (hp : p ≤ limit)
    (window : WidthDPState → Prop) (ds : List PrimitiveDirection)
    (hWindow : ∀ t, cost A x t ≤ M → window (widthDPState limit t))
    (hDirections : ∀ t, cost A x t ≤ M → t ⊆ ds)
    (hOpt : ∃ r : List PrimitiveDirection, Admissible r ∧ p ≤ pointIndex r ∧
      cost A x r = width A x p ∧ cost A x r ≤ M) :
    widthDPResult A x limit window ds p = ENNReal.ofReal (width A x p) := by
  apply le_antisymm
  · obtain ⟨r, hr, hi, hc, hM⟩ := hOpt
    obtain ⟨t, ht, htSel⟩ := exists_widthDPSelection_perm limit ds r (hDirections r hM)
    let s := widthDPState limit t
    have hAd : Even s.horizontal ∧ Even s.vertical ∧ p ≤ s.index := by
      change Even (horizontalSum t) ∧ Even (height t) ∧ p ≤ min limit (pointIndex t)
      rw [← horizontalSum_perm ht, ← height_perm ht, ← pointIndex_perm ht]
      exact ⟨hr.1, hr.2, le_min hp hi⟩
    have htCost : cost A x t ≤ M := (cost_perm A x ht).symm.trans_le hM
    let q : {s : WidthDPState // Even s.horizontal ∧ Even s.vertical ∧ p ≤ s.index} := ⟨s, hAd⟩
    calc
      _ ≤ widthDPValue A x limit window ds s := iInf_le _ q
      _ ≤ ENNReal.ofReal (cost A x t) := sInf_le ⟨t, htSel.restrict_window A x M window hWindow htCost, rfl, rfl⟩
      _ = _ := congrArg ENNReal.ofReal ((cost_perm A x ht).symm.trans hc)
  · apply le_iInf
    intro s
    apply le_sInf
    rintro _ ⟨t, _, ht, rfl⟩
    have hAd := s.property
    rw [← ht] at hAd
    exact ENNReal.ofReal_le_ofReal (width_le_cost ⟨hAd.1, hAd.2.1⟩ (hAd.2.2.trans (min_le_right _ _)))

end MinMax.FlatTorus.DirectionFamily
