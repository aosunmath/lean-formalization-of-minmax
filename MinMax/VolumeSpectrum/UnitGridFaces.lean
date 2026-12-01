import MinMax.VolumeSpectrum.ParameterCube
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Faces of the unit cubical grid

A grid face is specified by its integer lower vertex and the coordinates
along which it extends. Its intrinsic boundary consists of its coordinate
faces, and intersections of distinct faces of equal dimension are contained
in their intrinsic boundaries.
-/

namespace MinMax

open Metric Set

/-- A face of the axis-aligned unit cubical grid. -/
@[ext] structure UnitGridFace (ι : Type*) where
  lower : ι → ℤ
  active : Finset ι

namespace UnitGridFace

variable {ι : Type*} [DecidableEq ι] (f : UnitGridFace ι)

/-- Geometric realization of a grid face in real coordinates. -/
def carrier : Set (ι → ℝ) :=
  {x | ∀ i, (f.lower i : ℝ) ≤ x i ∧
    x i ≤ (f.lower i : ℝ) + (if i ∈ f.active then 1 else 0)}

/-- The boundary in the affine span of the face. -/
def boundary : Set (ι → ℝ) :=
  {x ∈ f.carrier | ∃ i ∈ f.active, x i = (f.lower i : ℝ) ∨ x i = (f.lower i : ℝ) + 1}

theorem boundary_subset_carrier : f.boundary ⊆ f.carrier :=
  fun _ h => h.1

theorem isClosed_carrier : IsClosed f.carrier := by
  have hEqual : f.carrier = ⋂ i, {x : ι → ℝ | (f.lower i : ℝ) ≤ x i} ∩
      {x | x i ≤ (f.lower i : ℝ) + (if i ∈ f.active then 1 else 0)} := by
    ext x
    simp [carrier]
  rw [hEqual]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)

theorem isCompact_carrier : IsCompact f.carrier := by
  have h : f.carrier = pi univ (fun i => Icc (f.lower i : ℝ)
      ((f.lower i : ℝ) + (if i ∈ f.active then 1 else 0))) := by
    ext x
    simp [carrier, forall_and, Pi.le_def]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem lower_mem_carrier : (fun i => (f.lower i : ℝ)) ∈ f.carrier := by
  intro i
  refine ⟨le_rfl, le_add_of_nonneg_right ?_⟩
  split <;> norm_num

/-- After division by a positive scale, every point of a face lies
within one mesh unit of its lower vertex in the sup metric. -/
theorem dist_div_lower_le [Fintype ι] {s : ℝ} (hs : 0 < s)
    {x : ι → ℝ} (hx : x ∈ f.carrier) :
    dist (fun i => x i / s) (fun i => (f.lower i : ℝ) / s) ≤ 1 / s := by
  apply (dist_pi_le_iff (div_nonneg zero_le_one hs.le)).mpr
  intro i
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  have hi := hx i
  rw [abs_of_nonneg (sub_nonneg.mpr hi.1)]
  have hUpper : x i ≤ (f.lower i : ℝ) + 1 :=
    hi.2.trans (by split <;> linarith)
  linarith

theorem coordinate_eq_of_not_active {x : ι → ℝ} (hx : x ∈ f.carrier)
    {i : ι} (hi : i ∉ f.active) : x i = (f.lower i : ℝ) := by
  have h := hx i
  rw [ite_eq_right hi, add_zero] at h
  exact le_antisymm h.2 h.1

/-- Fix one varying coordinate at its lower or upper endpoint. -/
def fixCoordinate (i : ι) (upper : Bool) : UnitGridFace ι :=
  ⟨fun j => f.lower j + if j = i ∧ upper = true then 1 else 0, f.active.erase i⟩

theorem mem_carrier_fixCoordinate_iff {i : ι} (hi : i ∈ f.active) (upper : Bool)
    {x : ι → ℝ} :
    x ∈ (f.fixCoordinate i upper).carrier ↔
      x ∈ f.carrier ∧ x i = (f.lower i : ℝ) + (if upper then 1 else 0) := by
  have hSame (j : ι) (hji : j ≠ i) :
      (f.fixCoordinate i upper).lower j = f.lower j ∧
      (j ∈ (f.fixCoordinate i upper).active ↔ j ∈ f.active) := by simp [fixCoordinate, hji]
  have hSign :
      ((f.fixCoordinate i upper).lower i : ℝ) = (f.lower i : ℝ) + (if upper then 1 else 0) := by
    cases upper <;> simp [fixCoordinate]
  constructor
  · intro h
    have hEq := (f.fixCoordinate i upper).coordinate_eq_of_not_active h
      (i := i) (by simp [fixCoordinate])
    rw [hSign] at hEq
    refine ⟨fun j => ?_, hEq⟩
    by_cases hj : j = i
    · subst j
      rw [hEq, ite_eq_left hi]
      cases upper <;> simp
    · simpa only [(hSame j hj).1, (hSame j hj).2] using h j
  · rintro ⟨h, hEq⟩ j
    by_cases hj : j = i
    · subst j
      have hInactive : i ∉ (f.fixCoordinate i upper).active := by simp [fixCoordinate]
      rw [hSign, ite_eq_right hInactive, hEq, add_zero]
      exact ⟨le_rfl, le_rfl⟩
    · simpa only [(hSame j hj).1, (hSame j hj).2] using h j

/-- The intrinsic boundary is the union of the coordinate faces. -/
theorem boundary_eq_iUnion_fixCoordinate :
    f.boundary = ⋃ i ∈ f.active, ⋃ upper : Bool, (f.fixCoordinate i upper).carrier := by
  ext x
  simp only [boundary, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hx, i, hi, hLow | hHigh⟩
    · exact ⟨i, hi, false, (f.mem_carrier_fixCoordinate_iff hi false).mpr ⟨hx, by simpa using hLow⟩⟩
    · exact ⟨i, hi, true, (f.mem_carrier_fixCoordinate_iff hi true).mpr ⟨hx, by simpa using hHigh⟩⟩
  · rintro ⟨i, hi, upper, hx⟩
    obtain ⟨h, ht⟩ := (f.mem_carrier_fixCoordinate_iff hi upper).mp hx
    refine ⟨h, i, hi, ?_⟩
    cases upper
    · exact Or.inl (by simpa using ht)
    · exact Or.inr (by simpa using ht)

/-- A distinct face of no larger dimension meets this face only along
its intrinsic boundary. -/
theorem inter_carrier_subset_boundary_of_card_le {g : UnitGridFace ι}
    (hne : f ≠ g) (hDim : g.active.card ≤ f.active.card) :
    f.carrier ∩ g.carrier ⊆ f.boundary := by
  classical
  rintro x ⟨hf, hg⟩
  by_contra h
  have hStrict (i : ι) (hi : i ∈ f.active) :
      (f.lower i : ℝ) < x i ∧ x i < (f.lower i : ℝ) + 1 := by
    have hn : x i ≠ (f.lower i : ℝ) ∧ x i ≠ (f.lower i : ℝ) + 1 :=
      not_or.mp (fun he => h ⟨hf, i, hi, he⟩)
    have he := hf i
    rw [ite_eq_left hi] at he
    exact ⟨lt_of_le_of_ne he.1 (Ne.symm hn.1), lt_of_le_of_ne he.2 hn.2⟩
  have hCoord (i : ι) (hi : i ∈ f.active) : i ∈ g.active ∧ f.lower i = g.lower i := by
    have h₁ := hStrict i hi
    have h₂ := hg i
    have hBound : x i ≤ (g.lower i : ℝ) + 1 := h₂.2.trans (by split <;> linarith)
    have hLeft : (f.lower i : ℝ) < (g.lower i : ℝ) + 1 := h₁.1.trans_le hBound
    have hRight : (g.lower i : ℝ) < (f.lower i : ℝ) + 1 := h₂.1.trans_lt h₁.2
    have hLeft' : f.lower i < g.lower i + 1 := by exact_mod_cast hLeft
    have hRight' : g.lower i < f.lower i + 1 := by exact_mod_cast hRight
    have hEq : f.lower i = g.lower i := by omega
    refine ⟨?_, hEq⟩
    by_contra hn
    rw [g.coordinate_eq_of_not_active hg hn, ← hEq] at h₁
    exact (lt_irrefl _ h₁.1)
  have hActive : f.active = g.active :=
    Finset.eq_of_subset_of_card_le (fun i hi => (hCoord i hi).1) hDim
  apply hne
  refine UnitGridFace.ext (funext fun i => ?_) hActive
  by_cases hi : i ∈ f.active
  · exact (hCoord i hi).2
  · have hj : i ∉ g.active := hActive ▸ hi
    have he := (f.coordinate_eq_of_not_active hf hi).symm.trans (g.coordinate_eq_of_not_active hg hj)
    exact_mod_cast he

/-- The coordinate chart of a face, with the free coordinates
parametrized by the centered unit cube. -/
noncomputable def chart : closedBall (0 : f.active → ℝ) 1 ≃ₜ f.carrier := by
  let e (t : f.active → ℝ) (i : ι) : ℝ :=
    if h : i ∈ f.active then (f.lower i : ℝ) + (t ⟨i, h⟩ + 1) / 2 else f.lower i
  let d (x : ι → ℝ) (i : f.active) : ℝ := 2 * (x i - (f.lower i : ℝ)) - 1
  have hE (t : closedBall (0 : f.active → ℝ) 1) : e t.val ∈ f.carrier := by
    have ht := (Set.ext_iff.mp (closedBall_pi_real_zero_one f.active) t.val).mp t.property
    intro i
    by_cases h : i ∈ f.active
    · have h' : t.val ⟨i, h⟩ ∈ Icc (-1 : ℝ) 1 := ht ⟨i, h⟩
      rw [ite_eq_left h]
      simp only [e, dite_eq_left h]
      exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    · simp [e, h]
  have hD (x : f.carrier) : d x.val ∈ closedBall (0 : f.active → ℝ) 1 := by
    rw [closedBall_pi_real_zero_one]
    intro i
    have hx := x.property i
    rw [ite_eq_left i.property] at hx
    exact ⟨by dsimp [d]; linarith [hx.1], by dsimp [d]; linarith [hx.2]⟩
  refine
    { toFun := fun t => ⟨e t.val, hE t⟩
      invFun := fun x => ⟨d x.val, hD x⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro t
    apply Subtype.ext
    funext i
    simp only [d, e, dite_eq_left i.property]
    ring
  · intro x
    apply Subtype.ext
    funext i
    by_cases h : i ∈ f.active
    · simp only [d, e, dite_eq_left h]
      ring
    · simpa only [e, dite_eq_right h] using (f.coordinate_eq_of_not_active x.property h).symm
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases h : i ∈ f.active
    · simp only [e, dite_eq_left h, div_eq_mul_inv]
      have hc : Continuous (fun t : closedBall (0 : f.active → ℝ) 1 => t.val ⟨i, h⟩) :=
        (continuous_apply (⟨i, h⟩ : f.active)).comp continuous_subtype_val
      exact continuous_const.add ((hc.add continuous_const).mul continuous_const)
    · simpa only [e, dite_eq_right h] using continuous_const
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_const.mul (((continuous_apply (i : ι)).comp continuous_subtype_val).sub
      continuous_const)).sub continuous_const

/-- The unit sphere corresponds to the intrinsic boundary under the
face chart. -/
theorem chart_mem_boundary_iff (t : closedBall (0 : f.active → ℝ) 1) :
    (f.chart t).val ∈ f.boundary ↔ t.val ∈ sphere (0 : f.active → ℝ) 1 := by
  rw [sphere_pi_real_zero_one]
  have ht := (Set.ext_iff.mp (closedBall_pi_real_zero_one f.active) t.val).mp t.property
  have hCoord (i : ι) (hi : i ∈ f.active) :
      (f.chart t).val i = (f.lower i : ℝ) + (t.val ⟨i, hi⟩ + 1) / 2 := by
    simp [chart, hi]
  constructor
  · rintro ⟨_, i, hi, hLow | hHigh⟩
    · rw [hCoord i hi] at hLow
      exact ⟨ht, ⟨i, hi⟩, Or.inl (by linarith)⟩
    · rw [hCoord i hi] at hHigh
      exact ⟨ht, ⟨i, hi⟩, Or.inr (by linarith)⟩
  · rintro ⟨_, i, hLow | hHigh⟩
    · refine ⟨(f.chart t).property, i.val, i.property, Or.inl ?_⟩
      rw [hCoord i.val i.property, hLow]
      ring
    · refine ⟨(f.chart t).property, i.val, i.property, Or.inr ?_⟩
      rw [hCoord i.val i.property, hHigh]
      ring

end UnitGridFace

end MinMax
