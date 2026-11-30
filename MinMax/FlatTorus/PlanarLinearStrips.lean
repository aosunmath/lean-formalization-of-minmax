import MinMax.FlatTorus.PlanarBoundaryMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Area of a narrow planar strip inside a bounded set

A linear coordinate change sends the strip to a rectangle of width
proportional to its thickness. The determinant gives a bound uniform
in the position and width of the strip.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set
open scoped ENNReal

private theorem volume_planar_coordinate_box (a b R : ℝ) :
    (volume : Measure Plane) {p | p 0 ∈ Icc a b ∧ p 1 ∈ Icc (-R) R} =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (R - -R) := by
  let e : (ℝ × ℝ) ≃ᵐ Plane :=
    (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he : MeasurePreserving e (volume : Measure (ℝ × ℝ)) volume :=
    (PiLp.volume_preserving_toLp (ι := Fin 2)).comp (volume_preserving_piFinTwo (fun _ => ℝ)).symm
  let S : Set Plane := {p | p 0 ∈ Icc a b ∧ p 1 ∈ Icc (-R) R}
  have hS : MeasurableSet S :=
    (measurableSet_Icc.preimage (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Plane →L[ℝ] ℝ).continuous.measurable).inter
      (measurableSet_Icc.preimage (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Plane →L[ℝ] ℝ).continuous.measurable)
  rw [← he.measure_preimage hS.nullMeasurableSet]
  change (volume : Measure (ℝ × ℝ)) (Icc a b ×ˢ Icc (-R) R) = _
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

private theorem sum_coordinateVectors (p : Plane) :
    p 0 • coordinateVector 0 + p 1 • coordinateVector 1 = p := by
  ext i
  fin_cases i <;> simp [coordinateVector, PiLp.add_apply, PiLp.smul_apply]

/-- For a nonzero functional, the area within distance `t` in the functional
coordinate and inside a fixed ball is at most a constant times `t`. -/
theorem exists_volume_planar_linearStrip_inter_closedBall_le
    (ξ : Plane →L[ℝ] ℝ) (hξ : ξ ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ) {t : ℝ}, 0 ≤ t →
      (volume : Measure Plane) (closedBall 0 R ∩ {x | |ξ x - a| ≤ t}) ≤ ENNReal.ofReal (C * t) := by
  have hNonzero : ∃ i : Fin 2, ξ (coordinateVector i) ≠ 0 := by
    by_contra! h
    apply hξ
    ext p
    nth_rw 1 [← sum_coordinateVectors p]
    simp [h]
  obtain ⟨i, hi⟩ := hNonzero
  let j : Fin 2 := if i = 0 then 1 else 0
  let T : Plane →L[ℝ] Plane := ξ.smulRight (coordinateVector 0) +
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j).smulRight (coordinateVector 1)
  have hT0 (p : Plane) : T p 0 = ξ p := by
    simp [T, coordinateVector, PiLp.add_apply, PiLp.smul_apply]
  have hT1 (p : Plane) : T p 1 = p j := by
    simp [T, coordinateVector, PiLp.add_apply, PiLp.smul_apply]
  have hKer (p : Plane) (hp : T p = 0) : p = 0 := by
    have hp0 : ξ p = 0 := by simpa [hT0] using congrArg (fun q : Plane => q 0) hp
    have hp1 : p j = 0 := by simpa [hT1] using congrArg (fun q : Plane => q 1) hp
    have hDecomp : p = p i • coordinateVector i := by
      have h := sum_coordinateVectors p
      fin_cases i
      · rw [show p 1 = 0 from hp1, zero_smul, add_zero] at h
        exact h.symm
      · rw [show p 0 = 0 from hp1, zero_smul, zero_add] at h
        exact h.symm
    nth_rw 1 [hDecomp] at hp0
    have h : p i = 0 := (mul_eq_zero.mp (by simpa [smul_eq_mul] using hp0)).resolve_right hi
    rw [hDecomp, h, zero_smul]
  have hInj : Injective T.toLinearMap := by
    intro p q h
    apply sub_eq_zero.mp
    apply hKer
    rw [map_sub, sub_eq_zero]
    exact h
  let D := LinearMap.det T.toLinearMap
  have hD : D ≠ 0 := fun h =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hInj)
  let C := |D⁻¹| * (4 * R)
  refine ⟨C, mul_nonneg (abs_nonneg _) (by positivity), fun a t ht => ?_⟩
  let S : Set Plane := {p | p 0 ∈ Icc (a - t) (a + t) ∧ p 1 ∈ Icc (-R) R}
  have hS : MeasurableSet S :=
    (measurableSet_Icc.preimage (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Plane →L[ℝ] ℝ).continuous.measurable).inter
      (measurableSet_Icc.preimage (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Plane →L[ℝ] ℝ).continuous.measurable)
  have hSub : closedBall 0 R ∩ {x | |ξ x - a| ≤ t} ⊆ T ⁻¹' S := by
    intro p hp
    have hNorm : ‖p‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hp.1
    change T p 0 ∈ Icc (a - t) (a + t) ∧ T p 1 ∈ Icc (-R) R
    rw [hT0, hT1]
    have h := abs_le.mp (show |ξ p - a| ≤ t from hp.2)
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩,
      abs_le.mp (by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le p j).trans hNorm)⟩
  refine (measure_mono hSub).trans_eq ?_
  rw [← Measure.map_apply T.continuous.measurable hS]
  change ((volume : Measure Plane).map T.toLinearMap) S = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hD, Measure.smul_apply, smul_eq_mul]
  rw [show (volume : Measure Plane) S = ENNReal.ofReal (a + t - (a - t)) * ENNReal.ofReal (R - -R) from
    volume_planar_coordinate_box (a - t) (a + t) R]
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ a + t - (a - t)), ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  dsimp [C, D]
  ring

/-- Every affine level set of a nonzero planar linear functional has area zero. -/
theorem volume_planar_linearLevel_eq_zero (ξ : Plane →L[ℝ] ℝ) (hξ : ξ ≠ 0) (a : ℝ) :
    (volume : Measure Plane) {x | ξ x = a} = 0 := by
  let S (n : ℕ) := closedBall (0 : Plane) (n : ℝ) ∩ {x : Plane | |ξ x - a| ≤ 0}
  have hCover : {x | ξ x = a} ⊆ ⋃ n, S n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    apply mem_iUnion.mpr
    refine ⟨n, ?_, ?_⟩
    · exact mem_closedBall.mpr (by rw [dist_zero_right]; exact hn.le)
    · change |ξ x - a| ≤ 0
      rw [show ξ x = a from hx, sub_self, abs_zero]
  apply measure_mono_null hCover
  apply measure_iUnion_null
  intro n
  obtain ⟨C, _, h⟩ := exists_volume_planar_linearStrip_inter_closedBall_le ξ hξ (R := n) (by positivity)
  exact le_antisymm (by simpa only [S, mul_zero, ENNReal.ofReal_zero] using h a (t := 0) le_rfl) bot_le

end MinMax.FlatTorus
