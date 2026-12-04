import MinMax.FlatTorus.PlanarMetricAreaCurrent
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Approximation of integrable planar densities by smooth compact tests -/

namespace MinMax.MetricCurrent

open FlatTorus MeasureTheory Metric Set
open scoped ContDiff

/-- Every integrable planar density is approximated in `L¹` by compactly
supported smooth functions. -/
theorem exists_smooth_planarDensity_integral_sub_le {f : Plane → ℝ} (hf : Integrable f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Plane → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      (∫ x, ‖f x - u x‖) ≤ ε := by
  obtain ⟨g, hSupp, hfg, hCont, hInt⟩ := hf.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  obtain ⟨r, hr, hrSupp⟩ := hSupp.isBounded.subset_closedBall_lt 0 (0 : Plane)
  let χ : ContDiffBump (0 : Plane) := ⟨r, r + 1, hr, by linarith⟩
  let E := closedBall (0 : Plane) (r + 1)
  let C := (volume : Measure Plane).real E
  have hC : 0 ≤ C := measureReal_nonneg
  let δ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨h, hSmooth, hNear⟩ := (hSupp.uniformContinuous_of_continuous hCont).exists_contDiff_dist_le hδ
  let u (x : Plane) := χ x * h x
  have huSmooth : ContDiff ℝ ∞ u := χ.contDiff.mul hSmooth
  have huSupp : HasCompactSupport u := χ.hasCompactSupport.mul_right
  have huInt : Integrable u := huSmooth.continuous.integrable_of_hasCompactSupport huSupp
  have hEqual (x : Plane) : χ x * g x = g x := by
    by_cases hx : x ∈ Function.support g
    · rw [χ.one_of_mem_closedBall (hrSupp (subset_closure hx)), one_mul]
    · simp [Function.notMem_support.mp hx]
  have hErr (x : Plane) : ‖g x - u x‖ ≤ δ := by
    change ‖g x - χ x * h x‖ ≤ δ
    rw [← hEqual x, ← mul_sub, norm_mul, Real.norm_of_nonneg χ.nonneg, ← dist_eq_norm, dist_comm]
    exact (mul_le_of_le_one_left dist_nonneg χ.le_one).trans (hNear x).le
  have hOff (x : Plane) (hx : x ∉ E) : ‖g x - u x‖ = 0 := by
    have hxg : x ∉ Function.support g := fun h => hx
      (closedBall_subset_closedBall (by linarith) (hrSupp (subset_closure h)))
    have hxχ : χ x = 0 := χ.zero_of_le_dist ((not_le.mp hx).le)
    simp [u, Function.notMem_support.mp hxg, hxχ]
  have hgu : (∫ x, ‖g x - u x‖) ≤ ε / 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hOff]
    have hE : IsCompact E := isCompact_closedBall _ _
    calc
      _ ≤ ∫ _ in E, δ := setIntegral_mono_on (hInt.sub huInt).norm.integrableOn
        (integrableOn_const ((hE.measure_lt_top (μ := volume)).ne)) measurableSet_closedBall
        (fun x _ => hErr x)
      _ = C * δ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ε / 2 := by
        have hC' : 0 < C + 1 := by positivity
        calc
          C * δ = (ε / 2) * (C / (C + 1)) := by dsimp [δ]; field_simp
          _ ≤ ε / 2 := mul_le_of_le_one_right (half_pos hε).le
            ((div_le_one hC').mpr (le_add_of_nonneg_right zero_le_one))
  refine ⟨u, huSmooth, huSupp, ?_⟩
  calc
    _ ≤ ∫ x, ‖f x - g x‖ + ‖g x - u x‖ := by
      apply integral_mono (hf.sub huInt).norm ((hf.sub hInt).norm.add (hInt.sub huInt).norm)
      intro x
      change ‖f x - u x‖ ≤ ‖f x - g x‖ + ‖g x - u x‖
      rw [show f x - u x = (f x - g x) + (g x - u x) by ring]
      exact norm_add_le _ _
    _ = (∫ x, ‖f x - g x‖) + (∫ x, ‖g x - u x‖) :=
      integral_add (hf.sub hInt).norm (hInt.sub huInt).norm
    _ ≤ ε := by linarith

end MinMax.MetricCurrent
