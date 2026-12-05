import MinMax.FlatTorus.PlanarLipschitzTestSmoothing

/-! # Smooth approximation on the real line -/

namespace MinMax.MetricCurrent

open Filter FlatTorus MeasureTheory Topology
open scoped ContDiff NNReal

/-- A real Lipschitz test has pointwise smooth approximants with the original
Lipschitz bound. Use the planar approximation on the first coordinate and
restrict back to the coordinate line. -/
theorem exists_smoothRealLipschitzTest_approximation (f : LipschitzTest ℝ) :
    ∃ g : ℕ → LipschitzTest ℝ, (∀ n, ContDiff ℝ ∞ (g n : ℝ → ℝ)) ∧
      (∀ n, (g n).lipschitzConstant = f.lipschitzConstant) ∧
      ∀ t, Tendsto (fun n => g n t) atTop (𝓝 (f t)) := by
  let v : Plane := EuclideanSpace.single 0 1
  let e (t : ℝ) : Plane := t • v
  let p : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  have hV : ‖v‖ = 1 := by simp [v, EuclideanSpace.single, PiLp.norm_single]
  have hE : LipschitzWith 1 e := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [e, dist_eq_norm, ← sub_smul, norm_smul, hV, mul_one, NNReal.coe_one, one_mul]
    exact le_rfl
  have hP : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
    exact PiLp.norm_apply_le (x - y) 0
  have hPE (t : ℝ) : p (e t) = t := by
    simp [e, p, v]
  let F := f.comp p hP
  obtain ⟨g, hSmooth, hLip, _, ε, _, hε, hNear⟩ := exists_smoothPlanarLipschitzTest_approximation F
  have hESmooth : ContDiff ℝ ∞ e := contDiff_id.smul contDiff_const
  refine ⟨fun n => (g n).comp e hE, fun n => (hSmooth n).comp hESmooth, ?_, ?_⟩
  · intro n
    change (g n).lipschitzConstant * 1 = f.lipschitzConstant
    rw [hLip n]
    simp [F, LipschitzTest.comp]
  · intro t
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hε
    simpa only [F, LipschitzTest.comp, Function.comp_apply, hPE] using hNear n (e t)

end MinMax.MetricCurrent
