import MinMax.FlatTorus.PlanarMetricAreaCurrentContinuity
import MinMax.FlatTorus.PlanarSmoothDensityApproximation

/-! # Weak convergence of coordinate derivatives in planar current tests -/

namespace MinMax.MetricCurrent

open Filter FlatTorus MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

private noncomputable def coordinateDerivative (i : Fin 2) (g : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ g x (coordinateVector i)

private theorem abs_partial_le_norm (i : Fin 2) (g : Plane → ℝ) (x : Plane) :
    |coordinateDerivative i g x| ≤ ‖fderiv ℝ g x‖ := by
  simpa [coordinateDerivative, coordinateVector, ← Real.norm_eq_abs] using
    (fderiv ℝ g x).le_opNorm (coordinateVector i)

private theorem abs_partial_le (i : Fin 2) (π : LipschitzTest Plane) (x : Plane) :
    |coordinateDerivative i π x| ≤ π.lipschitzConstant :=
  (abs_partial_le_norm i π x).trans (norm_fderiv_le_of_lipschitz ℝ π.lipschitzWith)

private theorem measurable_partial (i : Fin 2) (g : Plane → ℝ) : Measurable (coordinateDerivative i g) :=
  measurable_fderiv_apply_const ℝ g (coordinateVector i)

private theorem integrable_mul_partial (i : Fin 2) (π : LipschitzTest Plane)
    {a : Plane → ℝ} (ha : Integrable a) : Integrable (fun x => a x * coordinateDerivative i π x) := by
  apply (ha.norm.mul_const (π.lipschitzConstant : ℝ)).mono'
    (ha.aestronglyMeasurable.mul (measurable_partial i π).aestronglyMeasurable)
  filter_upwards [] with x
  change ‖a x * coordinateDerivative i π x‖ ≤ ‖a x‖ * (π.lipschitzConstant : ℝ)
  rw [norm_mul, Real.norm_eq_abs (coordinateDerivative i π x)]
  exact mul_le_mul_of_nonneg_left (abs_partial_le i π x) (norm_nonneg _)

private theorem integral_mul_partial_eq_neg (a : Plane → ℝ) (π : LipschitzTest Plane) (i : Fin 2)
    (ha : ContDiff ℝ 1 a) (hSupp : HasCompactSupport a) :
    (∫ x, a x * coordinateDerivative i π x) = -∫ x, π x * coordinateDerivative i a x := by
  let e (j : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) j
  let E (j : Fin 2) : LipschitzTest Plane := ⟨e j, ‖e j‖₊, (e j).lipschitzWith⟩
  have hE (j : Fin 2) (x : Plane) : fderiv ℝ (E j) x = e j := (e j).hasFDerivAt.fderiv
  have hZero (α : Plane →L[ℝ] ℝ) : planeWedge α (e 0) = -α (coordinateVector 1) := by
    simp [planeWedge, e, coordinateVector]
  have hOne (α : Plane →L[ℝ] ℝ) : planeWedge α (e 1) = α (coordinateVector 0) := by
    simp [planeWedge, e, coordinateVector]
  fin_cases i
  · change (∫ x, a x * coordinateDerivative 0 π x) = -∫ x, π x * coordinateDerivative 0 a x
    simpa only [hE, hOne, coordinateDerivative] using
      integral_mul_planeWedge_fderiv_eq_neg_of_lipschitz a π (E 1) ha hSupp
  · change (∫ x, a x * coordinateDerivative 1 π x) = -∫ x, π x * coordinateDerivative 1 a x
    have h := integral_mul_planeWedge_fderiv_eq_neg_of_lipschitz a π (E 0) ha hSupp
    simp only [hE, hZero, mul_neg, integral_neg, neg_neg, neg_eq_iff_eq_neg] at h
    exact h

/-- Pointwise convergence with a uniform Lipschitz bound gives weak
convergence of every coordinateDerivative derivative against a smooth compact weight. -/
private theorem tendsto_integral_mul_partial_of_smooth (a : Plane → ℝ) (i : Fin 2)
    (ha : ContDiff ℝ 1 a) (hSupp : HasCompactSupport a)
    (π : ℕ → LipschitzTest Plane) (πlim : LipschitzTest Plane) (K : ℝ≥0)
    (hK : ∀ n, (π n).lipschitzConstant ≤ K)
    (hπ : ∀ x, Tendsto (fun n => π n x) atTop (𝓝 (πlim x))) :
    Tendsto (fun n => ∫ x, a x * coordinateDerivative i (π n) x) atTop
      (𝓝 (∫ x, a x * coordinateDerivative i πlim x)) := by
  simp only [integral_mul_partial_eq_neg _ _ _ ha hSupp]
  apply Tendsto.neg
  have hBounded := Metric.isBounded_range_of_tendsto (fun n => π n 0) (hπ 0)
  obtain ⟨C, hC, hCπ⟩ := hBounded.exists_pos_norm_le
  have hBound (n : ℕ) (x : Plane) : |π n x| ≤ C + (K : ℝ) * ‖x‖ := by
    calc
      _ ≤ |π n 0| + dist (π n x) (π n 0) := by
        rw [Real.dist_eq]
        calc
          |π n x| = |π n 0 + (π n x - π n 0)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (by simpa only [← Real.norm_eq_abs] using hCπ _ ⟨n, rfl⟩)
        (by simpa only [dist_zero_right] using ((π n).lipschitzWith.weaken (hK n)).dist_le_mul x 0)
  apply tendsto_integral_of_dominated_convergence (fun x => (C + (K : ℝ) * ‖x‖) * ‖fderiv ℝ a x‖)
  · intro n
    exact (π n).lipschitzWith.continuous.aestronglyMeasurable.mul
      (measurable_partial i a).aestronglyMeasurable
  · exact ((continuous_const.add (continuous_norm.const_mul _)).mul
      (ha.continuous_fderiv one_ne_zero).norm).integrable_of_hasCompactSupport ((hSupp.fderiv ℝ).norm.mul_left)
  · intro n
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hBound n x) (abs_partial_le_norm i a x) (abs_nonneg _) (by positivity)
  · filter_upwards [] with x
    exact (hπ x).mul_const _

/-- A uniformly Lipschitz sequence of planar scalar tests that converges
pointwise has weakly convergent coordinateDerivative derivatives against every L¹ weight. -/
theorem tendsto_integral_mul_fderiv_coordinate (a : Plane → ℝ) (i : Fin 2) (ha : Integrable a)
    (π : ℕ → LipschitzTest Plane) (πlim : LipschitzTest Plane) (K : ℝ≥0)
    (hK : ∀ n, (π n).lipschitzConstant ≤ K)
    (hπ : ∀ x, Tendsto (fun n => π n x) atTop (𝓝 (πlim x))) :
    Tendsto (fun n => ∫ x, a x * fderiv ℝ (π n) x (coordinateVector i)) atTop
      (𝓝 (∫ x, a x * fderiv ℝ πlim x (coordinateVector i))) := by
  change Tendsto (fun n => ∫ x, a x * coordinateDerivative i (π n) x) atTop
    (𝓝 (∫ x, a x * coordinateDerivative i πlim x))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let M := (K : ℝ) + (πlim.lipschitzConstant : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := ε / (4 * M)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨b, hb, hSupp, hApprox⟩ := exists_smooth_planarDensity_integral_sub_le ha hδ
  have hInt : Integrable b := hb.continuous.integrable_of_hasCompactSupport hSupp
  have hError (g : LipschitzTest Plane) (hg : (g.lipschitzConstant : ℝ) ≤ M) :
      dist (∫ x, a x * coordinateDerivative i g x) (∫ x, b x * coordinateDerivative i g x) ≤ ε / 4 := by
    rw [dist_eq_norm, ← integral_sub (integrable_mul_partial i g ha) (integrable_mul_partial i g hInt)]
    apply (norm_integral_le_of_norm_le ((ha.sub hInt).norm.mul_const M) ?_).trans
    · rw [integral_mul_const]
      calc
        _ ≤ δ * M := mul_le_mul_of_nonneg_right hApprox hM.le
        _ = ε / 4 := by dsimp only [δ]; field_simp
    · filter_upwards [] with x
      change ‖a x * coordinateDerivative i g x - b x * coordinateDerivative i g x‖ ≤ ‖a x - b x‖ * M
      rw [← sub_mul, norm_mul, Real.norm_eq_abs (coordinateDerivative i g x)]
      exact mul_le_mul_of_nonneg_left ((abs_partial_le i g x).trans hg) (norm_nonneg _)
  have hbLim := tendsto_integral_mul_partial_of_smooth b i (hb.of_le (by simp)) hSupp π πlim K hK hπ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbLim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hπM : ((π n).lipschitzConstant : ℝ) ≤ M := by
    have h := (show ((π n).lipschitzConstant : ℝ) ≤ K by exact_mod_cast hK n)
    dsimp [M]
    linarith [(πlim.lipschitzConstant).coe_nonneg]
  have hLimM : (πlim.lipschitzConstant : ℝ) ≤ M := by dsimp [M]; linarith [K.coe_nonneg]
  have hTriangle := dist_triangle (∫ x, a x * coordinateDerivative i (π n) x) (∫ x, b x * coordinateDerivative i (π n) x)
    (∫ x, a x * coordinateDerivative i πlim x)
  have hTail := dist_triangle (∫ x, b x * coordinateDerivative i (π n) x) (∫ x, b x * coordinateDerivative i πlim x)
    (∫ x, a x * coordinateDerivative i πlim x)
  linarith [hError (π n) hπM, hN n hn, dist_comm (∫ x, b x * coordinateDerivative i πlim x)
    (∫ x, a x * coordinateDerivative i πlim x), hError πlim hLimM]

end MinMax.MetricCurrent
