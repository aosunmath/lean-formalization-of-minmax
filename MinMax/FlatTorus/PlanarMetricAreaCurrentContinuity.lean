import MinMax.FlatTorus.PlanarMetricJacobianContinuity
import MinMax.FlatTorus.PlanarLipschitzTestSmoothing
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Coordinate continuity for planar metric area currents

This file begins the extension of the smooth distributional Jacobian identity
to Lipschitz coordinate tests.  Mollification preserves the Lipschitz bounds,
converges uniformly, and gives almost-everywhere convergence of derivatives,
so both sides pass to the limit by dominated convergence.
-/

namespace MinMax.MetricCurrent

open Filter FlatTorus MeasureTheory Metric Set Topology
open scoped NNReal

private theorem measurable_planeWedge_fderiv (f g : Plane → ℝ) :
    Measurable (fun x => planeWedge (fderiv ℝ f x) (fderiv ℝ g x)) := by
  rw [show (fun x => planeWedge (fderiv ℝ f x) (fderiv ℝ g x)) =
      fun x => fderiv ℝ f x (coordinateVector 0) * fderiv ℝ g x (coordinateVector 1) -
        fderiv ℝ f x (coordinateVector 1) * fderiv ℝ g x (coordinateVector 0) by
    funext x
    rfl]
  fun_prop

private theorem continuous_planeWedge :
    Continuous (fun p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) => planeWedge p.1 p.2) := by
  rw [show (fun p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) => planeWedge p.1 p.2) =
      fun p => p.1 (coordinateVector 0) * p.2 (coordinateVector 1) -
        p.1 (coordinateVector 1) * p.2 (coordinateVector 0) by
    funext p
    rfl]
  fun_prop

private theorem tendsto_planeWedge_left {l : Filter α}
    {a : α → Plane →L[ℝ] ℝ} {A B : Plane →L[ℝ] ℝ}
    (ha : Tendsto a l (𝓝 A)) :
    Tendsto (fun n => planeWedge (a n) B) l (𝓝 (planeWedge A B)) := by
  exact (continuous_planeWedge.tendsto (A, B)).comp
    (ha.prodMk_nhds tendsto_const_nhds)

private theorem tendsto_planeWedge_right {l : Filter α}
    {b : α → Plane →L[ℝ] ℝ} {A B : Plane →L[ℝ] ℝ}
    (hb : Tendsto b l (𝓝 B)) :
    Tendsto (fun n => planeWedge A (b n)) l (𝓝 (planeWedge A B)) := by
  exact (continuous_planeWedge.tendsto (A, B)).comp
    (tendsto_const_nhds.prodMk_nhds hb)

private theorem integrable_left_jacobian_bound
    (ρ : Plane → ℝ) (hρ : ContDiff ℝ 1 ρ) (hρSupp : HasCompactSupport ρ)
    (C : ℝ) :
    Integrable (fun x => |ρ x| * C) :=
  hρ.continuous.abs.mul continuous_const |>.integrable_of_hasCompactSupport
    (hρSupp.abs.mul_right)

private theorem integrable_right_jacobian_bound
    (ρ : Plane → ℝ) (hρ : ContDiff ℝ 1 ρ) (hρSupp : HasCompactSupport ρ)
    (f : LipschitzTest Plane) (C : ℝ) :
    Integrable (fun x => |f x| * ‖fderiv ℝ ρ x‖ * C) :=
  (f.lipschitzWith.continuous.abs.mul (hρ.continuous_fderiv one_ne_zero).norm).mul
      continuous_const |>.integrable_of_hasCompactSupport
    (((hρSupp.fderiv ℝ).norm.mul_left).mul_right)

/-- Distributional Jacobian integration by parts when the second coordinate is
only Lipschitz. -/
private theorem integral_mul_planeWedge_fderiv_eq_neg_lipschitz_right
    (ρ : Plane → ℝ) (π₁ π₂ : LipschitzTest Plane)
    (hρ : ContDiff ℝ 1 ρ) (hπ₁ : ContDiff ℝ 1 (π₁ : Plane → ℝ))
    (hρSupp : HasCompactSupport ρ) :
    (∫ x, ρ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)) =
      -∫ x, π₁ x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x) := by
  obtain ⟨g, hgSmooth, hgLip, hgGrad, ε, hεNonneg, hε, hgNear⟩ :=
    exists_smoothPlanarLipschitzTest_approximation π₂
  have hEq (n : ℕ) :
      (∫ x, ρ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ (g n) x)) =
        -∫ x, π₁ x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ (g n) x) :=
    integral_mul_planeWedge_fderiv_eq_neg ρ π₁ (g n) hρ hπ₁
      ((hgSmooth n).of_le (by simp)) hρSupp
  have hLeft : Tendsto
      (fun n => ∫ x, ρ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ (g n) x)) atTop
      (𝓝 (∫ x, ρ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x))) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => |ρ x| * ((π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant))
    · intro n
      exact hρ.continuous.aestronglyMeasurable.mul
        (measurable_planeWedge_fderiv π₁ (g n)).aestronglyMeasurable
    · exact integrable_left_jacobian_bound ρ hρ hρSupp _
    · intro n
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_planeWedge_le _ _).trans (mul_le_mul
        (norm_fderiv_le_of_lipschitz ℝ π₁.lipschitzWith)
        (by simpa only [hgLip n] using
          norm_fderiv_le_of_lipschitz ℝ (g n).lipschitzWith)
        (norm_nonneg _) (by positivity))
    · filter_upwards [hgGrad] with x hx
      exact tendsto_const_nhds.mul (tendsto_planeWedge_right hx)
  have hRight : Tendsto
      (fun n => ∫ x, π₁ x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ (g n) x)) atTop
      (𝓝 (∫ x, π₁ x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x))) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => |π₁ x| * ‖fderiv ℝ ρ x‖ * π₂.lipschitzConstant)
    · intro n
      exact π₁.lipschitzWith.continuous.aestronglyMeasurable.mul
        (measurable_planeWedge_fderiv ρ (g n)).aestronglyMeasurable
    · exact integrable_right_jacobian_bound ρ hρ hρSupp π₁ _
    · intro n
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ |π₁ x| * (‖fderiv ℝ ρ x‖ * π₂.lipschitzConstant) :=
          mul_le_mul_of_nonneg_left ((abs_planeWedge_le _ _).trans
            (mul_le_mul_of_nonneg_left
            (by simpa only [hgLip n] using
              norm_fderiv_le_of_lipschitz ℝ (g n).lipschitzWith)
            (norm_nonneg _))) (abs_nonneg _)
        _ = _ := by ring
    · filter_upwards [hgGrad] with x hx
      exact tendsto_const_nhds.mul (tendsto_planeWedge_right hx)
  exact tendsto_nhds_unique hLeft
    (hRight.neg.congr' (Eventually.of_forall fun n => (hEq n).symm))

/-- Distributional Jacobian integration by parts for compactly supported
smooth coefficients and arbitrary Lipschitz coordinate tests. -/
theorem integral_mul_planeWedge_fderiv_eq_neg_of_lipschitz
    (ρ : Plane → ℝ) (π₁ π₂ : LipschitzTest Plane)
    (hρ : ContDiff ℝ 1 ρ) (hρSupp : HasCompactSupport ρ) :
    (∫ x, ρ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)) =
      -∫ x, π₁ x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x) := by
  obtain ⟨g, hgSmooth, hgLip, hgGrad, ε, hεNonneg, hε, hgNear⟩ :=
    exists_smoothPlanarLipschitzTest_approximation π₁
  have hgVal (x : Plane) : Tendsto (fun n => g n x) atTop (𝓝 (π₁ x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun n => dist_nonneg) (fun n => hgNear n x) hε
  have hEq (n : ℕ) :
      (∫ x, ρ x * planeWedge (fderiv ℝ (g n) x) (fderiv ℝ π₂ x)) =
        -∫ x, g n x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x) :=
    integral_mul_planeWedge_fderiv_eq_neg_lipschitz_right ρ (g n) π₂ hρ
      ((hgSmooth n).of_le (by simp)) hρSupp
  have hLeft : Tendsto
      (fun n => ∫ x, ρ x * planeWedge (fderiv ℝ (g n) x) (fderiv ℝ π₂ x)) atTop
      (𝓝 (∫ x, ρ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x))) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => |ρ x| * ((π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant))
    · intro n
      exact hρ.continuous.aestronglyMeasurable.mul
        (measurable_planeWedge_fderiv (g n) π₂).aestronglyMeasurable
    · exact integrable_left_jacobian_bound ρ hρ hρSupp _
    · intro n
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_planeWedge_le _ _).trans (mul_le_mul
        (by simpa only [hgLip n] using
          norm_fderiv_le_of_lipschitz ℝ (g n).lipschitzWith)
        (norm_fderiv_le_of_lipschitz ℝ π₂.lipschitzWith)
        (norm_nonneg _) (by positivity))
    · filter_upwards [hgGrad] with x hx
      exact tendsto_const_nhds.mul (tendsto_planeWedge_left hx)
  have hRight : Tendsto
      (fun n => ∫ x, g n x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x)) atTop
      (𝓝 (∫ x, π₁ x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => (|π₁ x| + 1) * ‖fderiv ℝ ρ x‖ * π₂.lipschitzConstant)
    · exact Eventually.of_forall fun n =>
        (g n).lipschitzWith.continuous.aestronglyMeasurable.mul
          (measurable_planeWedge_fderiv ρ π₂).aestronglyMeasurable
    · have hεOne : ∀ᶠ n in atTop, ε n ≤ 1 :=
        ((tendsto_order.1 hε).2 _ zero_lt_one).mono fun _ hn => hn.le
      filter_upwards [hεOne] with n hn
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul]
      have hgNorm : |g n x| ≤ |π₁ x| + 1 := by
        calc
          |g n x| ≤ |π₁ x| + |g n x - π₁ x| := by
            exact (congrArg abs (show g n x = π₁ x + (g n x - π₁ x) by ring)).trans_le
              (abs_add_le (π₁ x) (g n x - π₁ x))
          _ ≤ |π₁ x| + 1 := by
            have hdiff : |g n x - π₁ x| ≤ 1 := by
              rw [← Real.dist_eq]
              exact (hgNear n x).trans hn
            linarith
      calc
        _ ≤ |g n x| * (‖fderiv ℝ ρ x‖ * π₂.lipschitzConstant) :=
          mul_le_mul_of_nonneg_left ((abs_planeWedge_le _ _).trans
            (mul_le_mul_of_nonneg_left
              (norm_fderiv_le_of_lipschitz ℝ π₂.lipschitzWith) (norm_nonneg _)))
            (abs_nonneg _)
        _ ≤ (|π₁ x| + 1) * (‖fderiv ℝ ρ x‖ * π₂.lipschitzConstant) :=
          mul_le_mul_of_nonneg_right hgNorm (mul_nonneg (norm_nonneg _) (by positivity))
        _ = _ := by ring
    · exact
        (((π₁.lipschitzWith.continuous.abs.add continuous_const).mul
          (hρ.continuous_fderiv one_ne_zero).norm).mul continuous_const).integrable_of_hasCompactSupport
            ((((hρSupp.fderiv ℝ).norm.mul_left).mul_right))
    · filter_upwards [] with x
      exact (hgVal x).mul tendsto_const_nhds
  exact tendsto_nhds_unique hLeft
    (hRight.neg.congr' (Eventually.of_forall fun n => (hEq n).symm))

/-- With a compactly supported smooth coefficient and a fixed Lipschitz second
coordinate, the Jacobian pairing is continuous under pointwise convergence of
uniformly Lipschitz first coordinates. -/
theorem tendsto_integral_mul_planeWedge_fderiv_first_of_pointwise
    (ρ : Plane → ℝ) (π₁ : ℕ → LipschitzTest Plane) (π₁lim π₂ : LipschitzTest Plane)
    (K : ℝ≥0) (hρ : ContDiff ℝ 1 ρ) (hρSupp : HasCompactSupport ρ)
    (hK : ∀ n, (π₁ n).lipschitzConstant ≤ K)
    (hπ₁ : ∀ x, Tendsto (fun n => π₁ n x) atTop (𝓝 (π₁lim x))) :
    Tendsto
      (fun n => ∫ x, ρ x * planeWedge (fderiv ℝ (π₁ n) x) (fderiv ℝ π₂ x)) atTop
      (𝓝 (∫ x, ρ x * planeWedge (fderiv ℝ π₁lim x) (fderiv ℝ π₂ x))) := by
  let B : Plane → ℝ := fun x =>
    (|π₁lim 0| + 1 + (K : ℝ) * dist x 0) * ‖fderiv ℝ ρ x‖ * π₂.lipschitzConstant
  have hNearZero : ∀ᶠ n in atTop, π₁ n 0 ∈ ball (π₁lim 0) 1 :=
    (hπ₁ 0).eventually (ball_mem_nhds _ zero_lt_one)
  have hBoundInt : Integrable B := by
    exact (((((continuous_const.abs.add continuous_const).add
      (continuous_const.mul (continuous_id.dist continuous_const))).mul
        (hρ.continuous_fderiv one_ne_zero).norm).mul continuous_const)).integrable_of_hasCompactSupport
          ((((hρSupp.fderiv ℝ).norm.mul_left).mul_right))
  have hRight : Tendsto
      (fun n => ∫ x, π₁ n x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x)) atTop
      (𝓝 (∫ x, π₁lim x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x))) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun n =>
        (π₁ n).lipschitzWith.continuous.aestronglyMeasurable.mul
          (measurable_planeWedge_fderiv ρ π₂).aestronglyMeasurable
    · filter_upwards [hNearZero] with n hn
      filter_upwards [] with x
      have hAtZero : |π₁ n 0| ≤ |π₁lim 0| + 1 := by
        have hTri : |π₁ n 0| ≤ |π₁lim 0| + |π₁ n 0 - π₁lim 0| := by
          exact (congrArg abs (show π₁ n 0 = π₁lim 0 +
            (π₁ n 0 - π₁lim 0) by ring)).trans_le
              (abs_add_le (π₁lim 0) (π₁ n 0 - π₁lim 0))
        have hDist : |π₁ n 0 - π₁lim 0| < 1 := by
          simpa only [mem_ball, Real.dist_eq] using hn
        linarith
      have hLip : dist (π₁ n x) (π₁ n 0) ≤ (K : ℝ) * dist x 0 :=
        ((π₁ n).lipschitzWith.dist_le_mul x 0).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hK n) (dist_nonneg))
      have hVal : |π₁ n x| ≤ |π₁lim 0| + 1 + (K : ℝ) * dist x 0 := by
        have hTri : |π₁ n x| ≤ |π₁ n 0| + dist (π₁ n x) (π₁ n 0) := by
          rw [Real.dist_eq]
          exact (congrArg abs (show π₁ n x = π₁ n 0 +
            (π₁ n x - π₁ n 0) by ring)).trans_le
              (abs_add_le (π₁ n 0) (π₁ n x - π₁ n 0))
        linarith
      rw [Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ |π₁ n x| * (‖fderiv ℝ ρ x‖ * π₂.lipschitzConstant) :=
          mul_le_mul_of_nonneg_left ((abs_planeWedge_le _ _).trans
            (mul_le_mul_of_nonneg_left
              (norm_fderiv_le_of_lipschitz ℝ π₂.lipschitzWith) (norm_nonneg _)))
            (abs_nonneg _)
        _ ≤ (|π₁lim 0| + 1 + (K : ℝ) * dist x 0) *
            (‖fderiv ℝ ρ x‖ * π₂.lipschitzConstant) :=
          mul_le_mul_of_nonneg_right hVal (mul_nonneg (norm_nonneg _) (by positivity))
        _ = B x := by simp only [B]; ring
    · exact hBoundInt
    · filter_upwards [] with x
      exact (hπ₁ x).mul tendsto_const_nhds
  have hEq (n : ℕ) :
      (∫ x, ρ x * planeWedge (fderiv ℝ (π₁ n) x) (fderiv ℝ π₂ x)) =
        -∫ x, π₁ n x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x) :=
    integral_mul_planeWedge_fderiv_eq_neg_of_lipschitz ρ (π₁ n) π₂ hρ hρSupp
  have hEqLim :
      (∫ x, ρ x * planeWedge (fderiv ℝ π₁lim x) (fderiv ℝ π₂ x)) =
        -∫ x, π₁lim x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x) :=
    integral_mul_planeWedge_fderiv_eq_neg_of_lipschitz ρ π₁lim π₂ hρ hρSupp
  rw [hEqLim]
  exact hRight.neg.congr' (Eventually.of_forall fun n => (hEq n).symm)

end MinMax.MetricCurrent
