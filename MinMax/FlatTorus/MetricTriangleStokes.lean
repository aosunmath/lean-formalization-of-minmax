import MinMax.FlatTorus.MetricCurrentFiniteSums
import MinMax.FlatTorus.PlanarLipschitzTestSmoothing
import MinMax.FlatTorus.QuotientMetricTriangleBoundary

/-! # Stokes' identity for Lipschitz tests on metric triangle currents -/

namespace MinMax.MetricCurrent

open AffineMap Filter FlatTorus MeasureTheory Metric Topology
open scoped NNReal

private noncomputable def planeSegmentMetricCurrent (a b : Plane) : MetricOneCurrent Plane :=
  (intervalMetricOneCurrent (zero_le_one : (0 : ℝ) ≤ 1)).pushforward
    (lineMap a b) (lipschitzWith_lineMap a b)

private theorem tendsto_planeDensityCurrentAction_coordinate_derivatives
    (u : Lp ℝ 1 (volume : Measure Plane)) (f π : LipschitzTest Plane)
    (fₙ πₙ : ℕ → LipschitzTest Plane)
    (hfL : ∀ n, (fₙ n).lipschitzConstant = f.lipschitzConstant)
    (hπL : ∀ n, (πₙ n).lipschitzConstant = π.lipschitzConstant)
    (hfD : ∀ᵐ x ∂(volume : Measure Plane),
      Tendsto (fun n => fderiv ℝ (fₙ n) x) atTop (𝓝 (fderiv ℝ f x)))
    (hπD : ∀ᵐ x ∂(volume : Measure Plane),
      Tendsto (fun n => fderiv ℝ (πₙ n) x) atTop (𝓝 (fderiv ℝ π x))) :
    Tendsto (fun n => planeDensityCurrentAction u (LipschitzTest.const 1) (fₙ n) (πₙ n))
      atTop (𝓝 (planeDensityCurrentAction u (LipschitzTest.const 1) f π)) := by
  simp only [planeDensityCurrentAction, LipschitzTest.coe_const, mul_one]
  let K := (f.lipschitzConstant : ℝ) * π.lipschitzConstant
  have hU := L1.integrable_coeFn u
  apply tendsto_integral_of_dominated_convergence (fun x => K * ‖u x‖)
  · intro n
    have hF (i : Fin 2) := measurable_fderiv_apply_const ℝ (fₙ n) (coordinateVector i)
    have hG (i : Fin 2) := measurable_fderiv_apply_const ℝ (πₙ n) (coordinateVector i)
    exact hU.aestronglyMeasurable.mul (((hF 0).mul (hG 1)).sub ((hF 1).mul (hG 0))).aestronglyMeasurable
  · exact hU.norm.const_mul K
  · intro n
    filter_upwards [] with x
    rw [norm_mul, Real.norm_eq_abs _]
    have h := (abs_planeWedge_le (fderiv ℝ (fₙ n) x) (fderiv ℝ (πₙ n) x)).trans
      (mul_le_mul
        (norm_fderiv_le_of_lipschitz ℝ (fₙ n).lipschitzWith)
        (norm_fderiv_le_of_lipschitz ℝ (πₙ n).lipschitzWith)
        (norm_nonneg _) (by positivity))
    rw [hfL n, hπL n] at h
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  · filter_upwards [hfD, hπD] with x hx hy
    have hF (i : Fin 2) : Tendsto (fun n => fderiv ℝ (fₙ n) x (coordinateVector i)) atTop
        (𝓝 (fderiv ℝ f x (coordinateVector i))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).continuous.tendsto _).comp hx
    have hG (i : Fin 2) : Tendsto (fun n => fderiv ℝ (πₙ n) x (coordinateVector i)) atTop
        (𝓝 (fderiv ℝ π x (coordinateVector i))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).continuous.tendsto _).comp hy
    exact (((hF 0).mul (hG 1)).sub ((hF 1).mul (hG 0))).const_mul (u x)

/-- The signed density of an oriented triangle has the three oriented
metric segment currents as its boundary on every Lipschitz test pair. -/
theorem planeDensityCurrentAction_triangle_boundary_lipschitz (a t z : Plane)
    (f π : LipschitzTest Plane) :
    let b := a + t
    let c := a + t + z
    planeDensityCurrentAction (planarTriangleDensityL1 a t z) (LipschitzTest.const 1) f π =
      pushforwardIntervalCurrentAction 0 1 (lineMap a b : ℝ → Plane) (lipschitzWith_lineMap a b) f π +
      pushforwardIntervalCurrentAction 0 1 (lineMap b c : ℝ → Plane) (lipschitzWith_lineMap b c) f π -
      pushforwardIntervalCurrentAction 0 1 (lineMap a c : ℝ → Plane) (lipschitzWith_lineMap a c) f π := by
  dsimp only
  obtain ⟨fₙ, hfS, hfL, hfD, ε, hε₀, hε, hNear⟩ := exists_smoothPlanarLipschitzTest_approximation f
  obtain ⟨πₙ, hπS, hπL, hπD, δ, _, hδ, hπNear⟩ := exists_smoothPlanarLipschitzTest_approximation π
  have hArea := tendsto_planeDensityCurrentAction_coordinate_derivatives
    (planarTriangleDensityL1 a t z) f π fₙ πₙ hfL hπL hfD hπD
  have hπT (x : Plane) : Tendsto (fun n => πₙ n x) atTop (𝓝 (π x)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => hπNear n x) hδ)
  have hEdge (p q : Plane) := (planeSegmentMetricCurrent p q).tendsto_action_pair f π fₙ πₙ
    π.lipschitzConstant (fun n => (hπL n).le) hπT ε hε₀ hε hNear
  have hSum := ((hEdge a (a + t)).add (hEdge (a + t) (a + t + z))).sub (hEdge a (a + t + z))
  have hEq (n : ℕ) := planeDensityCurrentAction_triangle_boundary a t z (fₙ n) (πₙ n)
    ((hfS n).of_le (by simp)) ((hπS n).of_le (by simp))
  exact tendsto_nhds_unique hArea ((funext hEq) ▸ hSum)

end MinMax.MetricCurrent

namespace MinMax.FlatTorus.AffineTorusAction

open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
variable (A : AffineTorusAction G basis)

/-- On arbitrary Lipschitz test pairs, the projected triangle boundary
is the signed sum of its three quotient segment currents. -/
theorem quotientTriangleMetricAreaAction_boundary_lipschitz (a t z : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (f π : LipschitzTest (TorusOrbit G basis)),
      A.quotientTriangleMetricAreaAction a t z (LipschitzTest.const 1) f π =
        A.quotientSegmentCurrentAction a (a + t) f π +
          A.quotientSegmentCurrentAction (a + t) (a + t + z) f π -
          A.quotientSegmentCurrentAction a (a + t + z) f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f π
  exact planeDensityCurrentAction_triangle_boundary_lipschitz a t z
    (f.comp A.planeToMetricQuotient A.lipschitzWith_planeToMetricQuotient)
    (π.comp A.planeToMetricQuotient A.lipschitzWith_planeToMetricQuotient)

end MinMax.FlatTorus.AffineTorusAction
