import MinMax.FlatTorus.PlanarMetricAreaCurrentStokes
import MinMax.FlatTorus.QuotientRelativeSegmentCurrents
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! # Metric triangle boundaries on smooth test pairs -/

namespace MinMax.MetricCurrent

open AffineMap FlatTorus MeasureTheory

/-- On a differentiable coordinate test, the metric segment action evaluates
the classical one-form formed from the scalar test pair. -/
theorem pushforwardIntervalCurrentAction_lineMap_eq_planeSegmentEval
    (a b : Plane) (f π : LipschitzTest Plane) (hπ : Differentiable ℝ π) :
    pushforwardIntervalCurrentAction 0 1 (lineMap a b : ℝ → Plane)
      (lipschitzWith_lineMap a b) f π = planeSegmentEval a b (planeBoundaryOneForm f π) := by
  unfold pushforwardIntervalCurrentAction intervalCurrentAction planeSegmentEval
  apply intervalIntegral.integral_congr
  intro s _
  have hs := (hπ (lineMap a b s)).hasFDerivAt.comp_hasDerivAt s
    (AffineMap.hasDerivAt_lineMap (a := a) (b := b) (x := s))
  change f (lineMap a b s) * deriv (π.toFun ∘ lineMap a b) s =
    (planeBoundaryOneForm f π (a + s • (b - a))) (b - a)
  rw [hs.deriv]
  simp [planeBoundaryOneForm, lineMap_apply_module', add_comm]

/-- Stokes' identity on smooth test pairs identifies the boundary of the
intrinsic planar metric triangle density with its three metric edge currents. -/
theorem planeDensityCurrentAction_triangle_boundary (a t z : Plane)
    (f π : LipschitzTest Plane) (hf : ContDiff ℝ 1 f) (hπ : ContDiff ℝ 2 π) :
    let b := a + t
    let c := a + t + z
    planeDensityCurrentAction (planarTriangleDensityL1 a t z) (LipschitzTest.const 1) f π =
      pushforwardIntervalCurrentAction 0 1 (lineMap a b : ℝ → Plane) (lipschitzWith_lineMap a b) f π +
      pushforwardIntervalCurrentAction 0 1 (lineMap b c : ℝ → Plane) (lipschitzWith_lineMap b c) f π -
      pushforwardIntervalCurrentAction 0 1 (lineMap a c : ℝ → Plane) (lipschitzWith_lineMap a c) f π := by
  dsimp only
  rw [planeDensityCurrentAction_one_eq_integral_exteriorDerivative _ f π hf hπ]
  have hω : ContDiff ℝ 1 (planeBoundaryOneForm f π) :=
    hf.smul (hπ.fderiv_right (m := 1) (by norm_num))
  rw [(planarTriangleDensityL1_spec a t z).2.2 _
      (continuous_planarExteriorDerivativeCoefficient hω),
    planeTriangleSweepEval_exteriorDerivative _ _ _ _ hω]
  have hDiff : Differentiable ℝ π := hπ.differentiable (by norm_num)
  simp only [pushforwardIntervalCurrentAction_lineMap_eq_planeSegmentEval _ _ f π hDiff]

end MinMax.MetricCurrent
