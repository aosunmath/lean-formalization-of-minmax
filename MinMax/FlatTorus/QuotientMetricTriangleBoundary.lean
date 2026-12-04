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

namespace MinMax.FlatTorus.AffineTorusAction

open AffineMap MeasureTheory
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
variable (A : AffineTorusAction G basis)

/-- The projection from the covering plane to the affine quotient. -/
def planeToMetricQuotient : letI := A.torusMulAction
    Plane → TorusOrbit G basis :=
  letI := A.torusMulAction
  torusOrbitProjection G basis ∘ fun p : Plane => (p : Torus basis)

theorem lipschitzWith_planeToMetricQuotient :
    letI := A.torusMulAction
    letI := A.orbitMetric
    LipschitzWith 1 A.planeToMetricQuotient := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  change LipschitzWith 1 (orbitQuotientProjection G (Torus basis) ∘
    fun p : Plane => (p : Torus basis))
  simpa only [one_mul] using
    A.lipschitzWith_orbitProjection.comp (lipschitzWith_torusProjection basis)

/-- Push an oriented triangle's metric density action to the affine quotient
by pulling back the three Lipschitz tests. -/
noncomputable def quotientTriangleMetricAreaAction (a t z : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    LipschitzTest (TorusOrbit G basis) → LipschitzTest (TorusOrbit G basis) →
      LipschitzTest (TorusOrbit G basis) → ℝ :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  fun f π ρ => planeDensityCurrentAction (planarTriangleDensityL1 a t z)
    (f.comp A.planeToMetricQuotient A.lipschitzWith_planeToMetricQuotient)
    (π.comp A.planeToMetricQuotient A.lipschitzWith_planeToMetricQuotient)
    (ρ.comp A.planeToMetricQuotient A.lipschitzWith_planeToMetricQuotient)

/-- On smooth periodic pullbacks of the coordinate tests, the projected
triangle boundary is the signed sum of its three quotient segment currents. -/
theorem quotientTriangleMetricAreaAction_boundary (a t z : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (f π : LipschitzTest (TorusOrbit G basis)),
      ContDiff ℝ 1 (f.toFun ∘ A.planeToMetricQuotient) →
      ContDiff ℝ 2 (π.toFun ∘ A.planeToMetricQuotient) →
      A.quotientTriangleMetricAreaAction a t z (LipschitzTest.const 1) f π =
        A.quotientSegmentCurrentAction a (a + t) f π +
          A.quotientSegmentCurrentAction (a + t) (a + t + z) f π -
          A.quotientSegmentCurrentAction a (a + t + z) f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f π hf hπ
  let q := A.planeToMetricQuotient
  let hfQ := f.comp q A.lipschitzWith_planeToMetricQuotient
  let hπQ := π.comp q A.lipschitzWith_planeToMetricQuotient
  have h := planeDensityCurrentAction_triangle_boundary a t z hfQ hπQ hf hπ
  exact h

end MinMax.FlatTorus.AffineTorusAction
