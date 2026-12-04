import MinMax.FlatTorus.TorusMetricAreaAffineTransport
import MinMax.FlatTorus.QuotientRectifiableMetricSingleSheet
import MinMax.FlatTorus.QuotientRectifiableMetricCurrent

/-! # Intrinsic quotient actions of lifted area densities -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The projected metric area action of an integrable signed torus density. -/
noncomputable def quotientMetricAreaAction (u : Lp ℝ 1 (latticeArea basis)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    LipschitzTest (TorusOrbit G basis) → LipschitzTest (TorusOrbit G basis) →
      LipschitzTest (TorusOrbit G basis) → ℝ :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  fun f π ρ => torusDensityCurrentAction u
    (f.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
    (π.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
    (ρ.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)

/-- A signed affine change of torus lift preserves the intrinsic metric
area action on the quotient. -/
theorem quotientMetricAreaAction_transportDensity (g : G) (u : Lp ℝ 1 (latticeArea basis)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.quotientMetricAreaAction (A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u) =
      A.quotientMetricAreaAction u := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  funext f π ρ
  unfold quotientMetricAreaAction
  rw [A.torusDensityCurrentAction_transportDensity g u]
  simp only [pullbackLipschitzTest, A.lipschitzTest_comp_orbitProjection_smulHomeomorph]

/-- Stokes' identity after affine quotient projection. Whenever the torus
density has rectifiable distributional boundary, its projected area action
has that projected rectifiable metric boundary. -/
theorem quotientMetricAreaAction_one_eq_rectifiableBoundary
    (u : Lp ℝ 1 (latticeArea basis)) (R : TorusIntegerRectifiableOne basis)
    (hR : ∀ form : SmoothTorusOneForm basis, areaDensityBoundary form.val form.property u =
      vectorMeasureOneFormEval R.toVectorMeasure form.val) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.quotientMetricAreaAction u (LipschitzTest.const 1) = (A.quotientRectifiableMetricOneCurrent R).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  funext f π
  let q := torusOrbitProjection G basis
  let hq := A.lipschitzWith_orbitProjection
  have hOne : (LipschitzTest.const 1).comp q hq = LipschitzTest.const 1 := by
    simp only [LipschitzTest.comp, LipschitzTest.const, zero_mul, Function.comp_def]
  change torusDensityCurrentAction u ((LipschitzTest.const 1).comp q hq) (f.comp q hq) (π.comp q hq) = _
  rw [hOne]
  exact torusDensityCurrentAction_one_eq_rectifiableBoundary u R hR _ _

end MinMax.FlatTorus.AffineTorusAction
