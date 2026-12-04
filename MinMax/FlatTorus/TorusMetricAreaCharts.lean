import MinMax.FlatTorus.TorusMetricAreaCurrent
import MinMax.FlatTorus.TorusPlanarDensityCharts

/-! # The torus density action in a planar sheet -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open MinMax.MetricCurrent

variable {basis : LatticeBasis}

/-- On any injective measurable covering sheet, the torus density action on
Lipschitz tests equals the planar density action with the ordinary area in
the sheet. All coordinates are pulled back along the covering map. -/
theorem torusDensityCurrentAction_restrict_eq_planar
    (V : Set Plane) (hV : MeasurableSet V) (hVolume : (volume : Measure Plane) V ≠ ⊤)
    (hInjective : InjOn (fun p : Plane => (p : Torus basis)) V)
    (u : Lp ℝ 1 (latticeArea basis)) (f π ρ : LipschitzTest (Torus basis)) :
    let q := fun p : Plane => (p : Torus basis)
    let hq := lipschitzWith_torusProjection basis
    (∫ x in q '' V, u x * f x * planeWedge (testDerivative π x) (testDerivative ρ x) ∂latticeArea basis) =
      planeDensityCurrentAction (V.indicator (fun p => u (q p)))
        (f.comp q hq) (π.comp q hq) (ρ.comp q hq) := by
  let q := fun p : Plane => (p : Torus basis)
  let hq := lipschitzWith_torusProjection basis
  let F (x : Torus basis) := u x * f x * planeWedge (testDerivative π x) (testDerivative ρ x)
  have hDerivative (s : LipschitzTest (Torus basis)) (p : Plane) :
      fderiv ℝ (s.comp q hq) p = testDerivative s (q p) := (testDerivative_coe s p).symm
  have hWedge : Measurable (fun x => planeWedge (testDerivative π x) (testDerivative ρ x)) := by
    have hCoord (s : LipschitzTest (Torus basis)) (i : Fin 2) :
        Measurable (fun x => testDerivative s x (coordinateVector i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).measurable.comp (measurable_testDerivative s)
    exact ((hCoord π 0).mul (hCoord ρ 1)).sub ((hCoord π 1).mul (hCoord ρ 0))
  have hF : StronglyMeasurable F :=
    ((Lp.stronglyMeasurable u).mul f.lipschitzWith.continuous.stronglyMeasurable).mul hWedge.stronglyMeasurable
  change (∫ x in q '' V, F x ∂latticeArea basis) =
    planeDensityCurrentAction (V.indicator (fun p => u (q p)))
      (f.comp q hq) (π.comp q hq) (ρ.comp q hq)
  rw [← map_volume_restrict_torusProjection_of_injOn V hV hVolume hInjective,
    integral_map_of_stronglyMeasurable hq.continuous.measurable hF, ← integral_indicator hV]
  apply integral_congr_ae
  filter_upwards [] with p
  change V.indicator (fun p => F (q p)) p =
    (V.indicator (fun p => u (q p)) p) * f (q p) *
      planeWedge (fderiv ℝ (π.comp q hq) p) (fderiv ℝ (ρ.comp q hq) p)
  rw [hDerivative π p, hDerivative ρ p]
  by_cases hp : p ∈ V
  · rw [indicator_of_mem hp, indicator_of_mem hp]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_mul, zero_mul]

end MinMax.FlatTorus
