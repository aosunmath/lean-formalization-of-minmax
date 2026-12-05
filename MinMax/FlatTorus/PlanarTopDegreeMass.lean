import MinMax.FlatTorus.PlanarTopDegreeCurrent
import MinMax.FlatTorus.VectorMeasureDirectionalControl

/-! # Sharp planar area control from the oriented identity coordinates -/

namespace MinMax.MetricCurrent

open Filter FlatTorus MeasureTheory Set
open scoped ENNReal

@[simp] theorem planeWedge_fderiv_identity_coordinates (x : Plane) :
    planeWedge (fderiv ℝ (planeCoordinate 0) x) (fderiv ℝ (planeCoordinate 1) x) = 1 := by
  have hD (i : Fin 2) (x : Plane) :
      fderiv ℝ (planeCoordinate i) x = EuclideanSpace.proj (𝕜 := ℝ) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv
  simp only [hD, planeWedge]
  simp [coordinateVector]

/-- Evaluating a planar area density on the ordered identity coordinates
recovers its signed coefficient integral. -/
theorem planeDensityCurrentAction_identity_coordinates (u : Plane → ℝ) (f : LipschitzTest Plane) :
    planeDensityCurrentAction u f (planeCoordinate 0) (planeCoordinate 1) = ∫ x, u x * f x := by
  simp only [planeDensityCurrentAction, planeWedge_fderiv_identity_coordinates, mul_one]

/-- A bound on every Borel identity-coordinate evaluation controls the
entire area measure of an integrable planar multiplicity. -/
theorem planarDensityVariation_le_of_borel_tests
    (u : Plane → ℝ) (hu : Integrable u) (ν : Measure Plane) [IsFiniteMeasure ν]
    (h : ∀ E : Set Plane, MeasurableSet E → |∫ x in E, u x| ≤ ν.real E) :
    (volume : Measure Plane).withDensity (fun x => ‖u x‖ₑ) ≤ ν := by
  let U := (volume : Measure Plane).withDensityᵥ u
  rw [← Measure.variation_withDensityᵥ hu]
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro E hE
  change ‖U E‖ₑ ≤ ν E
  rw [withDensityᵥ_apply hu hE, ← ofReal_norm, Real.norm_eq_abs,
    ← ENNReal.ofReal_toReal (measure_ne_top ν E)]
  exact ENNReal.ofReal_le_ofReal (h E hE)

/-- If an area control is carried by a measurable chart piece, then its
planar multiplicity vanishes almost everywhere off that piece. -/
theorem ae_planarDensity_eq_zero_off_of_borel_tests
    (u : Plane → ℝ) (hu : Integrable u) (ν : Measure Plane) [IsFiniteMeasure ν]
    (h : ∀ E : Set Plane, MeasurableSet E → |∫ x in E, u x| ≤ ν.real E)
    {S : Set Plane} (hS : MeasurableSet S) (hNull : ν Sᶜ = 0) :
    u =ᵐ[(volume : Measure Plane).restrict Sᶜ] 0 := by
  have hBound := planarDensityVariation_le_of_borel_tests u hu ν h
  have hZero : (volume : Measure Plane).withDensity (fun x => ‖u x‖ₑ) Sᶜ = 0 :=
    le_antisymm ((hBound Sᶜ).trans_eq hNull) bot_le
  rw [withDensity_apply _ hS.compl, lintegral_eq_zero_iff' (hu.aemeasurable.enorm.restrict)] at hZero
  filter_upwards [hZero] with x hx
  exact enorm_eq_zero.mp hx

end MinMax.MetricCurrent
