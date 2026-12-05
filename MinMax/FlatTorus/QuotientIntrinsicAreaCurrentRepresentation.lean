import MinMax.FlatTorus.PlanarTopDegreeDensity
import MinMax.FlatTorus.QuotientPlanarMetricTwoCurrentIntegrality
import MinMax.FlatTorus.QuotientIntrinsicMixedFlatCosts

/-! # Realizing regular planar fillings as intrinsic area currents -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter FlatTorus Function MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A bounded regular planar integer filling defines an intrinsic
integer-rectifiable two-current with the same area and full action. -/
theorem exists_integerRectifiable_areaCurrent_of_bounded_regularPlanarFilling
    (U : PlanarIntegerSheetFilling) (hBounded : Bornology.IsBounded U.sheet) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.IsRegularPlanarFilling U →
    ∃ T : MetricTwoCurrent (TorusOrbit G basis), T.IsIntegerRectifiable ∧
      (T.control : Measure (TorusOrbit G basis)).real univ = ‖U.density‖ ∧
      ∀ f π ρ, T.action f π ρ = A.quotientPlanarDensityAction U.sheet U.density f π ρ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hU
  let D := U.sheet
  let μ := (volume : Measure Plane).restrict D
  let a : Lp ℝ 1 μ := U.density
  let vM : AEMeasurable (a : Plane → ℝ) μ := (Lp.aestronglyMeasurable a).aemeasurable
  let v := vM.mk a
  let u := D.indicator v
  have hv : (a : Plane → ℝ) =ᵐ[μ] v := vM.ae_eq_mk
  have huM : Measurable u := vM.measurable_mk.indicator U.measurable_sheet
  have hu : Integrable u := (integrable_indicator_iff U.measurable_sheet).mpr ((L1.integrable_coeFn a).congr hv)
  have huOn (z : Plane) (hz : z ∈ D) : u z = v z := indicator_of_mem hz _
  have huOff (z : Plane) (hz : z ∉ D) : u z = 0 := indicator_of_notMem hz _
  have huSupport : Function.support u ⊆ D := fun z hz => by
    by_contra h
    exact hz (huOff z h)
  have hInt : ∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, u x = k := by
    have hvInt : ∀ᵐ x ∂μ, ∃ k : ℤ, v x = k := by
      filter_upwards [hv, U.integer_density] with z hz hi
      exact hz ▸ hi
    filter_upwards [(ae_restrict_iff' U.measurable_sheet).mp hvInt] with z hz
    by_cases h : z ∈ D
    · simpa only [u, indicator_of_mem h] using hz h
    · exact ⟨0, by rw [huOff z h, Int.cast_zero]⟩
  let S := planarDensityMetricTwoCurrent u hu D U.measurable_sheet hBounded huSupport
  let T := A.planarQuotientMetricTwoCurrent S
  let p (z : Plane) := torusOrbitProjection G basis (z : Torus basis)
  have hControl : (T.control : Measure (TorusOrbit G basis)) =
      ((volume : Measure Plane).withDensity (fun x => ‖u x‖ₑ)).map p := by
    change ((((1 : ℝ≥0) * 1) • S.control.map p : FiniteMeasure (TorusOrbit G basis)) :
      Measure (TorusOrbit G basis)) = _
    rw [one_mul, one_smul, FiniteMeasure.toMeasure_map]
    congr 1
    change (volume : Measure Plane).withDensity (fun x => ENNReal.ofReal |u x|) = _
    simp only [← Real.norm_eq_abs, ofReal_norm]
  have hCurrent : T.IsIntegerRectifiable :=
    A.isIntegerRectifiable_of_regular_planar_action T u D U.measurable_sheet hU.2 huOff huM hu hInt hControl
      (fun _ _ _ => rfl)
  have hMass : (T.control : Measure (TorusOrbit G basis)).real univ = ‖a‖ := by
    have hControlMass := congrArg ENNReal.toReal (A.planarQuotientMetricTwoCurrent_control_univ S)
    change (T.control : Measure (TorusOrbit G basis)).real univ = (S.control : Measure Plane).real univ at hControlMass
    rw [hControlMass, planarDensityMetricTwoCurrent_control_real_univ, L1.norm_eq_integral_norm, ← integral_indicator U.measurable_sheet]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' U.measurable_sheet).mp hv] with z hz
    by_cases hzD : z ∈ D
    · rw [huOn z hzD, indicator_of_mem hzD, hz hzD, Real.norm_eq_abs]
    · rw [huOff z hzD, abs_zero, indicator_of_notMem hzD]
  refine ⟨T, hCurrent, hMass, ?_⟩
  intro f π ρ
  change (∫ x, u x * f (p x) * planeWedge (fderiv ℝ (π ∘ p) x) (fderiv ℝ (ρ ∘ p) x)) = _
  unfold quotientPlanarDensityAction
  rw [← integral_indicator U.measurable_sheet]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' U.measurable_sheet).mp hv] with z hz
  by_cases hzD : z ∈ D
  · rw [huOn z hzD, indicator_of_mem hzD, hz hzD]
  · simp only [huOff z hzD, zero_mul]
    exact (indicator_of_notMem (show z ∉ U.sheet from hzD) _).symm

/-- An arbitrary regular planar filling can be realized by an intrinsic
integer-rectifiable two-current without increasing the area cost. -/
theorem exists_integerRectifiable_areaCurrent_of_regularPlanarFilling
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ U : PlanarIntegerSheetFilling, A.IsRegularPlanarFilling U →
      ∃ T : MetricTwoCurrent (TorusOrbit G basis), T.IsIntegerRectifiable ∧
        (T.control : Measure (TorusOrbit G basis)).real univ ≤ ‖U.density‖ ∧
        ∀ f π ρ, T.action f π ρ = A.quotientPlanarDensityAction U.sheet U.density f π ρ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro U hU
  obtain ⟨a, hMass, hAct⟩ := A.exists_projectedDensity_action_of_planarSheet U.sheet U.density U.measurable_sheet
    U.finite_area U.integer_density hU.1
  obtain ⟨V, b, hBounded, hVM, hVFin, hVInj, hVIm, hVInt, hVNorm, hVAct⟩ :=
    A.exists_bounded_planarFilling_representation_of_projectedDensity hEffective a
  let W : PlanarIntegerSheetFilling := ⟨V, hVM, hVFin, b, hVInt⟩
  obtain ⟨T, hT, hCtrl, hTAct⟩ :=
    A.exists_integerRectifiable_areaCurrent_of_bounded_regularPlanarFilling W hBounded ⟨hVInj, hVIm.subset⟩
  refine ⟨T, hT, hCtrl.le.trans (hVNorm.trans hMass.le), ?_⟩
  intro f π ρ
  rw [hTAct]
  exact (hVAct f π ρ).symm.trans (hAct f π ρ)

end MinMax.FlatTorus.AffineTorusAction
