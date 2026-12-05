import MinMax.FlatTorus.QuotientHausdorffNullPullback
import MinMax.FlatTorus.QuotientProjectedIntegerCoordinates

/-! # Intrinsic rectifiability of projected torus currents -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The original quotient pushforward of an integer-rectifiable torus
current has rectifiable control and integer interval weights, including
when its support meets the mirrors. -/
theorem quotientRectifiableMetricOneCurrent_isIntegerRectifiable (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (A.quotientRectifiableMetricOneCurrent R).IsIntegerRectifiable := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  have hq : LipschitzWith 1 q := A.lipschitzWith_orbitProjection
  let μ := R.toVectorMeasure.variation
  let η := (μH[1] : Measure (Torus basis))
  have hAC : μ ≪ η.restrict R.carrier := by
    change R.toVectorMeasure.variation ≪ η.restrict R.carrier
    rw [R.variation_toVectorMeasure]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨⟨?_, ?_⟩, A.quotientRectifiableMetricOneCurrent_hasIntegerIntervalCoordinates R⟩
  · rw [A.quotientRectifiableMetricOneCurrent_control]
    apply Measure.AbsolutelyContinuous.mk
    intro E hE hNull
    rw [Measure.map_apply hq.continuous.measurable hE]
    exact (hAC.trans Measure.restrict_le_self.absolutelyContinuous)
      (A.hausdorffMeasure_preimage_orbitProjection_eq_zero E hNull)
  · obtain ⟨γ, hCover⟩ := R.rectifiable
    let E := ⋃ n, q '' range (γ n).path
    have hE : MeasurableSet E := MeasurableSet.iUnion fun n =>
      ((isCompact_range (γ n).path.continuous).image hq.continuous).isClosed.measurableSet
    have hAE : ∀ᵐ x ∂μ, q x ∈ E := by
      apply ae_iff.mpr
      change μ (q ⁻¹' Eᶜ) = 0
      apply hAC
      rw [Measure.restrict_apply (hE.compl.preimage hq.continuous.measurable)]
      apply measure_mono_null _ hCover
      rintro x ⟨hx, hR⟩
      refine ⟨hR, ?_⟩
      intro hArc
      obtain ⟨n, hn⟩ := mem_iUnion.mp hArc
      exact hx (mem_iUnion.mpr ⟨n, mem_image_of_mem q hn⟩)
    let β (n : ℕ) : ℝ → TorusOrbit G basis := q ∘ (γ n).path ∘ projIcc 0 1 zero_le_one
    have hβ (n : ℕ) : LipschitzWith (γ n).lipConstant (β n) := by
      simpa only [β, one_mul, mul_one] using hq.comp ((γ n).lipschitz.comp
        (LipschitzWith.projIcc zero_le_one))
    refine ⟨β, fun _ => Icc 0 1, fun n => (γ n).lipConstant, fun n => (hβ n).lipschitzOnWith, ?_⟩
    rw [A.quotientRectifiableMetricOneCurrent_control]
    filter_upwards [(ae_map_iff hq.continuous.measurable.aemeasurable hE).mpr hAE] with y hy
    obtain ⟨n, ⟨x, ⟨t, rfl⟩, rfl⟩⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨n, (t : ℝ), t.property, ?_⟩
    exact congrArg (fun s : I => q ((γ n).path s)) (projIcc_of_mem zero_le_one t.property)

end MinMax.FlatTorus.AffineTorusAction
