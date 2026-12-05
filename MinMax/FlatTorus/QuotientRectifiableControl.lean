import MinMax.FlatTorus.MetricCurrentIntegerCoordinateBorel
import MinMax.FlatTorus.QuotientRectifiableSheetRepresentation

/-! # Rectifiable control and intrinsic integrality on the orbit quotient -/

namespace MinMax.MetricCurrent

open Filter MeasureTheory Set
open scoped NNReal

/-- The control is absolutely continuous with respect to Hausdorff length
and concentrated on countably many Lipschitz images of real parameter sets. -/
def MetricOneCurrent.HasRectifiableControl
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : MetricOneCurrent X) : Prop :=
  (T.control : Measure X) ≪ (μH[1] : Measure X) ∧
    ∃ (φ : ℕ → ℝ → X) (D : ℕ → Set ℝ) (K : ℕ → ℝ≥0),
      (∀ n, LipschitzOnWith (K n) (φ n) (D n)) ∧
      ∀ᵐ x ∂(T.control : Measure X), x ∈ ⋃ n, φ n '' D n

/-- A metric one-current with rectifiable control and integer real-coordinate
weights on open restrictions, expressed using coordinates into the unit
interval. -/
def MetricOneCurrent.IsIntegerRectifiable
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : MetricOneCurrent X) : Prop :=
  T.HasRectifiableControl ∧ T.HasIntegerIntervalCoordinates

end MinMax.MetricCurrent

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A projected torus representative carried by a Borel sheet preserving
Hausdorff length has rectifiable intrinsic control. -/
theorem projected_current_hasRectifiableControl_of_regular_sheet
    (R : TorusIntegerRectifiableOne basis) (F : Set (Torus basis)) (hR : R.carrier ⊆ F) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    torusOrbitProjection G basis '' F ⊆ A.regularOrbitLocus →
    (∀ E : Set (TorusOrbit G basis), MeasurableSet E → E ⊆ A.regularOrbitLocus →
      (μH[1] : Measure (Torus basis)) (torusOrbitProjection G basis ⁻¹' E ∩ F) =
        (μH[1] : Measure (TorusOrbit G basis)) E) →
    (A.quotientRectifiableMetricOneCurrent R).HasRectifiableControl := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hFRegular hFLength
  let q := torusOrbitProjection G basis
  have hq : LipschitzWith 1 q := A.lipschitzWith_orbitProjection
  let μ := R.toVectorMeasure.variation
  let ν := (μH[1] : Measure (TorusOrbit G basis))
  let η := (μH[1] : Measure (Torus basis))
  have hAC : μ ≪ η.restrict R.carrier := by
    change R.toVectorMeasure.variation ≪ η.restrict R.carrier
    rw [R.variation_toVectorMeasure]
    exact withDensity_absolutelyContinuous _ _
  have hControl : ((A.quotientRectifiableMetricOneCurrent R).control : Measure (TorusOrbit G basis)) = μ.map q :=
    A.quotientRectifiableMetricOneCurrent_control R
  constructor
  · rw [hControl]
    intro E hE
    let B := toMeasurable ν E
    have hB : MeasurableSet B := measurableSet_toMeasurable ν E
    have hZero : ν B = 0 := (measure_toMeasurable E).trans hE
    apply measure_mono_null (subset_toMeasurable ν E)
    rw [Measure.map_apply hq.continuous.measurable hB]
    apply hAC
    rw [Measure.restrict_apply (hB.preimage hq.continuous.measurable)]
    have hE' : ν (B ∩ A.regularOrbitLocus) = 0 := measure_mono_null inter_subset_left hZero
    have hLift : η (q ⁻¹' (B ∩ A.regularOrbitLocus) ∩ F) = 0 :=
      (hFLength _ (hB.inter A.isOpen_regularOrbitLocus.measurableSet) inter_subset_right).trans hE'
    refine measure_mono_null (fun x hx => ?_) hLift
    exact ⟨⟨hx.1, hFRegular (mem_image_of_mem q (hR hx.2))⟩, hR hx.2⟩
  · obtain ⟨γ, hCover⟩ := R.rectifiable
    let E := ⋃ n, q '' range (γ n).path
    have hE : MeasurableSet E := MeasurableSet.iUnion fun n =>
      ((isCompact_range (γ n).path.continuous).image hq.continuous).isClosed.measurableSet
    have hAE : ∀ᵐ x ∂μ, q x ∈ E := by
      apply ae_iff.mpr
      have hPre : MeasurableSet (q ⁻¹' Eᶜ) := hE.compl.preimage hq.continuous.measurable
      show μ (q ⁻¹' Eᶜ) = 0
      apply hAC
      rw [Measure.restrict_apply hPre]
      have hSubset : q ⁻¹' Eᶜ ∩ R.carrier ⊆ R.carrier \ ⋃ n, range (γ n).path := by
        intro x hx
        refine ⟨hx.2, ?_⟩
        intro hIn
        obtain ⟨n, hn⟩ := mem_iUnion.mp hIn
        exact hx.1 (mem_iUnion.mpr ⟨n, mem_image_of_mem q hn⟩)
      exact measure_mono_null hSubset hCover
    let β (n : ℕ) : ℝ → TorusOrbit G basis := q ∘ (γ n).path ∘ projIcc 0 1 zero_le_one
    have hβ (n : ℕ) : LipschitzWith (γ n).lipConstant (β n) := by
      simpa only [β, one_mul, mul_one] using hq.comp ((γ n).lipschitz.comp
        (LipschitzWith.projIcc zero_le_one))
    refine ⟨β, fun _ => Icc 0 1, fun n => (γ n).lipConstant, fun n => (hβ n).lipschitzOnWith, ?_⟩
    rw [hControl]
    filter_upwards [(ae_map_iff hq.continuous.measurable.aemeasurable hE).mpr hAE] with y hy
    obtain ⟨n, ⟨x, ⟨t, rfl⟩, rfl⟩⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨n, (t : ℝ), t.property, ?_⟩
    exact congrArg (fun s : I => q ((γ n).path s)) (projIcc_of_mem zero_le_one t.property)

/-- Every projected rectifiable current has a relative representative with
rectifiable intrinsic control of no greater total mass. -/
theorem exists_relative_projected_current_hasRectifiableControl
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ W : TorusIntegerRectifiableOne basis,
      (A.quotientRectifiableMetricOneCurrent W).HasRectifiableControl ∧
      ((A.quotientRectifiableMetricOneCurrent W).control : Measure (TorusOrbit G basis)).real univ ≤
        R.toVectorMeasure.variation.real univ ∧
      ∀ f π, A.IsRelativeCoefficientTest f →
        (A.quotientRectifiableMetricOneCurrent W).action f π =
          (A.quotientRectifiableMetricOneCurrent R).action f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨F, hF, hFInj, hFImage, _, _, hFLength, _⟩ := A.exists_borel_regularOrbit_sheet_partition
  obtain ⟨W, hW, hMass, hAction⟩ :=
    A.exists_rectifiable_on_regular_sheet_with_same_relative_action hEffective R F hF hFInj hFImage
  refine ⟨W, A.projected_current_hasRectifiableControl_of_regular_sheet W F hW hFImage.subset hFLength, ?_, hAction⟩
  let q := torusOrbitProjection G basis
  have hq : Measurable q := (continuous_torusOrbitProjection G basis).measurable
  rw [A.quotientRectifiableMetricOneCurrent_control, measureReal_def]
  change ((Measure.map q W.toVectorMeasure.variation) univ).toReal ≤ _
  rw [Measure.map_apply hq MeasurableSet.univ, preimage_univ]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hMass

end MinMax.FlatTorus.AffineTorusAction
