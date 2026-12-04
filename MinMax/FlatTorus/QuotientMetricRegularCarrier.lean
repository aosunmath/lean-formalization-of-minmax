import MinMax.FlatTorus.QuotientRectifiableMetricCurrent
import MinMax.FlatTorus.QuotientRelativeIntrinsicCycleMeasure

/-! # Metric representatives of regular quotient carriers -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A regular quotient carrier admits a unit-multiplicity oriented lift whose
intrinsic projected metric current is controlled by exactly the length measure
of the carrier. The reduction of the lift projects to the prescribed class. -/
theorem HasQuotientRegularCarrierClass.exists_rectifiableMetricRepresentative
    {x : Completion A.RelativePolyhedralOneChains} :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ {S : Set (TorusOrbit G basis)}, MeasurableSet S → A.HasQuotientRegularCarrierClass S x →
      ∃ R : TorusIntegerRectifiableOne basis,
        A.projectRelativePolyhedralOneCompletion R.modTwoClass = x ∧
        ((A.quotientRectifiableMetricOneCurrent R).control : Measure (TorusOrbit G basis)) =
          (μH[1] : Measure (TorusOrbit G basis)).restrict S := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro S hS hClass
  let q := torusOrbitProjection G basis
  let μ := (μH[1] : Measure (Torus basis))
  let ν := (μH[1] : Measure (TorusOrbit G basis))
  obtain ⟨hReg, hSL, γ, K, hγ, hNull⟩ := hClass.exists_lipschitz_cover A
  obtain ⟨F, hF, hFInj, hFImg, hLength, hRect⟩ := A.exists_borel_regularOrbit_sheet_rectifiable_lifts
  let V := q ⁻¹' S ∩ F
  have hq := (continuous_torusOrbitProjection G basis).measurable
  have hV : MeasurableSet V := (hS.preimage hq).inter hF
  have hVL : μ V < ∞ := (hLength S hS hReg).trans_lt hSL
  have hVR := hRect S hS hReg γ K hγ hNull
  have hVImg : q '' V = S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.1
    · intro hy
      obtain ⟨z, hz, rfl⟩ := (show y ∈ q '' F from hFImg.symm ▸ hReg hy)
      exact ⟨z, ⟨hy, hz⟩, rfl⟩
  obtain ⟨w, hw⟩ := hVR.exists_rectifiableOrientation hV
  let _ : IsFiniteMeasure (μ.restrict V) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let R : TorusIntegerRectifiableOne basis := ⟨V, hV, hVL, hVR, fun _ => 1,
    measurable_const, w, hw, by
      simp only [Int.cast_one, one_smul]
      exact Integrable.of_bound hw.measurable.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => (hw.unit z).le)⟩
  have hROdd : R.oddCarrier = V := by
    ext z
    simp [R, TorusIntegerRectifiableOne.oddCarrier, oddMultiplicityCarrier]
  have hNew : A.HasQuotientRegularCarrierClass S (A.projectRelativePolyhedralOneCompletion R.modTwoClass) :=
    ⟨V, R.modTwoClass, hV, hVL, hFInj.mono inter_subset_right, hVImg, hReg,
      hROdd ▸ R.modTwoClass_spec, rfl⟩
  refine ⟨R, hNew.unique A hClass, ?_⟩
  have hRVar : R.toVectorMeasure.variation = μ.restrict V := by
    rw [R.variation_toVectorMeasure]
    change (μ.restrict V).withDensity (fun _ => ((1 : ℤ).natAbs : ℝ≥0∞)) = _
    rw [show (fun _ : Torus basis => ((1 : ℤ).natAbs : ℝ≥0∞)) = 1 by ext; simp]
    exact withDensity_one
  rw [A.quotientRectifiableMetricOneCurrent_control R, hRVar]
  apply Measure.ext
  intro D hD
  rw [Measure.map_apply hq hD, Measure.restrict_apply (hD.preimage hq), Measure.restrict_apply hD]
  change μ (q ⁻¹' D ∩ (q ⁻¹' S ∩ F)) = ν (D ∩ S)
  rw [← inter_assoc, ← preimage_inter]
  exact hLength (D ∩ S) (hD.inter hS) (inter_subset_right.trans hReg)

/-- Every finite-mass relative cycle has a projected metric representative
whose length control realizes its precise relaxed mass bounds. -/
theorem exists_relativeCycle_rectifiableMetricRepresentative
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles)
    {B : ℝ} (hB : A.HasRelativePolyhedralMassBound x B) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ R : TorusIntegerRectifiableOne basis,
      A.projectRelativePolyhedralOneCompletion R.modTwoClass = x ∧
      ∀ D : ℝ, A.HasRelativePolyhedralMassBound x D ↔
        ((A.quotientRectifiableMetricOneCurrent R).control : Measure (TorusOrbit G basis)).real univ ≤ D := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨S, _, hS, hClass, _, _, _, _, hMass⟩ :=
    A.exists_intrinsic_quotientRelativeCycleCarrier hEffective x hx (hB.transfer A)
  obtain ⟨R, hR, hControl⟩ := hClass.exists_rectifiableMetricRepresentative A hS
  refine ⟨R, hR, fun D => ?_⟩
  rw [hControl, hMass D, measureReal_def, measureReal_def, Measure.restrict_apply_univ]

end MinMax.FlatTorus.AffineTorusAction
