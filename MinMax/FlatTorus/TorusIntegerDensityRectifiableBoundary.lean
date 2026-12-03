import MinMax.FlatTorus.CountableCarrierDensity
import MinMax.FlatTorus.IndicatorBoundaryCarrier
import MinMax.FlatTorus.TorusIntegerBoundaryDecomposition
import MinMax.FlatTorus.TorusIntegerRectifiableGroup
import MinMax.FlatTorus.TorusRectifiableLipschitzCover

/-! # Integer rectifiability of finite distributional boundaries on the torus -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal unitInterval

variable {basis : LatticeBasis}

private theorem rectifiable_loopUnion (D : SupportedLoopFamily (univ : Set (Torus basis))) :
    TorusArcRectifiableCarrier (⋃ j, range (D.loop j)) := by
  let _ := D.countable
  let A (j : Option D.Index) : Set (Torus basis) := j.elim ∅ (fun i => range (D.loop i))
  have hA (j : Option D.Index) : TorusArcRectifiableCarrier (A j) := by
    cases j with
    | none =>
      have hLip : LipschitzWith 0 (Path.refl (0 : Torus basis)) := LipschitzWith.const _
      exact (torusArcRectifiableCarrier_range_of_lipschitzPath _ hLip).mono (empty_subset _)
    | some i => exact torusArcRectifiableCarrier_range_of_lipschitzPath _ (D.lipschitz i)
  obtain ⟨e, he⟩ := exists_surjective_nat (Option D.Index)
  refine TorusArcRectifiableCarrier.of_ae_countable_cover (A ∘ e) (fun n => hA (e n)) ?_
  change (μH[1] : Measure (Torus basis)) ((⋃ j, range (D.loop j)) \ ⋃ n, A (e n)) = 0
  rw [he.iUnion_comp A]
  apply measure_mono_null _ (measure_empty : (μH[1] : Measure (Torus basis)) ∅ = 0)
  rintro q ⟨hq, hq'⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hq
  exact (hq' (mem_iUnion.mpr ⟨some j, hj⟩)).elim

/-- An integrable integer area density whose distributional boundary is a
finite vector measure has an integer rectifiable oriented boundary. -/
theorem exists_integerRectifiableOne_of_areaIntegerDensityBoundary
    (u : Lp ℝ 1 (latticeArea basis)) (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval U ω.val) :
    ∃ R : TorusIntegerRectifiableOne basis, R.toVectorMeasure = U := by
  obtain ⟨D, hD, hMass⟩ := exists_mass_additive_simpleLoopFamily_of_areaIntegerDensityBoundary u hu U hU
  let _ := D.countable
  let μ := (μH[1] : Measure (Torus basis))
  let S (j : D.Index) := range (D.loop j)
  let C := ⋃ j, S j
  let ν := μ.restrict C
  let M := carrierMultiplicity S
  obtain ⟨hC, hLength, hSum, _⟩ := D.variation_carrier_data hD hMass
  have hS (j : D.Index) : MeasurableSet (S j) := (isCompact_range (D.loop j).continuous).isClosed.measurableSet
  have hν : U.variation = ν.withDensity M :=
    hSum.trans (sum_restrict_eq_restrict_withDensity_carrierMultiplicity μ hS)
  have hLen : (∑' j, μ (S j)) < ∞ := by
    have h := measure_lt_top U.variation univ
    rw [hSum, Measure.sum_apply _ MeasurableSet.univ] at h
    simpa only [Measure.restrict_apply_univ] using h
  obtain ⟨g, hg, hgI, hgD, hgUnit, hgLoop⟩ := D.exists_common_unitDensity_of_mass_additive hD hMass
  have hOrient : IsTorusRectifiableOrientation C g := by
    refine ⟨hg, hgUnit, fun η w hwI hwD hwUnit => ?_⟩
    have hOverlap (j : D.Index) : ∀ᵐ q ∂μ, q ∈ S j ∩ range η.path → w q = g q ∨ w q = -g q := by
      apply (ae_restrict_iff' ((hS j).inter (isCompact_range η.path.continuous).isClosed.measurableSet)).mp
      let _ : IsFiniteMeasure (D.loopMeasure j).variation := ⟨D.variation_loopMeasure_lt_top j⟩
      have hgI' : Integrable g (D.loopMeasure j).variation :=
        Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall fun q => (hgUnit q).le)
      exact (ae_parallelogramDet_polar_eq_zero_on_common_torusPaths
        (D.initialLift j) η.initialLift (D.loop j) η.path (D.initialLift_coe j) η.projects
        (D.lipschitz j) η.lipschitz (D.simple j) η.injective.injOn hgI' hwI (hgLoop j) hwD).mono
        fun q hq => unit_eq_or_neg_of_parallelogramDet_eq_zero (hgUnit q) (hwUnit q) hq
    apply (ae_restrict_iff' (hC.inter (isCompact_range η.path.continuous).isClosed.measurableSet)).mpr
    filter_upwards [ae_all_iff.mpr hOverlap] with q hq hq'
    obtain ⟨j, hj⟩ := mem_iUnion.mp hq'.1
    exact hq j ⟨hj, hq'.2⟩
  let m (q : Torus basis) : ℤ := ⌊(M q).toReal⌋
  have hM : Measurable M := measurable_carrierMultiplicity hS
  have hm : Measurable m := Int.measurable_floor.comp (ENNReal.measurable_toReal.comp hM)
  have hfinite := ae_carrierMultiplicity_eq_card μ hS hLen
  have hTop : ∀ᵐ q ∂ν, M q < ∞ := by
    filter_upwards [hfinite] with q hq
    obtain ⟨k, hk⟩ := hq
    rw [show M q = (k.toFinset.card : ℝ≥0∞) from hk]
    exact ENNReal.natCast_lt_top _
  have hCast : (fun q => (M q).toReal • g q) =ᵐ[ν] fun q => (m q : ℝ) • g q := by
    filter_upwards [hfinite] with q hq
    obtain ⟨k, hk⟩ := hq
    simp only [m, show M q = (k.toFinset.card : ℝ≥0∞) from hk, ENNReal.toReal_natCast,
      Int.floor_natCast, Int.cast_natCast]
  have hI : Integrable (fun q => (M q).toReal • g q) ν := by
    rw [hν] at hgI
    exact (integrable_withDensity_iff_integrable_smul₀' hM.aemeasurable hTop).mp hgI
  let R : TorusIntegerRectifiableOne basis :=
    ⟨C, hC, hLength, rectifiable_loopUnion D, m, hm, g, hOrient, hI.congr hCast⟩
  refine ⟨R, ?_⟩
  change ν.withDensityᵥ (fun q => (m q : ℝ) • g q) = U
  rw [← WithDensityᵥEq.congr_ae hCast,
    withDensityᵥ_smul_eq_withDensityᵥ_withDensity' hM.aemeasurable hTop hI, ← hν, hgD]

end MinMax.FlatTorus
