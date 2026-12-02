import MinMax.FlatTorus.TorusRectifiableArcStepRestriction
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # Speed density of the variation in a torus arc parameter -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The parameter variation of an embedded torus arc integrates its speed
over the selected real parameters. -/
theorem torusArcParameterVariation_apply_eq_lintegral_speed
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    {S : Set I} (hS : MeasurableSet S) :
    torusArcParameterVariation x γ hx S =
      ∫⁻ t in ((Subtype.val '' S) ∩ Ioo (0 : ℝ) 1),
        ‖planePathVelocity (liftTorusPath basis x γ hx) t‖ₑ := by
  have hImg := (γ.continuous.isClosedEmbedding hInj).measurableEmbedding.measurableSet_image' hS
  have hPre := hImg.preimage γ.extend.continuous.measurable
  rw [torusArcParameterVariation_apply x γ hx hInj,
    variation_torusPathVectorMeasure_eq_map_speed x γ hx hγ hInj.injOn,
    Measure.map_apply γ.extend.continuous.measurable hImg, withDensity_apply _ hPre, Measure.restrict_restrict hPre]
  have hSet : γ.extend ⁻¹' (γ '' S) ∩ Ioo (0 : ℝ) 1 = (Subtype.val '' S) ∩ Ioo (0 : ℝ) 1 := by
    ext t
    refine and_congr_left fun ht => ?_
    have hProj : γ.extend t = γ (⟨t, Ioo_subset_Icc_self ht⟩ : I) := by
      change γ (projIcc 0 1 zero_le_one t) = _
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
    constructor
    · rintro ⟨s, hs, he⟩
      change γ s = γ.extend t at he
      rw [hProj] at he
      exact ⟨s, hs, congrArg Subtype.val (hInj he)⟩
    · rintro ⟨s, hs, he⟩
      change γ.extend t ∈ γ '' S
      rw [hProj]
      exact ⟨s, hs, congrArg γ (Subtype.ext he)⟩
  rw [hSet]

/-- Arc variation in the parameter is absolutely continuous with respect
to Lebesgue measure on the unit interval. -/
theorem torusArcParameterVariation_absolutelyContinuous
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ) :
    torusArcParameterVariation x γ hx ≪ (volume : Measure I) := by
  intro S hS
  let T := toMeasurable (volume : Measure I) S
  have hNull : (volume : Measure ℝ) (Subtype.val '' T) = 0 := by
    rw [← unitInterval.volume_apply, measure_toMeasurable]
    exact hS
  have hZero : torusArcParameterVariation x γ hx T = 0 := by
    rw [torusArcParameterVariation_apply_eq_lintegral_speed x γ hx hγ hInj (measurableSet_toMeasurable _ _)]
    have hRestrict : (volume : Measure ℝ).restrict (Subtype.val '' T ∩ Ioo 0 1) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_left hNull)
    rw [hRestrict, lintegral_zero_measure]
  exact measure_mono_null (subset_toMeasurable _ _) hZero

/-- A measurable parameter set carrying every nonzero velocity in the
interior carries all of an embedded arc's parameter variation. -/
theorem torusArcParameterVariation_compl_eq_zero_of_velocity_covered
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    {S : Set I} (hS : MeasurableSet S)
    (hCover : ∀ t ∈ Ioo (0 : ℝ) 1, planePathVelocity (liftTorusPath basis x γ hx) t ≠ 0 →
      projIcc 0 1 zero_le_one t ∈ S) : torusArcParameterVariation x γ hx Sᶜ = 0 := by
  rw [torusArcParameterVariation_apply_eq_lintegral_speed x γ hx hγ hInj hS.compl]
  apply setLIntegral_eq_zero (unitInterval.measurableEmbedding_coe.measurableSet_image' hS.compl |>.inter measurableSet_Ioo)
  rintro t ⟨⟨u, hu, rfl⟩, ht⟩
  have hZero : planePathVelocity (liftTorusPath basis x γ hx) (u : ℝ) = 0 := by
    by_contra hn
    have h := hCover (u : ℝ) ht hn
    rw [projIcc_of_mem zero_le_one u.property] at h
    exact hu h
  simp only [hZero, enorm_zero, Pi.zero_apply]

end MinMax.FlatTorus
