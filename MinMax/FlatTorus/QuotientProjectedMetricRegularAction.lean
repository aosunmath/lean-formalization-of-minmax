import MinMax.FlatTorus.QuotientRectifiableMetricClasses
import MinMax.FlatTorus.QuotientRectifiableMetricSingleSheet

/-! # The regular support of projected relative metric actions -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Set MeasureTheory MinMax.MetricCurrent
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Relative tests on a projected rectifiable one-current see only its regular
restriction. The complementary contributions lie on mirrors or on finitely
many lifts of cone points. -/
theorem quotientRectifiableMetricOneCurrent_action_restrict_regularOrbit
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ f π, A.IsRelativeCoefficientTest f →
      (A.quotientRectifiableMetricOneCurrent (R.restrict
        (torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus)
        A.measurableSet_preimage_regularOrbitLocus)).action f π =
        (A.quotientRectifiableMetricOneCurrent R).action f π := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f π hf
  let q := torusOrbitProjection G basis
  let D := q ⁻¹' A.regularOrbitLocus
  let H := {g : G // g ≠ 1 ∧ 0 < LinearMap.det (A.linear g).toLinearMap}
  let E : Set (Torus basis) := ⋃ g : H, {p | A.smulHomeomorph g.val p = p}
  have hD : MeasurableSet D := A.measurableSet_preimage_regularOrbitLocus
  have hE : E.Finite := finite_iUnion fun g =>
    A.finite_fixedSet_of_det_pos_of_effective hEffective g.val g.property.1 g.property.2
  let _ : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff (Torus basis) zero_lt_one
  have hNullH : (μH[1] : Measure (Torus basis)) E = 0 := hE.countable.measure_zero _
  have hNull : R.toVectorMeasure.variation E = 0 := by
    rw [R.variation_toVectorMeasure]
    apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply hE.measurableSet]
    exact measure_mono_null inter_subset_left hNullH
  let F := E \ D
  have hF : MeasurableSet F := hE.measurableSet.diff hD
  have hZero : R.toVectorMeasure.restrict F = 0 := by
    apply VectorMeasure.ext
    intro S hS
    rw [VectorMeasure.restrict_apply _ hF hS, zero_apply]
    have hVarF : R.toVectorMeasure.variation F = 0 := measure_mono_null sdiff_subset hNull
    exact (VectorMeasure.variation_apply_eq_zero hF).mp hVarF _ inter_subset_right (hS.inter hF)
  have hRestrict : (R.restrict (D ∪ F) (hD.union hF)).toVectorMeasure =
      (R.restrict D hD).toVectorMeasure := by
    simp only [TorusIntegerRectifiableOne.toVectorMeasure_restrict]
    rw [R.toVectorMeasure.restrict_union disjoint_sdiff_right hD hF, hZero, add_zero]
  have hAct : (R.restrict (D ∪ F) (hD.union hF)).metricOneCurrent.action =
      (R.restrict D hD).metricOneCurrent.action := by
    have hRep := (R.restrict (D ∪ F) (hD.union hF)).metricOneCurrent_represents
    rw [hRestrict] at hRep
    exact hRep.action_eq (R.restrict D hD).metricOneCurrent_represents
  have hOutside (p : Torus basis) (hp : p ∉ D ∪ F) : q p ∈ A.quotientMirrorLocus := by
    simp only [mem_union, not_or] at hp
    obtain ⟨hpD, hpF⟩ := hp
    have hpE : p ∉ E := fun h => hpF ⟨h, hpD⟩
    change q p ∉ A.regularOrbitLocus at hpD
    rw [A.mem_regularOrbitLocus_torusOrbitProjection_iff] at hpD
    push Not at hpD
    obtain ⟨g, hFix, hNe⟩ := hpD
    rcases det_isometry_eq_one_or_neg_one (A.linear g) with hDet | hDet
    · have hPos : 0 < LinearMap.det (A.linear g).toLinearMap := hDet ▸ zero_lt_one
      exact (hpE (mem_iUnion.mpr ⟨⟨g, hNe, hPos⟩, hFix⟩)).elim
    · have hNeg : LinearMap.det (A.linear g).toLinearMap < 0 := hDet ▸ neg_one_lt_zero
      exact ⟨p, ⟨g, hNeg, hFix⟩, rfl⟩
  let b := f.comp q A.lipschitzWith_orbitProjection
  let c := π.comp q A.lipschitzWith_orbitProjection
  change (R.restrict D hD).metricOneCurrent.action b c = R.metricOneCurrent.action b c
  rw [← hAct]
  exact R.metricOneCurrent_restrict_action_eq (D ∪ F) (hD.union hF) b c
    (fun p hp => hf (q p) (hOutside p hp))

/-- A projected rectifiable relative current has a lift on any measurable
sheet of the regular orbits, with no increase in variation. -/
theorem exists_quotientRectifiableMetricOneCurrent_on_sheet [Fintype G]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R : TorusIntegerRectifiableOne basis) (F : Set (Torus basis))
    (hF : MeasurableSet F)
    (hInj : letI := A.torusMulAction; Set.InjOn (torusOrbitProjection G basis) F)
    (hImage : letI := A.torusMulAction; torusOrbitProjection G basis '' F = A.regularOrbitLocus) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ Q : TorusIntegerRectifiableOne basis, Q.carrier ⊆ F ∧
      Q.toVectorMeasure = (∑ g : G, A.pushVectorMeasure g R.toVectorMeasure).restrict F ∧
      Q.toVectorMeasure.variation.real univ ≤ R.toVectorMeasure.variation.real univ ∧
      ∀ f π, A.IsRelativeCoefficientTest f →
        (A.quotientRectifiableMetricOneCurrent Q).action f π =
          (A.quotientRectifiableMetricOneCurrent R).action f π := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let D (g : G) := A.smulHomeomorph g '' F
  have hD (g : G) : MeasurableSet (D g) := A.measurableSet_smulHomeomorph_image F hF g
  let P (g : G) := R.restrict (D g) (hD g)
  have hPartition := A.preimage_regularOrbitLocus_eq_iUnion_smul_sheet F hImage
  have hDisjoint := A.pairwise_disjoint_smul_sheet F hInj hImage
  choose S hPush hCarrier _ using fun g : G => A.exists_integerRectifiableOne_push_with_carrier g⁻¹ (P g)
  have hSub (g : G) : (S g).carrier ⊆ F := by
    rw [hCarrier g]
    rintro _ ⟨y, hy, rfl⟩
    have hyD : y ∈ D g := hy.2
    obtain ⟨z, hz, rfl⟩ := hyD
    change g⁻¹ • (g • z) ∈ F
    simpa only [inv_smul_smul] using hz
  let V := ∑ g : G, (S g).toRectifiableMeasure
  obtain ⟨Q₀, hQ₀⟩ := V.property
  let Q := Q₀.restrict F hF
  have hV : V.val = ∑ g : G, (S g).toVectorMeasure :=
    map_sum (torusIntegerRectifiableOneMeasures basis).subtype _ _
  have hQ : Q.toVectorMeasure = ∑ g : G, (S g).toVectorMeasure := by
    rw [TorusIntegerRectifiableOne.toVectorMeasure_restrict, hQ₀, hV]
    change (VectorMeasure.restrictGm F) (∑ g : G, (S g).toVectorMeasure) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro g _
    change (S g).toVectorMeasure.restrict F = _
    rw [← TorusIntegerRectifiableOne.toVectorMeasure_restrict _ _ hF]
    change ((μH[1] : Measure (Torus basis)).restrict ((S g).carrier ∩ F)).withDensityᵥ _ = _
    rw [inter_eq_left.mpr (hSub g)]
    rfl
  refine ⟨Q, inter_subset_right, ?_, ?_, ?_⟩
  · have hAff (g : G) : (S g).toVectorMeasure =
        (A.pushVectorMeasure g⁻¹ R.toVectorMeasure).restrict F := by
      rw [hPush g]
      change A.pushVectorMeasure g⁻¹ (R.restrict (D g) (hD g)).toVectorMeasure = _
      rw [TorusIntegerRectifiableOne.toVectorMeasure_restrict, A.pushVectorMeasure_restrict_image _ _ (hD g)]
      have hSet : A.smulHomeomorph g⁻¹ '' D g = F := by
        change A.smulHomeomorph g⁻¹ '' (A.smulHomeomorph g '' F) = F
        rw [image_image, show (fun z => A.smulHomeomorph g⁻¹ (A.smulHomeomorph g z)) =
          id from funext (fun z => inv_smul_smul g z), image_id]
      rw [hSet]
    rw [hQ]
    simp_rw [hAff]
    calc
      _ = ∑ g : G, (A.pushVectorMeasure g R.toVectorMeasure).restrict F :=
        Equiv.sum_comp (Equiv.inv G) (fun g => (A.pushVectorMeasure g R.toVectorMeasure).restrict F)
      _ = _ := (map_sum (VectorMeasure.restrictGm F) _ _).symm
  · have hEach (g : G) : (S g).toVectorMeasure.variation univ = R.toVectorMeasure.variation (D g) := by
      rw [hPush g, A.variation_pushVectorMeasure,
        Measure.map_apply (A.smulHomeomorph g⁻¹).continuous.measurable MeasurableSet.univ, preimage_univ]
      change (R.restrict (D g) (hD g)).toVectorMeasure.variation univ = _
      rw [TorusIntegerRectifiableOne.toVectorMeasure_restrict, VectorMeasure.variation_restrict (hD g),
        Measure.restrict_apply_univ]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [hQ]
    calc
      _ ≤ ∑ g : G, (S g).toVectorMeasure.variation univ := by
        simpa only [Measure.finsetSum_apply] using
          VectorMeasure.variation_finsetSum_le Finset.univ (fun g : G => (S g).toVectorMeasure) univ
      _ = R.toVectorMeasure.variation (⋃ g : G, D g) := by
        simp only [hEach]
        rw [measure_iUnion hDisjoint hD, tsum_fintype]
      _ ≤ R.toVectorMeasure.variation univ := measure_mono (subset_univ _)
  · intro f π hf
    have hQV : Q.toRectifiableMeasure = V := Subtype.ext (hQ.trans hV.symm)
    have hAct := congrArg A.quotientRectifiableToMetricAction hQV
    simp only [V, map_sum, A.quotientRectifiableToMetricAction_of_presentation] at hAct
    have hSplit := (A.quotient_restrict_regularOrbit_action_eq_sum_transports R F hF
      hPartition hDisjoint S hSub hPush).2
    exact (congrFun (congrFun (hAct.trans hSplit.symm) f) π).trans
      (A.quotientRectifiableMetricOneCurrent_action_restrict_regularOrbit hEffective R f π hf)

end MinMax.FlatTorus.AffineTorusAction
