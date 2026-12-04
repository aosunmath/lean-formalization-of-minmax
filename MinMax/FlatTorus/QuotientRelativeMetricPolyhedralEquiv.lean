import MinMax.FlatTorus.QuotientInvariantMetricCurrentSheets
import MinMax.FlatTorus.QuotientRelativePolyhedralMetricFaithful
import MinMax.FlatTorus.QuotientRelativePolyhedralMeasure
import MinMax.FlatTorus.QuotientMetricSegmentEndpoint

/-! # Faithfulness of relative metric actions on finite polyhedral chains -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem rectifiableMetricOneCurrent_action_eq_orientedSegmentSum
    (W : OrientedSegmentSum) (R : TorusIntegerRectifiableOne basis)
    (hR : R.toVectorMeasure = (signedSegmentSumToTorusPolyhedral basis W).val) :
    R.metricOneCurrent.action = signedSegmentSumToTorusMetricAction basis W := by
  obtain ⟨T, hT⟩ := exists_metricOneCurrent_signedSegmentSum (basis := basis) W
  suffices h : RepresentsTorusVectorMeasure T R.toVectorMeasure by
    exact (R.metricOneCurrent_represents.action_eq h).trans hT
  intro f π hπ
  rw [hT, hR]
  exact signedSegmentSumToTorusMetricAction_smooth W f π hπ

private theorem relativePolyhedral_zero_of_relative_metric_test_vanishing
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (W : OrientedSegmentSum) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ f, A.IsRelativeCoefficientTest f → ∀ π,
      A.quotientSegmentSumCurrentAction f π W = 0) → A.orientedSegmentSumToRelativePolyhedral W = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hVanish
  let V := signedSegmentSumToTorusPolyhedral basis W
  let B : torusPolyhedralOneChains basis := ∑ g : G, A.pushPolyhedralOneChain g V
  obtain ⟨R, hR⟩ := torusPolyhedralOneChains_le_integerRectifiable V.property
  obtain ⟨S, hS⟩ := torusPolyhedralOneChains_le_integerRectifiable B.property
  have hB : B.val = ∑ g : G, A.pushVectorMeasure g V.val := by
    change (torusPolyhedralOneChains basis).subtype (∑ g : G, A.pushPolyhedralOneChain g V) = _
    rw [map_sum]
    rfl
  have hInv (g : G) : A.pushVectorMeasure g S.toVectorMeasure = S.toVectorMeasure := by
    rw [hS, hB, map_sum]
    simp only [← A.pushVectorMeasure_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun k => A.pushVectorMeasure k V.val)
  have hPush (g : G) : ∃ Q : TorusIntegerRectifiableOne basis,
      Q.toVectorMeasure = A.pushVectorMeasure g R.toVectorMeasure := by
    rw [hR]
    exact torusPolyhedralOneChains_le_integerRectifiable (A.pushPolyhedralOneChain g V).property
  choose Q hQ using hPush
  have hSum : S.metricOneCurrent.action = ∑ g, (Q g).metricOneCurrent.action := by
    have hClass : S.toRectifiableMeasure = ∑ g, (Q g).toRectifiableMeasure := by
      apply Subtype.ext
      change (torusIntegerRectifiableOneMeasures basis).subtype S.toRectifiableMeasure =
        (torusIntegerRectifiableOneMeasures basis).subtype (∑ g, (Q g).toRectifiableMeasure)
      rw [map_sum]
      change S.toVectorMeasure = ∑ g, (Q g).toVectorMeasure
      simp only [hQ, hR, hS, hB]
    simpa only [map_sum, torusRectifiableToMetricAction_of_presentation] using
      congrArg (torusRectifiableToMetricAction basis) hClass
  have hRelative (f π : LipschitzTest (TorusOrbit G basis)) (hf : ∀ y ∈ A.quotientMirrorLocus, f y = 0) :
      (A.quotientRectifiableMetricOneCurrent S).action f π = 0 := by
    let q := torusOrbitProjection G basis
    let F := f.comp q A.lipschitzWith_orbitProjection
    let P := π.comp q A.lipschitzWith_orbitProjection
    have hRZero : R.metricOneCurrent.action F P = 0 := by
      rw [rectifiableMetricOneCurrent_action_eq_orientedSegmentSum W R hR,
        ← A.orientedSegmentSumToMetricAction_eq_torus_pullback W f π]
      exact hVanish f hf π
    have hSummand (g : G) : (Q g).metricOneCurrent.action F P = 0 := by
      rw [← A.metricOneCurrent_pushMetricOneCurrent_action_eq g R (Q g) (hQ g)]
      change R.metricOneCurrent.action (F.comp (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g))
        (P.comp (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g)) = 0
      have hF : F.comp (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g) =ᵐ[(R.metricOneCurrent.control : Measure (Torus basis))] F :=
        Filter.Eventually.of_forall fun x => congrArg f.toFun (A.torusOrbitProjection_affine g x)
      rw [R.metricOneCurrent.action_eq_of_ae_coefficient hF]
      rw [R.metricOneCurrent.action_eq_of_eqOn_open_coordinate F (ρ := P) isOpen_univ (fun _ _ => trivial)
        (fun x _ => congrArg π.toFun (A.torusOrbitProjection_affine g x))]
      exact hRZero
    change S.metricOneCurrent.action F P = 0
    rw [hSum, Finset.sum_apply, Finset.sum_apply]
    simp only [hSummand, Finset.sum_const_zero]
  have hReg := A.variation_regular_eq_zero_of_relative_metric_vanishing S hInv hRelative
  let C := A.orientedSegmentSumToRelativePolyhedral W
  have hClass : A.relativePolyhedralTransferOne C = torusPolyhedralOneChainModTwo basis B := by
    change A.relativePolyhedralTransferOne (A.projectRelativePolyhedralOne
      (orientedSegmentSumToPolyhedral basis W)) = _
    have hW : orientedSegmentSumToPolyhedral basis W = torusPolyhedralOneChainModTwo basis V := by
      have he : orientedSegmentSumToPolyhedral basis =
          (torusPolyhedralOneChainModTwo basis).comp (signedSegmentSumToTorusPolyhedral basis) := by
        apply Finsupp.addHom_ext
        intro ab n
        simp only [orientedSegmentSumToPolyhedral, signedSegmentSumToTorusPolyhedral,
          Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply]
        rfl
      exact DFunLike.congr_fun he W
    rw [hW, A.relativePolyhedralTransferOne_project, orbitPolyhedralTransfer]
    simp only [B, map_sum, A.pushPolyhedralOneChainModTwo_mk]
  let μ := torusPolyhedralModTwoVariation (A.relativePolyhedralTransferOne C)
  let F := torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus
  have hSing : μ Fᶜ = 0 := A.torusPolyhedralModTwoVariation_relativeTransfer_singular_eq_zero hEffective C
  have hμ : μ ≤ S.toVectorMeasure.variation := by
    rw [hS]
    exact torusPolyhedralModTwoVariation_le _ B hClass.symm
  have hF : MeasurableSet F := A.isOpen_regularOrbitLocus.measurableSet.preimage
    (continuous_torusOrbitProjection G basis).measurable
  have hμF : μ F = 0 := le_antisymm ((hμ F).trans_eq hReg) zero_le
  have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp <| by
    rw [← measure_add_measure_compl (μ := μ) hF, hμF, hSing, add_zero]
  have hTransfer : A.relativePolyhedralTransferOne C = 0 :=
    (torusPolyhedralModTwoVariation_eq_zero _).mp hμ0
  exact A.relativePolyhedralTransferOne_injective hEffective (by simpa only [map_zero] using hTransfer)

/-- For an effective finite affine action, the intrinsic signed segment
actions modulo doubles and relative vanishing determine the original
relative mod-two polyhedral chain. -/
theorem relativePolyhedralToMetricCurrent_injective
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Injective A.relativePolyhedralToMetricCurrent := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨S, R, hS, hVanish⟩ := A.exists_even_subtraction_relativeVanishing_of_metric_zero hEffective x hx
  have hDiff := A.relativePolyhedral_zero_of_relative_metric_test_vanishing hEffective (S - (2 : ℕ) • R) hVanish
  rw [map_sub, map_nsmul] at hDiff
  rwa [two_nsmul, A.add_self_relativePolyhedralOneChains, sub_zero, hS] at hDiff

/-- The two relative polyhedral current presentations are additively equivalent. -/
noncomputable def relativePolyhedralMetricCurrentEquiv
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.RelativePolyhedralOneChains ≃+ A.RelativeSegmentMetricCurrentClasses :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  AddEquiv.ofBijective A.relativePolyhedralToMetricCurrent
    ⟨A.relativePolyhedralToMetricCurrent_injective hEffective, A.surjective_relativePolyhedralToMetricCurrent⟩

/-- The relative polyhedral equivalence restricts to the intrinsic cycle
groups, with mirror endpoints omitted and interior cone endpoints retained. -/
noncomputable def relativePolyhedralMetricCycleEquiv
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativePolyhedralBoundaryOne.ker ≃+ A.relativeSegmentMetricEndpoint.ker := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let F : A.relativePolyhedralBoundaryOne.ker →+ A.relativeSegmentMetricEndpoint.ker :=
    { toFun := fun c => ⟨A.relativePolyhedralToMetricCurrent c.val,
        (A.relativeSegmentMetricEndpoint_relativePolyhedralToMetricCurrent c.val).trans c.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun c d => Subtype.ext (map_add _ c.val d.val) }
  apply AddEquiv.ofBijective F
  constructor
  · intro c d h
    apply Subtype.ext
    exact A.relativePolyhedralToMetricCurrent_injective hEffective (congrArg Subtype.val h)
  · rintro ⟨T, hT⟩
    obtain ⟨c, hc, he⟩ := A.exists_relativePolyhedralCycle_of_relativeSegmentMetricCycle T hT
    exact ⟨⟨c, hc⟩, Subtype.ext he⟩

end MinMax.FlatTorus.AffineTorusAction
