import MinMax.FlatTorus.AffineRectifiableCurrentPush
import MinMax.FlatTorus.QuotientIntrinsicRegularPart
import MinMax.FlatTorus.QuotientPerimeterPlanarSheets
import MinMax.FlatTorus.QuotientRectifiableMetricClasses
import MinMax.FlatTorus.QuotientRectifiableMetricSingleSheet

/-! # Rectifiable quotient representatives on a single regular sheet -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

local instance : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
  Measure.nullSingletonClass_hausdorff _ (by norm_num)

/-- The preimage of a finite subset under a finite-group orbit projection
is finite. -/
theorem finite_preimage_torusOrbitProjection {E : letI := A.torusMulAction; Set (TorusOrbit G basis)} :
    letI := A.torusMulAction
    E.Finite → (torusOrbitProjection G basis ⁻¹' E).Finite := by
  let _ := A.torusMulAction
  intro hE
  let q := torusOrbitProjection G basis
  have hFiber (y : TorusOrbit G basis) : (q ⁻¹' {y}).Finite := by
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective y
    have heq : q ⁻¹' {q x} = MulAction.orbit G x := by
      ext z
      rw [mem_preimage, mem_singleton_iff]
      exact (MulAction.orbitRel.Quotient.mem_orbit (G := G)).symm
    change (q ⁻¹' {q x}).Finite
    rw [heq]
    exact Finite.finite_mulAction_orbit x
  have hUnion : q ⁻¹' E = ⋃ y ∈ E, q ⁻¹' {y} := by
    ext x
    simp
  rw [hUnion]
  exact hE.biUnion fun y _ => hFiber y

/-- For relative coefficient tests a projected torus current may be
restricted to the regular preimage before projecting. -/
theorem quotientRectifiableMetricOneCurrent_restrict_regular_action_eq
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ f π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest f →
      (A.quotientRectifiableMetricOneCurrent
        (R.restrict _ A.measurableSet_preimage_regularOrbitLocus)).action f π =
      (A.quotientRectifiableMetricOneCurrent R).action f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f π hf
  let q := torusOrbitProjection G basis
  let P := q ⁻¹' A.regularOrbitLocus
  let B := q ⁻¹' A.quotientMirrorLocusᶜ
  let C := q ⁻¹' A.quotientConeLocus
  have hP : MeasurableSet P := A.measurableSet_preimage_regularOrbitLocus
  have hB : MeasurableSet B := A.isClosed_quotientMirrorLocus.measurableSet.compl.preimage
    A.lipschitzWith_orbitProjection.continuous.measurable
  have hCFin : C.Finite := A.finite_preimage_torusOrbitProjection (A.finite_quotientConeLocus hEffective)
  have hC : MeasurableSet C := hCFin.measurableSet
  have hDis : Disjoint P C := disjoint_left.mpr fun _ hp hc => hc.1 hp
  have hDecomp : B = P ∪ C := by
    ext x
    change q x ∉ A.quotientMirrorLocus ↔
      q x ∈ A.regularOrbitLocus ∨ (q x ∉ A.regularOrbitLocus ∧ q x ∉ A.quotientMirrorLocus)
    constructor
    · intro hx
      by_cases hr : q x ∈ A.regularOrbitLocus
      · exact Or.inl hr
      · exact Or.inr ⟨hr, hx⟩
    · rintro (hr | hcone)
      · exact fun hm => A.quotientMirrorLocus_subset_compl_regularOrbitLocus hm hr
      · exact hcone.2
  have hCV : R.toVectorMeasure.variation C = 0 := by
    rw [R.variation_toVectorMeasure]
    exact (withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      (hCFin.countable.measure_zero (μH[1] : Measure (Torus basis)))
  have hZero : R.toVectorMeasure.restrict C = 0 := by
    apply VectorMeasure.ext
    intro S hS
    rw [VectorMeasure.restrict_apply _ hC hS]
    have hz := measure_mono_null (μ := R.toVectorMeasure.variation)
      (inter_subset_right : S ∩ C ⊆ C) hCV
    simpa [hz] using R.toVectorMeasure.enorm_measure_le_variation (S ∩ C)
  have hSame : (R.restrict P hP).toRectifiableMeasure = (R.restrict B hB).toRectifiableMeasure := by
    apply Subtype.ext
    change (R.restrict P hP).toVectorMeasure = (R.restrict B hB).toVectorMeasure
    rw [TorusIntegerRectifiableOne.toVectorMeasure_restrict,
      TorusIntegerRectifiableOne.toVectorMeasure_restrict, hDecomp,
      R.toVectorMeasure.restrict_union hDis hP hC, hZero, add_zero]
  have hAction := congrArg A.quotientRectifiableToMetricAction hSame
  rw [A.quotientRectifiableToMetricAction_of_presentation,
    A.quotientRectifiableToMetricAction_of_presentation] at hAction
  calc
    _ = (A.quotientRectifiableMetricOneCurrent (R.restrict B hB)).action f π :=
      congrFun (congrFun hAction f) π
    _ = _ := R.metricOneCurrent_restrict_action_eq B hB _ _ (fun x hx => hf (q x) (by simpa [B] using hx))

private theorem exists_rectifiable_on_sheet_of_partition
    (R : TorusIntegerRectifiableOne basis) (P F : Set (Torus basis))
    (hP : MeasurableSet P) (hF : MeasurableSet F) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    P = (⋃ g : G, A.smulHomeomorph g '' F) →
    Pairwise (Disjoint on fun g : G => A.smulHomeomorph g '' F) →
    ∃ W : TorusIntegerRectifiableOne basis, W.carrier ⊆ F ∧
      W.toVectorMeasure.variation univ ≤ R.toVectorMeasure.variation univ ∧
      (A.quotientRectifiableMetricOneCurrent W).action =
        (A.quotientRectifiableMetricOneCurrent (R.restrict P hP)).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hPartition hDis
  let D (g : G) := A.smulHomeomorph g '' F
  have hD (g : G) : MeasurableSet (D g) := A.measurableSet_smulHomeomorph_image F hF g
  choose S hSPush hSImage _ using fun g : G =>
    A.exists_integerRectifiableOne_push_with_carrier g⁻¹ (R.restrict (D g) (hD g))
  have hSCarrier (g : G) : (S g).carrier ⊆ F := by
    rw [hSImage g]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hz.2
    change g⁻¹ • (g • x) ∈ F
    simpa only [inv_smul_smul] using hx
  obtain ⟨V, hV⟩ := (∑ g, (S g).toRectifiableMeasure).property
  let W := V.restrict F hF
  have hVec : V.toVectorMeasure = ∑ g, (S g).toVectorMeasure := by
    calc
      _ = ((∑ g, (S g).toRectifiableMeasure).val) := hV
      _ = _ := map_sum (torusIntegerRectifiableOneMeasures basis).subtype _ _
  have hSRestrict (g : G) : (S g).toVectorMeasure.restrict F = (S g).toVectorMeasure := by
    rw [← TorusIntegerRectifiableOne.toVectorMeasure_restrict _ _ hF]
    unfold TorusIntegerRectifiableOne.toVectorMeasure
    change ((μH[1] : Measure (Torus basis)).restrict ((S g).carrier ∩ F)).withDensityᵥ _ = _
    rw [inter_eq_left.mpr (hSCarrier g)]
    rfl
  have hWVec : W.toVectorMeasure = ∑ g, (S g).toVectorMeasure := by
    change (V.restrict F hF).toVectorMeasure = _
    rw [TorusIntegerRectifiableOne.toVectorMeasure_restrict, hVec]
    apply VectorMeasure.ext
    intro E hE
    rw [VectorMeasure.restrict_apply _ hF hE]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro g _
    rw [← VectorMeasure.restrict_apply _ hF hE, hSRestrict g]
  have hVar : W.toVectorMeasure.variation ≤ ∑ g, (S g).toVectorMeasure.variation := by
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro E hE
    rw [hWVec, Measure.finsetSum_apply]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun g _ =>
      VectorMeasure.enorm_measure_le_variation _ _)
  have hSVar (g : G) : (S g).toVectorMeasure.variation univ = R.toVectorMeasure.variation (D g) := by
    rw [hSPush g, A.variation_pushVectorMeasure, Measure.map_apply
      (A.smulHomeomorph g⁻¹).continuous.measurable MeasurableSet.univ, preimage_univ,
      TorusIntegerRectifiableOne.toVectorMeasure_restrict, VectorMeasure.variation_restrict (hD g),
      Measure.restrict_apply_univ]
  have hMass : W.toVectorMeasure.variation univ ≤ R.toVectorMeasure.variation univ := by
    refine (hVar univ).trans ?_
    rw [Measure.finsetSum_apply]
    simp_rw [hSVar]
    have hUnion : R.toVectorMeasure.variation (⋃ g, D g) = ∑ g, R.toVectorMeasure.variation (D g) := by
      simpa only [Finset.mem_univ, iUnion_true] using
        (measure_biUnion_finset (μ := R.toVectorMeasure.variation) (s := Finset.univ)
          (fun i _ j _ hij => hDis hij) (fun g _ => hD g))
    rw [← hUnion]
    exact measure_mono (subset_univ _)
  refine ⟨W, inter_subset_right, hMass, ?_⟩
  have hWS : W.toRectifiableMeasure = ∑ g, (S g).toRectifiableMeasure := by
    apply Subtype.ext
    change W.toVectorMeasure = (torusIntegerRectifiableOneMeasures basis).subtype _
    rw [map_sum]
    exact hWVec
  have hFold := congrArg A.quotientRectifiableToMetricAction hWS
  simp only [map_sum, A.quotientRectifiableToMetricAction_of_presentation] at hFold
  have hSplit : (R.restrict P hP).metricOneCurrent.action = ∑ g, (R.restrict (D g) (hD g)).metricOneCurrent.action := by
    have hs (E : Set (Torus basis)) (hE : MeasurableSet E) (he : P = E) :
        (R.restrict P hP).metricOneCurrent.action = (R.restrict E hE).metricOneCurrent.action := by
      subst E
      rfl
    exact (hs _ _ hPartition).trans (R.metricOneCurrent_restrict_iUnion_action_eq_sum D hD hDis)
  funext f π
  rw [congrFun (congrFun hFold f) π]
  let q := torusOrbitProjection G basis
  let hq := A.lipschitzWith_orbitProjection
  change (∑ g, (A.quotientRectifiableMetricOneCurrent (S g)).action) f π =
    (R.restrict P hP).metricOneCurrent.action (f.comp q hq) (π.comp q hq)
  rw [congrFun (congrFun hSplit (f.comp q hq)) (π.comp q hq)]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro g _
  exact congrFun (congrFun (A.quotientMetricOneCurrent_action_eq_of_inverse_push g
    (R.restrict (D g) (hD g)) (S g) (hSPush g)) f) π

/-- Fold the regular part of a projected current onto a Borel sheet without
increasing variation or changing its relative test action. -/
theorem exists_rectifiable_on_regular_sheet_with_same_relative_action
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R : TorusIntegerRectifiableOne basis) (F : Set (Torus basis)) (hF : MeasurableSet F) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    InjOn (torusOrbitProjection G basis) F →
    torusOrbitProjection G basis '' F = A.regularOrbitLocus →
    ∃ W : TorusIntegerRectifiableOne basis, W.carrier ⊆ F ∧
      W.toVectorMeasure.variation univ ≤ R.toVectorMeasure.variation univ ∧
      ∀ f π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest f →
        (A.quotientRectifiableMetricOneCurrent W).action f π =
        (A.quotientRectifiableMetricOneCurrent R).action f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hInj hImage
  obtain ⟨W, hW, hMass, hAction⟩ := A.exists_rectifiable_on_sheet_of_partition R _ F
    A.measurableSet_preimage_regularOrbitLocus hF
    (A.preimage_regularOrbitLocus_eq_iUnion_smul_sheet F hImage)
    (A.pairwise_disjoint_smul_sheet F hInj hImage)
  exact ⟨W, hW, hMass, fun f π hf => (congrFun (congrFun hAction f) π).trans
    (A.quotientRectifiableMetricOneCurrent_restrict_regular_action_eq hEffective R f π hf)⟩

/-- If a current is carried over an injective regular partial sheet, fold
it onto that sheet while preserving all Lipschitz test actions. -/
theorem exists_rectifiable_on_regular_partial_sheet_with_same_action
    (R : TorusIntegerRectifiableOne basis) (F : Set (Torus basis)) (hF : MeasurableSet F) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    InjOn (torusOrbitProjection G basis) F →
    torusOrbitProjection G basis '' F ⊆ A.regularOrbitLocus →
    R.carrier ⊆ torusOrbitProjection G basis ⁻¹' (torusOrbitProjection G basis '' F) →
    ∃ W : TorusIntegerRectifiableOne basis, W.carrier ⊆ F ∧
      W.toVectorMeasure.variation univ ≤ R.toVectorMeasure.variation univ ∧
      (A.quotientRectifiableMetricOneCurrent W).action = (A.quotientRectifiableMetricOneCurrent R).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hInj hSub hCarrier
  let q := torusOrbitProjection G basis
  let P := q ⁻¹' (q '' F)
  have hPartition : P = ⋃ g : G, A.smulHomeomorph g '' F := by
    ext x
    constructor
    · rintro ⟨y, hyF, hyq⟩
      have hOrbit : MulAction.orbitRel G (Torus basis) x y := Quotient.exact' hyq.symm
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hOrbit)
      exact mem_iUnion.mpr ⟨g, y, hyF, hg⟩
    · intro hx
      obtain ⟨g, y, hyF, rfl⟩ := mem_iUnion.mp hx
      exact ⟨y, hyF, (A.torusOrbitProjection_affine g y).symm⟩
  have hP : MeasurableSet P := hPartition ▸ MeasurableSet.iUnion
    (fun g => A.measurableSet_smulHomeomorph_image F hF g)
  obtain ⟨W, hW, hMass, hAction⟩ := A.exists_rectifiable_on_sheet_of_partition R P F hP hF
    hPartition (A.pairwise_disjoint_smul_regular_partial_sheet F hInj hSub)
  have hRP : (R.restrict P hP).toRectifiableMeasure = R.toRectifiableMeasure := by
    apply Subtype.ext
    change (R.restrict P hP).toVectorMeasure = R.toVectorMeasure
    unfold TorusIntegerRectifiableOne.toVectorMeasure
    change ((μH[1] : Measure (Torus basis)).restrict (R.carrier ∩ P)).withDensityᵥ _ = _
    rw [inter_eq_left.mpr hCarrier]
    rfl
  have hR := congrArg A.quotientRectifiableToMetricAction hRP
  rw [A.quotientRectifiableToMetricAction_of_presentation,
    A.quotientRectifiableToMetricAction_of_presentation] at hR
  exact ⟨W, hW, hMass, hAction.trans hR⟩

/-- A current carried over a subset of a regular quotient ball has a
representative in a single torus ball, with the same action on all tests. -/
theorem exists_rectifiable_lift_on_regular_ball
    (R : TorusIntegerRectifiableOne basis) (x : Torus basis) (r : ℝ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Isometry (fun z : Metric.ball x r => torusOrbitProjection G basis z.val) →
    Metric.ball (torusOrbitProjection G basis x) r ⊆ A.regularOrbitLocus →
    ∀ D : Set (TorusOrbit G basis), MeasurableSet D →
    D ⊆ Metric.ball (torusOrbitProjection G basis x) r →
    R.carrier ⊆ torusOrbitProjection G basis ⁻¹' D →
    ∃ W : TorusIntegerRectifiableOne basis,
      W.carrier ⊆ Metric.ball x r ∩ torusOrbitProjection G basis ⁻¹' D ∧
      W.toVectorMeasure.variation univ ≤ R.toVectorMeasure.variation univ ∧
      (A.quotientRectifiableMetricOneCurrent W).action = (A.quotientRectifiableMetricOneCurrent R).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hIso hRegular D hD hDSub hCarrier
  let q := torusOrbitProjection G basis
  let B := Metric.ball x r
  let F := B ∩ q ⁻¹' D
  have hF : MeasurableSet F := Metric.isOpen_ball.measurableSet.inter
    (hD.preimage (continuous_torusOrbitProjection G basis).measurable)
  have hImage : q '' F = D := by
    rw [show F = B ∩ q ⁻¹' D from rfl, image_inter_preimage,
      show q '' B = Metric.ball (q x) r from
        image_ball_orbitQuotientProjection G (Torus basis) A.isometry_smul x r,
      inter_eq_right.mpr hDSub]
  have hInj : InjOn q F := by
    intro z hz w hw he
    let z' : Metric.ball x r := ⟨z, hz.1⟩
    let w' : Metric.ball x r := ⟨w, hw.1⟩
    exact congrArg Subtype.val (hIso.injective (a₁ := z') (a₂ := w') he)
  have hSub : q '' F ⊆ A.regularOrbitLocus := hImage.symm ▸ (hDSub.trans hRegular)
  exact A.exists_rectifiable_on_regular_partial_sheet_with_same_action R F hF hInj hSub (hImage.symm ▸ hCarrier)

end MinMax.FlatTorus.AffineTorusAction
