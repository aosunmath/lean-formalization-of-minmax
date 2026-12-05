import MinMax.FlatTorus.QuotientRegularArcLength
import MinMax.FlatTorus.QuotientRectifiableMetricCurrent
import MinMax.FlatTorus.TorusWeightedArcMetricCurrent

/-!
# Rectifiable lifts of weighted regular quotient arcs

The first step is exact for arbitrary Borel indicator weights.  A measurable
parameter subset of an embedded torus arc has an integer-rectifiable
presentation whose intrinsic action agrees on every Lipschitz test pair and
whose variation mass is exactly the arc parameter variation of that subset.
No endpoint-boundary hypothesis is used.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- Restricting an embedded torus arc by a measurable trace set is the same
as restricting its intrinsic arc action by the corresponding real parameters.
This formulation retains the endpoint at `1` and does not use a boundary
current. -/
theorem restrictedTorusArcMetricOneCurrent_action_eq_parameterImage
    (P : EmbeddedTorusArc basis) (S : Set I) (hS : MeasurableSet S) :
    (restrictedTorusArcMetricOneCurrent P.initialLift P.path P.projects
      P.lipschitz P.injective.injOn (P.path '' S)
      ((P.path.continuous.isClosedEmbedding P.injective).measurableEmbedding.measurableSet_image' hS)).action =
    (restrictedArcMetricOneCurrent P.path P.lipschitz (Subtype.val '' S)
      (unitInterval.measurableEmbedding_coe.measurableSet_image' hS)).action := by
  let B := P.path '' S
  let E := P.path.extend ⁻¹' B
  have hB : MeasurableSet B :=
    (P.path.continuous.isClosedEmbedding P.injective).measurableEmbedding.measurableSet_image' hS
  have hE : MeasurableSet E := P.path.extend.continuous.measurable hB
  have hSet : Ioc (0 : ℝ) 1 ∩ E = Ioc (0 : ℝ) 1 ∩ (Subtype.val '' S) := by
    ext t
    simp only [mem_inter_iff]
    constructor
    · rintro ⟨ht, htE⟩
      refine ⟨ht, ?_⟩
      have hProj : P.path.extend t = P.path (⟨t, Ioc_subset_Icc_self ht⟩ : I) := by
        change P.path (projIcc 0 1 zero_le_one t) = _
        rw [projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)]
      obtain ⟨s, hs, he⟩ := htE
      change P.path s = P.path.extend t at he
      rw [hProj] at he
      exact ⟨s, hs, congrArg Subtype.val (P.injective he)⟩
    · rintro ⟨ht, s, hs, he⟩
      refine ⟨ht, ?_⟩
      have hProj : P.path.extend t = P.path (⟨t, Ioc_subset_Icc_self ht⟩ : I) := by
        change P.path (projIcc 0 1 zero_le_one t) = _
        rw [projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)]
      change P.path.extend t ∈ P.path '' S
      rw [hProj]
      exact ⟨s, hs, congrArg P.path (Subtype.ext he)⟩
  funext f π
  change (restrictedArcMetricOneCurrent P.path P.lipschitz E hE).action f π = _
  rw [restrictedArcMetricOneCurrent_action, restrictedArcMetricOneCurrent_action, hSet]

/-- An arbitrary measurable parameter restriction of an embedded torus arc
has an integer-rectifiable presentation with the exact intrinsic action and
exact variation mass. -/
theorem exists_integerRectifiableOne_restrict_embeddedArc
    (P : EmbeddedTorusArc basis) (S : Set I) (hS : MeasurableSet S) :
    ∃ R : TorusIntegerRectifiableOne basis,
      R.toVectorMeasure =
        (torusPathVectorMeasure P.initialLift P.path P.projects).restrict
          (P.path '' S) ∧
      R.toVectorMeasure.variation.real univ =
        (torusArcParameterVariation P.initialLift P.path P.projects).real S ∧
      R.metricOneCurrent.action =
        (restrictedTorusArcMetricOneCurrent P.initialLift P.path P.projects
          P.lipschitz P.injective.injOn (P.path '' S)
          ((P.path.continuous.isClosedEmbedding P.injective).measurableEmbedding.measurableSet_image' hS)).action := by
  let V := torusPathVectorMeasure P.initialLift P.path P.projects
  let B := P.path '' S
  let e := (P.path.continuous.isClosedEmbedding P.injective).measurableEmbedding
  have hB : MeasurableSet B := e.measurableSet_image' hS
  let W : torusArcGeneratedOneChains basis :=
    ⟨V, .arc P.initialLift P.projects P.lipschitz P.injective.injOn (subset_univ _)⟩
  obtain ⟨R₀, hR₀, _⟩ := TorusIntegerRectifiableOne.exists_of_embeddedArc P W rfl
  let R := R₀.restrict B hB
  have hVector : R.toVectorMeasure = V.restrict B := by
    dsimp [R]
    rw [TorusIntegerRectifiableOne.toVectorMeasure_restrict, hR₀]
  refine ⟨R, hVector, ?_, ?_⟩
  · rw [hVector, VectorMeasure.variation_restrict hB,
      measureReal_restrict_apply_univ]
    dsimp [V, B]
    rw [measureReal_def, measureReal_def,
      ← torusArcParameterVariation_apply P.initialLift P.path P.projects P.injective S]
  · symm
    exact restrictedTorusArcMetricOneCurrent_action_eq_rectifiable P B hB R hVector

/-- Measurable parameter restrictions commute with projection on metric-current tests. -/
theorem integerRectifiableOne_pushforward_restrict_regularOrbitArc_action
    {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis) : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (P : EmbeddedTorusArc basis) (γ : C(I, TorusOrbit G basis)) (K : ℝ≥0)
      (hγ : LipschitzWith K γ),
    (∀ t, torusOrbitProjection G basis (P.path t) = γ t) →
    ∀ (S : Set I) (hS : MeasurableSet S) (R : TorusIntegerRectifiableOne basis),
    R.toVectorMeasure =
      (torusPathVectorMeasure P.initialLift P.path P.projects).restrict (P.path '' S) →
    (A.quotientRectifiableMetricOneCurrent R).action =
      (restrictedArcMetricOneCurrent γ hγ (Subtype.val '' S)
        (unitInterval.measurableEmbedding_coe.measurableSet_image' hS)).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro P γ K hγ hProj S hS R hR
  let q := torusOrbitProjection G basis
  let hq : LipschitzWith 1 q := A.lipschitzWith_orbitProjection
  have hImage : MeasurableSet (P.path '' S) :=
    (P.path.continuous.isClosedEmbedding P.injective).measurableEmbedding.measurableSet_image' hS
  have hAction := (restrictedTorusArcMetricOneCurrent_action_eq_rectifiable P _ hImage R hR).symm
  rw [restrictedTorusArcMetricOneCurrent_action_eq_parameterImage P S hS] at hAction
  funext f π
  change R.metricOneCurrent.action (f.comp q hq) (π.comp q hq) = _
  rw [hAction]
  change
    (restrictedArcMetricOneCurrent P.path P.lipschitz (Subtype.val '' S)
      (unitInterval.measurableEmbedding_coe.measurableSet_image' hS)).action
        (f.comp q hq) (π.comp q hq) = _
  rw [restrictedArcMetricOneCurrent_action, restrictedArcMetricOneCurrent_action]
  have hExtend (t : ℝ) : q (P.path.extend t) = γ (projIcc 0 1 zero_le_one t) :=
    hProj (projIcc 0 1 zero_le_one t)
  have hCoordinate :
      (π.comp q hq).toFun ∘ extendUnitIntervalCurve P.path =
        π.toFun ∘ extendUnitIntervalCurve γ := by
    funext t
    exact congrArg π (hExtend t)
  apply integral_congr_ae
  filter_upwards [] with t
  have hfExtend :
      (f.comp q hq).toFun (extendUnitIntervalCurve P.path t) =
        f.toFun (extendUnitIntervalCurve γ t) := congrArg f (hExtend t)
  rw [hfExtend, hCoordinate]

/-- If an embedded torus arc projects to a quotient arc, then every measurable
indicator-weight restriction of the quotient arc is exactly the pushforward
action of an integer-rectifiable torus current.  Equality is extensional on
all Lipschitz coefficient-coordinate pairs. -/
theorem exists_integerRectifiableOne_pushforward_restrict_regularOrbitArc
    {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis) : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (P : EmbeddedTorusArc basis) (γ : C(I, TorusOrbit G basis)) (K : ℝ≥0)
      (hγ : LipschitzWith K γ),
    (∀ t, torusOrbitProjection G basis (P.path t) = γ t) →
    ∀ (S : Set I) (hS : MeasurableSet S),
    ∃ R : TorusIntegerRectifiableOne basis,
      R.toVectorMeasure.variation.real univ =
        (torusArcParameterVariation P.initialLift P.path P.projects).real S ∧
      (A.quotientRectifiableMetricOneCurrent R).action =
      (restrictedArcMetricOneCurrent γ hγ (Subtype.val '' S)
        (unitInterval.measurableEmbedding_coe.measurableSet_image' hS)).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro P γ K hγ hProj S hS
  obtain ⟨R, hR, hMass, _⟩ := exists_integerRectifiableOne_restrict_embeddedArc P S hS
  exact ⟨R, hMass,
    integerRectifiableOne_pushforward_restrict_regularOrbitArc_action A P γ K hγ hProj S hS R hR⟩

/-- A simple Lipschitz quotient arc that is regular on its interior admits an
embedded Lipschitz torus lift, and every measurable indicator weight on its
parameter interval is represented exactly by the quotient pushforward of an
integer-rectifiable torus current.  No hypothesis is made on the endpoint
stabilizers or on a signed endpoint current. -/
theorem exists_embeddedLift_integerRectifiableOne_pushforward_restrict
    {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis) : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (γ : C(I, TorusOrbit G basis)) (K : ℝ≥0) (hγ : LipschitzWith K γ),
    Injective γ →
    (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
    ∀ (S : Set I) (hS : MeasurableSet S),
    ∃ (P : EmbeddedTorusArc basis) (R : TorusIntegerRectifiableOne basis),
      (∀ t, torusOrbitProjection G basis (P.path t) = γ t) ∧
      R.toVectorMeasure.variation.real univ =
        (torusArcParameterVariation P.initialLift P.path P.projects).real S ∧
      R.toVectorMeasure.variation.real univ =
        (∫⁻ t in ((Subtype.val '' S) ∩ Ioo (0 : ℝ) 1),
          ‖planePathVelocity
            (liftTorusPath basis P.initialLift P.path P.projects) t‖ₑ).toReal ∧
      (R.metricOneCurrent.pushforward (torusOrbitProjection G basis)
        (show LipschitzWith 1 (torusOrbitProjection G basis) from by
          apply LipschitzWith.of_dist_le_mul
          intro x y
          change orbitRepresentativeDist G (Torus basis) x y ≤ (1 : ℝ) * dist x y
          simpa only [one_smul, one_mul] using
            orbitRepresentativeDist_le G (Torus basis) x y 1)).action =
      (restrictedArcMetricOneCurrent γ hγ (Subtype.val '' S)
        (unitInterval.measurableEmbedding_coe.measurableSet_image' hS)).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro γ K hγ hγInj hRegular S hS
  let t₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  obtain ⟨x, hx⟩ := Quotient.mk_surjective (γ ⟨t₀, Ioo_subset_Icc_self t₀.property⟩)
  obtain ⟨Γ, hΓLip, _, hProj⟩ :=
    A.exists_lipschitz_lift_of_regularOrbitArc γ t₀ x hγ hRegular hx
  have hΓInj : Injective Γ := by
    intro s t he
    apply hγInj
    rw [← hProj s, ← hProj t, he]
  obtain ⟨p, hp⟩ := QuotientAddGroup.mk_surjective (Γ 0)
  let P : EmbeddedTorusArc basis :=
    ⟨Γ 0, Γ 1, ⟨Γ, rfl, rfl⟩, p, hp, K, hΓLip, hΓInj⟩
  obtain ⟨R, hMass, hAction⟩ :=
    exists_integerRectifiableOne_pushforward_restrict_regularOrbitArc A
      P γ K hγ hProj S hS
  have hSpeed := congrArg ENNReal.toReal
    (torusArcParameterVariation_apply_eq_lintegral_speed
      P.initialLift P.path P.projects P.lipschitz P.injective hS)
  have hSpeed' : R.toVectorMeasure.variation.real univ =
      (∫⁻ t in ((Subtype.val '' S) ∩ Ioo (0 : ℝ) 1),
        ‖planePathVelocity
          (liftTorusPath basis P.initialLift P.path P.projects) t‖ₑ).toReal := by
    exact hMass.trans hSpeed
  exact ⟨P, R, hProj, hMass, hSpeed', hAction⟩

/-- For the full indicator weight, the rectifiable lift mass is the intrinsic
Hausdorff length of the quotient arc. -/
theorem exists_embeddedLift_integerRectifiableOne_full_mass_eq_quotient_length
    {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis) : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (γ : C(I, TorusOrbit G basis)) (K : ℝ≥0) (_hγ : LipschitzWith K γ),
    Injective γ →
    (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
    ∃ (P : EmbeddedTorusArc basis) (R : TorusIntegerRectifiableOne basis),
      (∀ t, torusOrbitProjection G basis (P.path t) = γ t) ∧
      R.toVectorMeasure.variation.real univ =
        (μH[1] : Measure (TorusOrbit G basis)).real (range γ) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro γ K hγ hγInj hRegular
  obtain ⟨P, R, hProj, hMass, _, _⟩ :=
    exists_embeddedLift_integerRectifiableOne_pushforward_restrict A
      γ K hγ hγInj hRegular univ MeasurableSet.univ
  have hRange : MeasurableSet (range P.path) :=
    (isCompact_range P.path.continuous).isClosed.measurableSet
  have hParameter :
      torusArcParameterVariation P.initialLift P.path P.projects univ =
        (μH[1] : Measure (Torus basis)) (range P.path) := by
    rw [torusArcParameterVariation_apply P.initialLift P.path P.projects P.injective,
      image_univ,
      variation_torusPathVectorMeasure_eq_hausdorffMeasure
        P.initialLift P.path P.projects P.lipschitz P.injective.injOn,
      Measure.restrict_apply hRange, inter_self]
  have hLength := A.hausdorffMeasure_range_eq_of_regularOrbitArcLift
    P.path.toContinuousMap γ P.lipschitz hγ hProj hRegular hγInj.injOn
  have hReal :
      (torusArcParameterVariation P.initialLift P.path P.projects).real univ =
        (μH[1] : Measure (TorusOrbit G basis)).real (range γ) := by
    exact congrArg ENNReal.toReal (hParameter.trans hLength)
  exact ⟨P, R, hProj, hMass.trans hReal⟩

end MinMax.FlatTorus
