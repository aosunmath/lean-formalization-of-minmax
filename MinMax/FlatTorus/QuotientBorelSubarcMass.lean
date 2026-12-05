import MinMax.FlatTorus.QuotientWeightedRegularArcLift

/-! # Carrier and mass of a lifted Borel subarc in the regular quotient -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- A rectifiable presentation may be confined to a measurable set on which
its vector measure is concentrated. Zero multiplicities can then be removed
without changing the vector measure. -/
theorem TorusIntegerRectifiableOne.exists_with_nonzero_multiplicity_on
    (R : TorusIntegerRectifiableOne basis) (B : Set (Torus basis)) (hB : MeasurableSet B)
    (hR : R.toVectorMeasure.restrict B = R.toVectorMeasure) :
    ∃ S : TorusIntegerRectifiableOne basis, S.carrier ⊆ B ∧
      (∀ q ∈ S.carrier, S.multiplicity q ≠ 0) ∧ S.toVectorMeasure = R.toVectorMeasure := by
  let T := R.restrict B hB
  let Z := {q | T.multiplicity q = 0}
  have hZ : MeasurableSet Z := T.measurable_multiplicity (measurableSet_singleton 0)
  have hNull : T.toVectorMeasure.variation Z = 0 := by
    rw [T.variation_toVectorMeasure, withDensity_apply _ hZ]
    exact setLIntegral_eq_zero hZ (fun q hq => by
      change T.multiplicity q = 0 at hq
      simp [hq])
  have hZero : T.toVectorMeasure.restrict Z = 0 := by
    apply VectorMeasure.variation_eq_zero.mp
    rw [VectorMeasure.variation_restrict hZ]
    exact Measure.restrict_eq_zero.mpr hNull
  let S := T.restrict Zᶜ hZ.compl
  refine ⟨S, fun _ hq => hq.1.2, fun q hq hz => hq.2 hz, ?_⟩
  have hKeep := T.toVectorMeasure.restrict_add_restrict_compl hZ
  rw [hZero, zero_add] at hKeep
  exact (T.toVectorMeasure_restrict Zᶜ hZ.compl).trans
    (hKeep.trans ((R.toVectorMeasure_restrict B hB).trans hR))

/-- Projection preserves the Hausdorff length of every Borel parameter part
of an embedded regular arc, including pieces with infinitely many components. -/
theorem AffineTorusAction.hausdorffMeasure_image_eq_of_regularOrbitArcLift
    {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis) : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (P : EmbeddedTorusArc basis) (γ : C(I, TorusOrbit G basis)) (K : ℝ≥0)
      (_hγ : LipschitzWith K γ), Injective γ →
    (∀ t, torusOrbitProjection G basis (P.path t) = γ t) →
    (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
    ∀ (S : Set I), MeasurableSet S →
      (μH[1] : Measure (Torus basis)) (P.path '' S) =
        (μH[1] : Measure (TorusOrbit G basis)) (γ '' S) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro P γ K hγ hInj hProj hRegular S hS
  let μ := (μH[1] : Measure (Torus basis))
  let ν := (μH[1] : Measure (TorusOrbit G basis))
  have hLengths : μ (range P.path) = ν (range γ) :=
    A.hausdorffMeasure_range_eq_of_regularOrbitArcLift
      P.path.toContinuousMap γ P.lipschitz hγ hProj hRegular hInj.injOn
  let V := torusPathVectorMeasure P.initialLift P.path P.projects
  let _ := isFiniteMeasure_variation_torusPathVectorMeasure P.initialLift P.path P.projects P.lipschitz
  have hRange : μ (range P.path) ≠ ∞ := by
    have hV := variation_torusPathVectorMeasure_eq_hausdorffMeasure
      P.initialLift P.path P.projects P.lipschitz P.injective.injOn
    have h := measure_ne_top V.variation univ
    change V.variation = μ.restrict (range P.path) at hV
    rwa [hV, Measure.restrict_apply_univ] at h
  have hFinite (D : Set I) : μ (P.path '' D) ≠ ∞ :=
    ne_of_lt ((measure_mono (image_subset_range _ _)).trans_lt (lt_top_iff_ne_top.mpr hRange))
  have hFinite' (D : Set I) : ν (γ '' D) ≠ ∞ :=
    ne_of_lt ((measure_mono (image_subset_range _ _)).trans_lt
      (lt_top_iff_ne_top.mpr (hLengths ▸ hRange)))
  have hBound (D : Set I) : ν (γ '' D) ≤ μ (P.path '' D) := by
    have hImage : torusOrbitProjection G basis '' (P.path '' D) = γ '' D := by
      rw [← image_comp, show torusOrbitProjection G basis ∘ P.path = γ from funext hProj]
    have h := A.lipschitzWith_orbitProjection.hausdorffMeasure_image_le
      (d := 1) zero_le_one (P.path '' D)
    change ν (torusOrbitProjection G basis '' (P.path '' D)) ≤
      ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * μ (P.path '' D) at h
    rwa [hImage, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h
  have hSum {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (p : C(I, Y)) (hp : Injective p) (ρ : Measure Y) :
      ρ (range p) = ρ (p '' S) + ρ (p '' Sᶜ) := by
    have hUnion : p '' S ∪ p '' Sᶜ = range p := by
      rw [← image_union, union_compl_self, image_univ]
    rw [← hUnion, measure_union (disjoint_image_of_injective hp disjoint_compl_right)
      ((p.continuous.isClosedEmbedding hp).measurableEmbedding.measurableSet_image' hS.compl)]
  have hUp := hSum P.path.toContinuousMap P.injective μ
  change μ (range P.path) = μ (P.path '' S) + μ (P.path '' Sᶜ) at hUp
  have hDown := hSum γ hInj ν
  have hTotals := congrArg ENNReal.toReal (hUp.symm.trans (hLengths.trans hDown))
  rw [ENNReal.toReal_add (hFinite S) (hFinite Sᶜ),
    ENNReal.toReal_add (hFinite' S) (hFinite' Sᶜ)] at hTotals
  have hFirst := ENNReal.toReal_mono (hFinite S) (hBound S)
  have hSecond := ENNReal.toReal_mono (hFinite Sᶜ) (hBound Sᶜ)
  exact (ENNReal.toReal_eq_toReal_iff' (hFinite S) (hFinite' S)).mp (by linarith)

/-- A Borel piece of a regular embedded quotient arc lifts with its own
Hausdorff mass, with carrier over precisely the allowed quotient piece. -/
theorem AffineTorusAction.exists_rectifiable_lift_borel_subarc
    {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis) : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (γ : C(I, TorusOrbit G basis)) (K : ℝ≥0) (hγ : LipschitzWith K γ),
    Injective γ → (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
    ∀ (S : Set I) (hS : MeasurableSet S),
    ∃ R : TorusIntegerRectifiableOne basis,
      R.carrier ⊆ (torusOrbitProjection G basis) ⁻¹' (γ '' S) ∧
      (∀ q ∈ R.carrier, R.multiplicity q ≠ 0) ∧
      R.toVectorMeasure.variation univ = (μH[1] : Measure (TorusOrbit G basis)) (γ '' S) ∧
      (A.quotientRectifiableMetricOneCurrent R).action =
        (restrictedArcMetricOneCurrent γ hγ (Subtype.val '' S)
          (unitInterval.measurableEmbedding_coe.measurableSet_image' hS)).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro γ K hγ hInj hRegular S hS
  obtain ⟨P, _, hProj, _, _, _⟩ :=
    exists_embeddedLift_integerRectifiableOne_pushforward_restrict A γ K hγ hInj hRegular S hS
  obtain ⟨T, hT, _, _⟩ := exists_integerRectifiableOne_restrict_embeddedArc P S hS
  let B := P.path '' S
  have hB : MeasurableSet B :=
    (P.path.continuous.isClosedEmbedding P.injective).measurableEmbedding.measurableSet_image' hS
  change T.toVectorMeasure =
    (torusPathVectorMeasure P.initialLift P.path P.projects).restrict B at hT
  have hSupport : T.toVectorMeasure.restrict B = T.toVectorMeasure := by
    rw [hT, VectorMeasure.restrict_restrict _ hB hB, inter_self]
  obtain ⟨R, hR, hNonzero, hSame⟩ := T.exists_with_nonzero_multiplicity_on B hB hSupport
  have hVector := hSame.trans hT
  refine ⟨R, ?_, hNonzero, ?_, ?_⟩
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := hR hq
    exact ⟨t, ht, (hProj t).symm⟩
  · rw [hVector, VectorMeasure.variation_restrict hB,
      variation_torusPathVectorMeasure_eq_hausdorffMeasure
        P.initialLift P.path P.projects P.lipschitz P.injective.injOn,
      Measure.restrict_restrict hB, Measure.restrict_apply_univ,
      inter_eq_left.mpr (image_subset_range _ _)]
    exact A.hausdorffMeasure_image_eq_of_regularOrbitArcLift P γ K hγ hInj hProj hRegular S hS
  · exact integerRectifiableOne_pushforward_restrict_regularOrbitArc_action
      A P γ K hγ hProj S hS R hVector

end MinMax.FlatTorus
