import MinMax.FlatTorus.TorusArcEndpointApproximation
import MinMax.FlatTorus.TorusArcIntegerWeightApproximation
import MinMax.FlatTorus.TorusEndpointMatching
import MinMax.FlatTorus.TorusIntegralFlatCycleComparison
import MinMax.FlatTorus.TorusParityRepresentatives
import MinMax.FlatTorus.TorusShortSegmentCoefficients

/-! # Approximation of rectifiable measures with a fixed finite endpoint -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

theorem torusEmbeddedArcMeasures_le_arcGenerated :
    torusEmbeddedArcMeasures basis ≤ torusArcGeneratedOneChains basis := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro _ ⟨γ, rfl⟩
  exact .arc γ.initialLift γ.projects γ.lipschitz γ.injective.injOn (subset_univ _)

theorem torusPolyhedralOneChains_le_embeddedArcMeasures :
    torusPolyhedralOneChains basis ≤ torusEmbeddedArcMeasures basis := by
  rw [← closure_range_shortTorusSegment_eq]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨P, rfl⟩
  let γ : EmbeddedTorusArc basis := ⟨_, _, torusSegmentPath basis P.start P.finish, P.start, rfl, _,
    lipschitzWith_torusSegmentPath P.start P.finish,
    injective_torusSegmentPath_of_length_lt_systole P.start P.finish P.start_ne_finish P.short⟩
  exact AddSubgroup.subset_closure ⟨γ, rfl⟩

/-- Reducing a finite combination of embedded arc measures as a rectifiable
measure agrees with reducing it as an arc-generated chain. -/
theorem torusIntegerRectifiableOneReduction_eq_of_embeddedArcSpan
    (U : VectorMeasure (Torus basis) Plane) (hU : U ∈ torusEmbeddedArcMeasures basis) :
    torusIntegerRectifiableOneReduction basis ⟨U, torusEmbeddedArcMeasures_le_integerRectifiable hU⟩ =
      torusArcGeneratedInAmbientCompletion basis ⟨U, torusEmbeddedArcMeasures_le_arcGenerated hU⟩ := by
  let X := torusEmbeddedArcMeasures basis
  let F : X →+ TorusAmbientFlatChains basis := (torusIntegerRectifiableOneReduction basis).comp
    (AddSubgroup.inclusion torusEmbeddedArcMeasures_le_integerRectifiable)
  let H : X →+ TorusAmbientFlatChains basis := (torusArcGeneratedInAmbientCompletion basis).comp
    (AddSubgroup.inclusion torusEmbeddedArcMeasures_le_arcGenerated)
  change F ⟨U, hU⟩ = H ⟨U, hU⟩
  apply AddSubgroup.closure_induction (p := fun W hW => F ⟨W, hW⟩ = H ⟨W, hW⟩) ?_ ?_ ?_ ?_ hU
  · rintro _ ⟨γ, rfl⟩
    let V := torusPathVectorMeasure γ.initialLift γ.path γ.projects
    let T : torusArcGeneratedOneChains basis :=
      ⟨V, .arc γ.initialLift γ.projects γ.lipschitz γ.injective.injOn (subset_univ _)⟩
    obtain ⟨R, hR, hClass⟩ := TorusIntegerRectifiableOne.exists_of_embeddedArc γ T rfl
    change torusIntegerRectifiableOneReduction basis ⟨V, _⟩ = torusArcGeneratedInAmbientCompletion basis T
    rw [show (⟨V, _⟩ : torusIntegerRectifiableOneMeasures basis) = R.toRectifiableMeasure from Subtype.ext hR.symm,
      torusIntegerRectifiableOneReduction_of_presentation]
    exact hClass
  · exact F.map_zero.trans H.map_zero.symm
  · intro P Q hP hQ hFP hFQ
    change F (⟨P, hP⟩ + ⟨Q, hQ⟩) = H (⟨P, hP⟩ + ⟨Q, hQ⟩)
    rw [map_add, map_add, hFP, hFQ]
  · intro P hP hFP
    change F (-⟨P, hP⟩) = H (-⟨P, hP⟩)
    rw [map_neg, map_neg, hFP]

theorem hasTorusFiniteOrientedBoundary_torusArcGeneratedEndpoint (W : torusArcGeneratedOneChains basis) :
    HasTorusFiniteOrientedBoundary W.val (torusArcGeneratedEndpoint basis W) :=
  W.property.existsUnique_endpoint_chain.exists.choose_spec

/-- A rectifiable measure with a finite signed endpoint admits variation
approximation by arc-generated chains with exactly the prescribed endpoint. -/
theorem exists_torusArcGeneratedOneChain_variation_approximation_exact_endpoint
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : torusArcGeneratedOneChains basis, W.val ∈ torusEmbeddedArcMeasures basis ∧
      torusArcGeneratedEndpoint basis W = d ∧
      (R.toVectorMeasure - W.val).variation.real univ < ε := by
  obtain ⟨U, hU, hNear⟩ := R.exists_embeddedArcMeasure_variation_approximation (half_pos hε)
  let V : torusArcGeneratedOneChains basis := ⟨U, torusEmbeddedArcMeasures_le_arcGenerated hU⟩
  let J := R.toVectorMeasure - V.val
  have hJRect : J ∈ torusIntegerRectifiableOneMeasures basis :=
    sub_mem R.toRectifiableMeasure.property (torusEmbeddedArcMeasures_le_integerRectifiable hU)
  obtain ⟨Q, hQ⟩ := hJRect
  let _ : IsFiniteMeasure J.variation := by rw [← hQ]; infer_instance
  let _ := V.property.isFiniteMeasure_variation
  have hJ : HasTorusFiniteOrientedBoundary J (d - torusArcGeneratedEndpoint basis V) := by
    intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    change vectorMeasureOneFormEval (R.toVectorMeasure - V.val) ω = _
    rw [vectorMeasureOneFormEval_sub, map_sub]
    exact congrArg₂ (· - ·) (hR ψ hψ) (hasTorusFiniteOrientedBoundary_torusArcGeneratedEndpoint V ψ hψ)
  obtain ⟨P, hP, hCost⟩ := hJ.exists_polyhedral_correction
  let A : torusArcGeneratedOneChains basis := ⟨P.val, arcGeneratedMeasure_of_torusPolyhedralOneChain P⟩
  have hVA : (V + A).val ∈ torusEmbeddedArcMeasures basis :=
    add_mem hU (torusPolyhedralOneChains_le_embeddedArcMeasures P.property)
  refine ⟨V + A, hVA, ?_, ?_⟩
  · rw [map_add, show torusArcGeneratedEndpoint basis A = _ from torusArcGeneratedEndpoint_polyhedral P,
      hP, add_comm, sub_add_cancel]
  · change (R.toVectorMeasure - (V.val + P.val)).variation.real univ < ε
    rw [show R.toVectorMeasure - (V.val + P.val) = J + -P.val by dsimp only [J]; abel]
    have hSum := VectorMeasure.variation_add_le (μ := J) (ν := -P.val) univ
    rw [VectorMeasure.variation_neg, Measure.add_apply] at hSum
    have hFinJ := measure_ne_top J.variation univ
    have hFinP := measure_ne_top P.val.variation univ
    have hBound := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFinJ, hFinP⟩) hSum
    rw [ENNReal.toReal_add hFinJ hFinP] at hBound
    change (J + -P.val).variation.real univ ≤ J.variation.real univ + P.val.variation.real univ at hBound
    change J.variation.real univ < ε / 2 at hNear
    exact hBound.trans_lt (by linarith only [hNear, hCost])

/-- For a rectifiable measure with finite distributional endpoint, the
continuous mod-two endpoint is represented by any polyhedral chain with
those oriented endpoints. -/
theorem torusAmbientEndpoint_rectifiable_eq_of_exact_boundary
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d)
    (P : torusPolyhedralOneChains basis) (hP : torusPolyhedralEndpoint basis P = d) :
    torusAmbientEndpoint basis R.modTwoClass = torusAmbientEndpoint basis
      (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  choose W hSpan hEnd hNear using fun n =>
    exists_torusArcGeneratedOneChain_variation_approximation_exact_endpoint R d hR (hε n)
  let J := torusIntegerRectifiableOneReduction basis
  let U (n : ℕ) : torusIntegerRectifiableOneMeasures basis :=
    ⟨(W n).val, torusEmbeddedArcMeasures_le_integerRectifiable (hSpan n)⟩
  have hEq (n : ℕ) : J (U n) = torusArcGeneratedInAmbientCompletion basis (W n) :=
    torusIntegerRectifiableOneReduction_eq_of_embeddedArcSpan _ (hSpan n)
  have hDist (n : ℕ) : dist (J (U n)) R.modTwoClass ≤ ε n := by
    rw [dist_comm, ← torusIntegerRectifiableOneReduction_of_presentation, dist_eq_norm, ← map_sub]
    apply (norm_torusIntegerRectifiableOneReduction_le_mass _).trans
    exact (hNear n).le
  have hLim : Tendsto (fun n => J (U n)) atTop (𝓝 R.modTwoClass) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) hDist tendsto_one_div_add_atTop_nhds_zero_nat
  let B := torusAmbientEndpoint basis
  let b := B (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis)
  have hConstant (n : ℕ) : B (J (U n)) = b := by
    rw [hEq]
    apply torusAmbientEndpoint_eq_of_same_arc_endpoint
    rw [torusPolyhedralEndpointModTwo_mk, hP, hEnd]
    rfl
  have h₁ : Tendsto (fun n => B (J (U n))) atTop (𝓝 b) := by
    simp_rw [hConstant]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (B.continuous.continuousAt.tendsto.comp hLim) h₁

/-- The continuous endpoint of an integral-flat presentation comes from the
finite distributional endpoint of its remainder. The filling contributes zero. -/
theorem torusIntegralFlatOneEndpoint_mk_of_exact_boundary
    (R : TorusIntegerRectifiableOne basis) (u : torusIntegerAreaDensities basis)
    (d : Torus basis →₀ ℤ) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d)
    (P : torusPolyhedralOneChains basis) (hP : torusPolyhedralEndpoint basis P = d) :
    letI := torusIntegralFlatOneMetric basis
    torusIntegralFlatOneEndpoint basis (QuotientAddGroup.mk (R.toRectifiableMeasure, u) : TorusIntegralFlatOneModTwo basis) =
      torusAmbientEndpoint basis (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis) := by
  let _ := torusIntegralFlatOneMetric basis
  have hu : torusAmbientEndpoint basis (torusIntegerDensityAmbientBoundary basis u) = 0 := by
    have hMem : torusIntegerDensityAmbientBoundary basis u ∈ range (torusIndicatorBoundaryInAmbientCompletion basis) :=
      ⟨IndicatorFilling.project _ (densityParityFilling u.val u.property), rfl⟩
    rw [← connectedComponentIn_torusAmbientCycles_zero] at hMem
    exact connectedComponentIn_subset {x : TorusAmbientFlatChains basis | torusAmbientEndpoint basis x = 0} 0 hMem
  change torusAmbientEndpoint basis (torusIntegralFlatOneCompletionEquiv basis
    (QuotientAddGroup.mk (R.toRectifiableMeasure, u) : TorusIntegralFlatOneModTwo basis)) = _
  rw [torusIntegralFlatOneCompletionEquiv_coe, torusIntegralFlatOneAmbientComparison_mk]
  change torusAmbientEndpoint basis (torusIntegerRectifiableOneReduction basis R.toRectifiableMeasure +
    torusIntegerDensityAmbientBoundary basis u) = _
  rw [map_add, hu, add_zero, torusIntegerRectifiableOneReduction_of_presentation]
  exact torusAmbientEndpoint_rectifiable_eq_of_exact_boundary R d hR P hP

end MinMax.FlatTorus
