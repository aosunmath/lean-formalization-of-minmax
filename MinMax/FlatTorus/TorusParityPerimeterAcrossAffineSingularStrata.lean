import MinMax.FlatTorus.QuotientRegularArcDecomposition
import MinMax.FlatTorus.QuotientSingularSegmentCuts
import MinMax.FlatTorus.LocalSingularLines
import MinMax.FlatTorus.TorusLocalDensityParityVariation
import MinMax.FlatTorus.TorusLocalScalarDerivative
import MinMax.FlatTorus.TorusParityMass
import MinMax.FlatTorus.TorusPerimeterAcrossMirrors

/-!
# Parity perimeter across affine singular strata

For an effective finite affine torus action, a finite vector measure which
represents an integer density boundary on the whole regular preimage controls
the parity boundary globally.  Compact planar tests are extended through
injective torus sheets, and the finitely many local singular lines are then
removed by the mirror-perimeter theorem.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Metric Set Topology

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

set_option maxHeartbeats 1800000 in
/-- If a finite vector measure represents an integer density boundary on the
regular preimage of an effective finite affine quotient, then the binary
parity filling has a finite vector-measure boundary on the whole torus. -/
theorem exists_densityParityFillingBoundary_of_regular_boundary
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure W.variation]
    (hLocal : letI := A.torusMulAction
      ∀ ω : SmoothTorusOneForm basis,
        tsupport (fun x => ω.val x) ⊆
          torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus →
        areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval W ω.val) :
    ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
      ∀ ω : SmoothTorusOneForm basis,
        areaDensityBoundary ω.val ω.property (densityParityFilling u hu).val =
          vectorMeasureOneFormEval U ω.val := by
  let _ := A.torusMulAction
  let q := torusOrbitProjection G basis
  let O := q ⁻¹' A.regularOrbitLocus
  let a := |signedLatticeArea basis|
  have ha : 0 < a := abs_pos.mpr (signedLatticeArea_ne_zero basis)
  let v := areaProbabilityDensity basis u
  let V : VectorMeasure (Torus basis) Plane := a⁻¹ • W
  let _ : IsFiniteMeasure V.variation := inferInstance
  have hO : IsOpen O :=
    A.isOpen_regularOrbitLocus.preimage (continuous_torusOrbitProjection G basis)
  have hLocalProbability : ∀ ω : SmoothTorusOneForm basis,
      tsupport (fun x => ω.val x) ⊆ O →
        densityBoundaryTrace basis v ω = vectorMeasureOneFormEval V ω.val := by
    intro ω hω
    rw [vectorMeasureOneFormEval_smul, ← hLocal ω hω,
      areaDensityBoundary_eq_normalized, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hParityControl (η : C(Torus basis, ℝ))
      (hη : η ∈ differentiableTestAlgebra basis)
      (hηO : tsupport (fun x => η x) ⊆ O) (w : Plane) :
      ‖∫ x, densityParity v x * testDerivative η x w ∂latticeProbability basis‖ ≤
        ‖w‖ * ∫ x, ‖η x‖ ∂V.variation := by
    by_cases hw : w = 0
    · subst w
      simp
    · let e : Plane := ‖w‖⁻¹ • w
      let b : Plane := -clockwiseQuarterTurn e
      have heNorm : ‖e‖ = 1 := by
        simp only [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_norm]
        rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      have hbNorm : ‖b‖ ≤ 1 := by
        change ‖-clockwiseQuarterTurn e‖ ≤ 1
        rw [norm_neg, LatticePolygon.norm_clockwiseQuarterTurn, heNorm]
      have hTurn : clockwiseQuarterTurn b = e := by
        ext i
        fin_cases i <;>
          simp [b, e, clockwiseQuarterTurn, PiLp.smul_apply, PiLp.neg_apply]
      have hControl :=
        torusDensityParity_directionalVariationControlledOn_of_local_boundary
          v V hO hLocalProbability b hbNorm η hη hηO
      have hwe : w = ‖w‖ • e := by
        dsimp only [e]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
      have hScale :
          (∫ x, densityParity v x * testDerivative η x w
              ∂latticeProbability basis) =
            ‖w‖ * ∫ x, densityParity v x * testDerivative η x e
              ∂latticeProbability basis := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        have hMap : testDerivative η x w = ‖w‖ * testDerivative η x e := by
          calc
            testDerivative η x w = testDerivative η x (‖w‖ • e) :=
              congrArg (testDerivative η x) hwe
            _ = _ := by rw [map_smul, smul_eq_mul]
        rw [hMap]
        ring
      rw [hTurn] at hControl
      rw [hScale, norm_mul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w)]
      exact mul_le_mul_of_nonneg_left hControl (norm_nonneg w)
  let f (x : Torus basis) := min 1 ‖densityParity u x‖
  have hf : Measurable f :=
    measurable_const.min ((Lp.stronglyMeasurable (densityParity u)).measurable.norm)
  have hfBound (x : Torus basis) : ‖f x‖ ≤ 1 := by
    have hnonneg : 0 ≤ f x := le_min zero_le_one (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact min_le_left _ _
  have hParityF : (⇑(densityParity u) : Torus basis → ℝ) =ᵐ[latticeArea basis] f := by
    filter_upwards [ae_densityParity_eq_zero_or_one u hu] with x hx
    rcases hx with hx | hx <;> simp [f, hx]
  have hFilling : (densityParityFilling u hu).val =ᵐ[latticeArea basis] f := hParityF
  have hParityFProbability :
      (fun x => f x) =ᵐ[latticeProbability basis] densityParity v := by
    have h₁ := hParityF
    rw [ae_latticeArea_eq_probability] at h₁
    have h₂ : (⇑(densityParity v) : Torus basis → ℝ) =ᵐ[latticeProbability basis]
        densityParity u := by
      simpa only [v, areaProbabilityDensity_densityParity] using
        coeFn_areaProbabilityDensity (densityParity u)
    exact h₁.symm.trans h₂.symm
  obtain ⟨δ, hδ, hInj⟩ := exists_uniform_torusProjection_injOn_ball basis
  apply exists_torusAreaDensityBoundary_of_local_cover_mirror_test_bounds
    (densityParityFilling u hu).val f hf hfBound hFilling
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨r, n, ξ, hr, hξ, hFree⟩ := A.exists_local_singularLines hEffective x
  let R := min r δ
  let B := a * (V.variation univ).toReal
  refine ⟨x, R, B, n, ξ, (fun i => ξ i x), rfl, lt_min hr hδ, hξ, ?_⟩
  intro ψ hψ hψC hψSupp hψBound hψOff w
  have hInjR : InjOn (fun p : Plane => (p : Torus basis)) (ball x R) :=
    (hInj x).mono (ball_subset_ball (min_le_right _ _))
  obtain ⟨η, hη, _, hηSupp, hηNorm, hBridge⟩ :=
    exists_differentiableTorusTest_integral_eq_local_cover
      (ball x R) isOpen_ball (measure_ball_lt_top.ne) hInjR ψ hψ hψC hψSupp
      1 zero_le_one (fun p => by simpa only [Real.norm_eq_abs] using hψBound p) f hf
  have hηO : tsupport (fun z => η z) ⊆ O := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := hηSupp hz
    change q (p : Torus basis) ∈ A.regularOrbitLocus
    rw [A.mem_regularOrbitLocus_torusOrbitProjection_iff]
    apply hFree p (ball_subset_ball (min_le_left _ _) (hψSupp hp))
    intro i hi
    have hMem : p ∈ ⋃ j, {z | ξ j z = ξ j x} := mem_iUnion.mpr ⟨i, hi⟩
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hψOff p hMem)) hp
  have hηIntegral :
      (∫ z, ‖η z‖ ∂V.variation) ≤ (V.variation univ).toReal := by
    calc
      (∫ z, ‖η z‖ ∂V.variation) ≤ ∫ _z, (1 : ℝ) ∂V.variation := by
        apply integral_mono
        · exact η.continuous.norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact integrable_const 1
        · exact hηNorm
      _ = (V.variation univ).toReal := by simp [Measure.real]
  have hAreaProbability :
      (∫ z, f z * testDerivative η z w ∂latticeArea basis) =
        a * ∫ z, densityParity v z * testDerivative η z w
          ∂latticeProbability basis := by
    change (∫ z, f z * testDerivative η z w
      ∂(ENNReal.ofReal a • latticeProbability basis)) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul]
    congr 1
    exact integral_congr_ae (hParityFProbability.mono fun z hz => by
      change f z * testDerivative η z w =
        densityParity v z * testDerivative η z w
      exact congrArg (fun t : ℝ => t * testDerivative η z w) hz)
  rw [hBridge w, hAreaProbability, abs_mul, abs_of_nonneg ha.le]
  have hControl := hParityControl η hη hηO w
  rw [Real.norm_eq_abs] at hControl
  calc
    a * |∫ z, densityParity v z * testDerivative η z w
        ∂latticeProbability basis| ≤
        a * (‖w‖ * ∫ z, ‖η z‖ ∂V.variation) :=
      mul_le_mul_of_nonneg_left hControl ha.le
    _ ≤ a * (‖w‖ * (V.variation univ).toReal) := by
      gcongr
    _ = B * ‖w‖ := by
      dsimp only [B]
      ring

end MinMax.FlatTorus.AffineTorusAction
