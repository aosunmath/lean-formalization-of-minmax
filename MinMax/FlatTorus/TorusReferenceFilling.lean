import MinMax.FlatTorus.LoopMeasureEvaluation
import MinMax.FlatTorus.ParallelogramDensity

/-!
# Integer fillings relative to straight torus loops

Filling a lifted path relative to its endpoint chord gives a torus
filling relative to the translated straight loop of the same winding.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- A torus path and the projected straight chord of its lift differ by
the distributional boundary of an integer density. -/
theorem exists_integralDensity_torusPath_sub_chord (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    let F := liftTorusPath basis x γ hx
    let z := F 1 - x
    ∃ U : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, U q = k) ∧
      ‖U‖ ≤ (eVariationOn γ univ).toReal ^ 2 / 4 ∧
      ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
        (∫ q, U q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
          vectorMeasureOneFormEval (torusPathVectorMeasure x γ hx) ω - translatedReferenceLoopEval x z ω := by
  let F := liftTorusPath basis x γ hx
  have hF := lipschitzWith_liftTorusPath basis x γ hx hγ
  obtain ⟨u, hi, hm, _, hb⟩ := exists_integral_planar_filling_of_path_sub_chord_length
    (lipschitzWith_pathExtension hF) (ae_hasDerivAt_planePathVelocity hF)
  have hm' : ‖u‖ ≤ (eVariationOn γ univ).toReal ^ 2 / 4 := by
    simpa only [eVariationOn_pathExtension, F, eVariationOn_liftTorusPath] using hm
  refine ⟨projectPlanarDensityL1 basis u, ae_projectPlanarDensityL1_integer basis u hi,
    (norm_projectPlanarDensityL1_le basis u).trans hm', ?_⟩
  intro ω hω
  let ω₀ (p : Plane) := ω (p : Torus basis)
  let ψ : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
  have hD (p : Plane) : ψ (p : Torus basis) = planarExteriorDerivativeCoefficient ω₀ p := by
    simp only [ψ, ContinuousMap.coe_mk, exteriorDerivativeCoefficient, testDerivative_coe,
      planarExteriorDerivativeCoefficient, ω₀]
  change (∫ q, projectPlanarDensityL1 basis u q * ψ q ∂latticeArea basis) = _
  rw [integral_projectPlanarDensityL1_mul basis u ψ]
  simp_rw [hD]
  have hxF : F 0 = x := liftTorusPath_zero basis x γ hx
  rw [hb ω₀ hω, pathExtension_zero, pathExtension_one, hxF,
    vectorMeasureOneFormEval_torusPath x γ hx hγ, intervalIntegral.integral_of_le zero_le_one]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
    congrArg (fun q : Torus basis => ω q (planePathVelocity F t))
      (congrFun (liftTorusPath_lifts basis x γ hx) (projIcc 0 1 zero_le_one t)))

/-- A torus loop and its straight reference through the same point
differ by the distributional boundary of an integer density. -/
theorem exists_integralDensity_torusLoop_sub_translatedReference (x : Plane) {a : Torus basis}
    (γ : Path a a) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    let F := liftTorusPath basis x γ hx
    let z := F 1 - x
    z ∈ lattice basis ∧
      ∃ U : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, U q = k) ∧
        ‖U‖ ≤ (eVariationOn γ univ).toReal ^ 2 / 4 ∧
        ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
          (∫ q, U q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
            vectorMeasureOneFormEval (torusPathVectorMeasure x γ hx) ω - translatedReferenceLoopEval x z ω :=
  ⟨QuotientAddGroup.eq_iff_sub_mem.mp ((coe_liftTorusPath_one basis x γ hx).trans hx.symm),
    exists_integralDensity_torusPath_sub_chord x γ hx hγ⟩

/-- Moving a straight reference loop to the origin changes it by an
integer boundary of mass at most the product of displacement and length. -/
theorem exists_integralDensity_translatedReference_sub_origin (x : Plane) (z : lattice basis) :
    ∃ U : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, U q = k) ∧
      ‖U‖ ≤ ‖x‖ * ‖(z : Plane)‖ ∧
      ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
        (∫ q, U q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
          translatedReferenceLoopEval x (z : Plane) ω - translatedReferenceLoopEval 0 (z : Plane) ω := by
  obtain ⟨f, _, hf, hZ, hMass, hEval⟩ :=
    exists_projectedParallelogram_density_with_mass_bound (basis := basis) x (z : Plane)
  let hLp := (memLp_one_iff_integrable).mpr hf
  let U := hLp.toLp f
  have hU : (⇑U : Torus basis → ℝ) =ᵐ[latticeArea basis] f := hLp.coeFn_toLp
  refine ⟨U, hU.mono (fun q hq => hq ▸ hZ q), ?_, fun ω hω => ?_⟩
  · rw [L1.norm_eq_integral_norm, integral_congr_ae (hU.mono fun _ hq => congrArg norm hq)]
    exact hMass.trans (abs_parallelogramDet_le x (z : Plane))
  · let d : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
      LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
    change (∫ q, U q * d q ∂latticeArea basis) = _
    rw [integral_congr_ae (hU.mono fun q hq => congrArg (· * d q) hq), ← hEval d]
    exact projectedParallelogramEval_exteriorDerivative x z ω hω

end MinMax.FlatTorus
