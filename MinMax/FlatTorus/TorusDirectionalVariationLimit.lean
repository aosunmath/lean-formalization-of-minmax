import MinMax.FlatTorus.TorusDensityMass
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Directional variation from translation quotients

For a torus density with finite boundary and a prescribed constant tangent
term, the linear-corrected directional translation quotients tend to the
mass of the corresponding scalar projection. Smooth scalar tests and the
derivative of their translated pairings give the lower bound.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

variable {basis : LatticeBasis}

set_option maxHeartbeats 1250000 in
/-- The corrected `L¹` directional translation quotient tends to the total
variation of the scalar boundary projection with prescribed tangent term. -/
theorem tendsto_torusAffineDirectionalIncrement_projectionMass
    (u : Lp ℝ 1 (latticeProbability basis)) (U : VectorMeasure (Torus basis) Plane) (z : Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω +
      (∫ q, ω.val q z ∂latticeProbability basis) = vectorMeasureOneFormEval U ω.val)
    (a : Plane) :
    let v := clockwiseQuarterTurn a
    Tendsto (fun t : ℝ => (∫ x, ‖u (x - ((t • v : Plane) : Torus basis)) - u x + t * ⟪a, z⟫_ℝ‖
      ∂latticeProbability basis) / ‖t‖) (𝓝[>] 0)
      (𝓝 ((vectorMeasureProjection a U).variation.real univ)) := by
  intro v
  rw [show v = clockwiseQuarterTurn a from rfl]
  obtain ⟨g, hg, hgI, hgD, -⟩ := exists_planeVectorMeasure_polar U
  rw [variation_vectorMeasureProjection_real_univ hgD hgI]
  let μ := latticeProbability basis
  let ν := U.variation
  let ℓ (x : Torus basis) := ⟪a, g x⟫_ℝ
  let c := ⟪a, z⟫_ℝ
  let M := projectionMass ν g a
  have hM : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hℓ : Integrable ℓ ν := (innerSL ℝ a).integrable_comp hgI
  have hTrace (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) :
      (∫ x, u x * testDerivative ψ x v ∂μ) + c * (∫ x, ψ x ∂μ) = ∫ x, ℓ x * ψ x ∂ν :=
    affineDensityDirectional_eq_polar u z hU hg hgI hgD a ψ hψ
  have hVar : ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
      ‖(∫ x, u x * testDerivative ψ x v ∂μ) + c * (∫ x, ψ x ∂μ)‖ ≤ M * ‖ψ‖ := by
    intro ψ hψ
    rw [hTrace ψ hψ]
    exact (norm_integral_mul_continuousMap_le hℓ ψ).trans_eq (by simp only [M, projectionMass, ℓ, Real.norm_eq_abs])
  let Q (t : ℝ) := (∫ x, ‖u (x - ((t • v : Plane) : Torus basis)) - u x + t * c‖ ∂μ) / ‖t‖
  have hu := L1.integrable_coeFn u
  have hTop (t : ℝ) (ht : 0 < t) : Q t ≤ M :=
    (div_le_iff₀ (norm_pos_iff.mpr ht.ne')).mpr (integral_norm_affine_sub_translate_le hu hM hVar t)
  have hPositive : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  change Tendsto Q (𝓝[>] 0) (𝓝 M)
  apply tendsto_order.mpr
  refine ⟨fun b hb => ?_, fun b hb => hPositive.mono fun t ht => (hTop t ht).trans_lt hb⟩
  by_cases hbn : b < 0
  · exact Eventually.of_forall fun t => hbn.trans_le (div_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg t))
  have hTest : ∃ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis ∧
      b * ‖ψ‖ < ‖(∫ x, u x * testDerivative ψ x v ∂μ) + c * (∫ x, ψ x ∂μ)‖ := by
    by_contra! hn
    have hLim := integral_norm_le_of_torusSmoothTests hℓ (le_of_not_gt hbn) (fun ψ hψ => by
      rw [← hTrace ψ hψ]
      exact hn ψ hψ)
    exact (not_le_of_gt hb) (by simpa only [M, projectionMass, ℓ, Real.norm_eq_abs] using hLim)
  obtain ⟨ψ, hψ, hTest⟩ := hTest
  have hψN : 0 < ‖ψ‖ := by
    by_contra! hZero
    have he : ψ = 0 := norm_eq_zero.mp (le_antisymm hZero (norm_nonneg _))
    have hz : (∫ x, u x * testDerivative ψ x v ∂μ) + c * (∫ x, ψ x ∂μ) = 0 := by
      rw [hTrace ψ hψ]
      simp [he]
    rw [hz] at hTest
    simp [he] at hTest
  let C := c * (∫ x, ψ x ∂μ)
  let G (t : ℝ) := (∫ x, u x * ψ (x + ((t • v : Plane) : Torus basis)) ∂μ) + t * C
  have hDeriv : HasDerivAt G ((∫ x, u x * testDerivative ψ x v ∂μ) + C) 0 := by
    have hLinear : HasDerivAt (fun t : ℝ => t * C) C 0 := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const C)
    have hTranslate : HasDerivAt (fun t : ℝ => ∫ x, u x * ψ (x + ((t • v : Plane) : Torus basis)) ∂μ)
        (∫ x, u x * testDerivative ψ x v ∂μ) 0 := by
      simpa only [zero_smul, QuotientAddGroup.mk_zero, add_zero] using
        hasDerivAt_integral_mul_translate hu ψ hψ v 0
    exact hTranslate.add hLinear
  have hNear : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      b * ‖ψ‖ < ‖t⁻¹ • (G t - G 0)‖ := by
    have h := hDeriv.tendsto_slope_zero_right.norm.eventually (Ioi_mem_nhds hTest)
    simpa only [zero_add] using h
  filter_upwards [hNear] with t ht
  let y : Torus basis := ((t • v : Plane) : Torus basis)
  have hSub : Integrable (fun x => u (x - y) - u x + t * c) μ :=
    ((hu.comp_sub_right y).sub hu).add (integrable_const _)
  have hPair : G t - G 0 = ∫ x, (u (x - y) - u x + t * c) * ψ x ∂μ := by
    have hDiff : Integrable (fun x => u (x - y) - u x) μ := (hu.comp_sub_right y).sub hu
    have hψI : Integrable (fun x => ψ x) μ := ψ.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    simp_rw [add_mul]
    rw [integral_add (integral_mul_continuousMap_integrable hDiff ψ) (hψI.const_mul _),
      integral_sub_translate_mul hu, integral_const_mul]
    simp only [G, y, C, zero_smul, QuotientAddGroup.mk_zero, add_zero, zero_mul]
    ring
  have hBound : ‖t⁻¹ • (G t - G 0)‖ ≤ Q t * ‖ψ‖ := by
    rw [hPair, norm_smul, norm_inv]
    have h := mul_le_mul_of_nonneg_left (norm_integral_mul_continuousMap_le hSub ψ) (inv_nonneg.mpr (norm_nonneg t))
    apply h.trans_eq
    change ‖t‖⁻¹ * ((∫ x, ‖u (x - y) - u x + t * c‖ ∂μ) * ‖ψ‖) =
      ((∫ x, ‖u (x - y) - u x + t * c‖ ∂μ) / ‖t‖) * ‖ψ‖
    ring
  exact lt_of_mul_lt_mul_right (ht.trans_le hBound) hψN.le

/-- The `L¹` directional translation quotient of a density tends to the
total variation of its scalar boundary projection. -/
theorem tendsto_torusDirectionalIncrement_projectionMass
    (u : Lp ℝ 1 (latticeProbability basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val)
    (a : Plane) :
    let v := clockwiseQuarterTurn a
    Tendsto (fun t : ℝ => (∫ x, ‖u (x - ((t • v : Plane) : Torus basis)) - u x‖
      ∂latticeProbability basis) / ‖t‖) (𝓝[>] 0)
      (𝓝 ((vectorMeasureProjection a U).variation.real univ)) := by
  have hZero (ω : SmoothTorusOneForm basis) : densityBoundaryTrace basis u ω +
      (∫ q, ω.val q 0 ∂latticeProbability basis) = vectorMeasureOneFormEval U ω.val := by simpa using hU ω
  simpa using tendsto_torusAffineDirectionalIncrement_projectionMass u U 0 hZero a

end MinMax.FlatTorus
