import MinMax.FlatTorus.PlanarAffineBoundary
import MinMax.FlatTorus.PlanarBoundaryMeasure

/-!
# Relative boundary tests and even reflection

An even density on the plane pairs with an arbitrary test by twice the
pairing of its reflection-odd part on one half-plane. The odd test
vanishes on the tangent space of the mirror. Thus a relative bound on
one side gives a boundary bound for the even extension.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped InnerProductSpace

private theorem affinePlanarPullback_zero_apply (J : Plane ≃ₗᵢ[ℝ] Plane)
    (ω : Plane → Plane →L[ℝ] ℝ) (x v : Plane) :
    affinePlanarPullback J.toContinuousLinearEquiv.toContinuousLinearMap 0 ω x v = ω (J x) (J v) := by
  change ω (J x + 0) (J v) = _
  rw [add_zero]

set_option maxHeartbeats 1200000 in
private theorem planarReflection_halfPlane_measures (J : Plane ≃ₗᵢ[ℝ] Plane)
    (n : Plane →L[ℝ] ℝ) (hn : n ≠ 0) (hReverse : ∀ x, n (J x) = -n x) :
    let μ : Measure Plane := volume
    let S := {x : Plane | 0 < n x}
    let T := {x : Plane | n x < 0}
    (μ.restrict S + μ.restrict T = μ) ∧ (μ.restrict S).map J = μ.restrict T := by
  dsimp only
  let μ : Measure Plane := volume
  let S := {x : Plane | 0 < n x}
  let T := {x : Plane | n x < 0}
  have hS : MeasurableSet S := measurableSet_lt measurable_const n.continuous.measurable
  have hT : MeasurableSet T := measurableSet_lt n.continuous.measurable measurable_const
  have hNull : μ {x : Plane | n x = 0} = 0 := by
    have hKer : LinearMap.ker n.toLinearMap ≠ ⊤ := by
      intro h
      have he : n.toLinearMap = 0 := LinearMap.ker_eq_top.mp h
      apply hn
      apply ContinuousLinearMap.ext
      intro x
      exact LinearMap.congr_fun he x
    exact Measure.addHaar_submodule μ (LinearMap.ker n.toLinearMap) hKer
  have hST : μ.restrict S + μ.restrict T = μ := by
    have hAe : T =ᵐ[μ] Sᶜ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNull] with x hx
      change (n x < 0) = (¬ 0 < n x)
      change n x ≠ 0 at hx
      exact propext ⟨fun h => not_lt_of_ge h.le, fun h => lt_of_le_of_ne (le_of_not_gt h) hx⟩
    rw [Measure.restrict_congr_set hAe, Measure.restrict_add_restrict_compl hS]
  have hMap : (μ.restrict S).map J = μ.restrict T := by
    have hPre (t : Set Plane) : J ⁻¹' t ∩ S = J ⁻¹' (t ∩ T) := by
      ext x
      change (J x ∈ t ∧ 0 < n x) ↔ (J x ∈ t ∧ n (J x) < 0)
      rw [hReverse, neg_lt_zero]
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply J.continuous.measurable hs, Measure.restrict_apply (hs.preimage J.continuous.measurable),
      Measure.restrict_apply hs, hPre, ← Measure.map_apply J.continuous.measurable (hs.inter hT)]
    exact congrArg (fun ν : Measure Plane => ν (s ∩ T)) J.measurePreserving.map_eq
  exact ⟨hST, hMap⟩

set_option maxHeartbeats 950000 in
/-- The even extension of a planar density across a mirror has boundary
bounded by twice the relative bound on one half-plane. -/
theorem planarBoundary_test_bound_of_reflection_relative_bound
    (J : Plane ≃ₗᵢ[ℝ] Plane) (n : Plane →L[ℝ] ℝ) (hn : n ≠ 0)
    (hReverse : ∀ x, n (J x) = -n x)
    (hFix : ∀ x, n x = 0 → J x = x) (hDet : LinearMap.det J.toLinearEquiv.toLinearMap = -1)
    (u : Plane → ℝ) (hu : Integrable u volume) (hEven : ∀ᵐ x ∂(volume : Measure Plane), u (J x) = u x)
    (B : ℝ)
    (hRel : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∀ x, ‖ω x‖ ≤ 1) → (∀ x v, n x = 0 → n v = 0 → ω x v = 0) →
      |∫ x in {x | 0 < n x}, u x * planarExteriorDerivativeCoefficient ω x| ≤ B) :
    ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∀ x, ‖ω x‖ ≤ 1) → |∫ x, u x * planarExteriorDerivativeCoefficient ω x| ≤ 2 * B := by
  let μ : Measure Plane := volume
  let S := {x : Plane | 0 < n x}
  let T := {x : Plane | n x < 0}
  obtain ⟨hST, hMap⟩ := planarReflection_halfPlane_measures J n hn hReverse
  change μ.restrict S + μ.restrict T = μ at hST
  change (μ.restrict S).map J = μ.restrict T at hMap
  intro ω hω hωC hωNorm
  let L := J.toContinuousLinearEquiv.toContinuousLinearMap
  let α := affinePlanarPullback L 0 ω
  let η : Plane → Plane →L[ℝ] ℝ := fun x => (1 / 2 : ℝ) • (ω x - α x)
  have hα : ContDiff ℝ 1 α := contDiff_affinePlanarPullback L 0 hω
  have hαC : HasCompactSupport α := by
    let A : (Plane →L[ℝ] ℝ) → (Plane →L[ℝ] ℝ) := fun m => m.comp L
    have h := (hωC.comp_homeomorph J.toHomeomorph).comp_left (g := A) (by simp [A])
    convert h using 1
    funext x
    apply ContinuousLinearMap.ext
    intro v
    exact affinePlanarPullback_zero_apply J ω x v
  have hη : ContDiff ℝ 1 η := (hω.sub hα).const_smul (1 / 2 : ℝ)
  have hηC : HasCompactSupport η :=
    (hωC.sub hαC).comp_left (g := fun ℓ : Plane →L[ℝ] ℝ => (1 / 2 : ℝ) • ℓ) (smul_zero _)
  have hαNorm (x : Plane) : ‖α x‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖affinePlanarPullback L 0 ω x v‖ ≤ 1 * ‖v‖
    rw [affinePlanarPullback_zero_apply]
    exact ((ω (J x)).le_opNorm (J v)).trans (by rw [J.norm_map]; gcongr; exact hωNorm (J x))
  have hηNorm (x : Plane) : ‖η x‖ ≤ 1 := by
    change ‖(1 / 2 : ℝ) • (ω x - α x)‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := (norm_sub_le (ω x) (α x)).trans (add_le_add (hωNorm x) (hαNorm x))
    linarith
  have hTrace (x v : Plane) (hx : n x = 0) (hv : n v = 0) : η x v = 0 := by
    change (1 / 2 : ℝ) * (ω x v - affinePlanarPullback L 0 ω x v) = 0
    rw [affinePlanarPullback_zero_apply, hFix x hx, hFix v hv, sub_self, mul_zero]
  have hCurlα (x : Plane) : planarExteriorDerivativeCoefficient α x =
      -planarExteriorDerivativeCoefficient ω (J x) := by
    rw [planarExteriorDerivativeCoefficient_affinePlanarPullback L 0 x hω]
    change LinearMap.det J.toLinearEquiv.toLinearMap * planarExteriorDerivativeCoefficient ω (J x + 0) = _
    rw [hDet, add_zero, neg_one_mul]
  have hCurlη (x : Plane) : planarExteriorDerivativeCoefficient η x =
      (1 / 2 : ℝ) * (planarExteriorDerivativeCoefficient ω x - planarExteriorDerivativeCoefficient α x) := by
    have hDeriv : fderiv ℝ η x = (1 / 2 : ℝ) • (fderiv ℝ ω x - fderiv ℝ α x) :=
      (((hω.differentiable one_ne_zero x).hasFDerivAt.sub
        (hα.differentiable one_ne_zero x).hasFDerivAt).const_smul (1 / 2 : ℝ)).fderiv
    simp only [planarExteriorDerivativeCoefficient, hDeriv, smul_apply, sub_apply, smul_eq_mul]
    ring
  have hInt (β : Plane → Plane →L[ℝ] ℝ) (hβ : ContDiff ℝ 1 β) (hβC : HasCompactSupport β) :
      Integrable (fun x => u x * planarExteriorDerivativeCoefficient β x) μ := by
    have hCont := continuous_planarExteriorDerivativeCoefficient hβ
    obtain ⟨C, hC⟩ := (hasCompactSupport_planarExteriorDerivativeCoefficient hβC).exists_bound_of_continuous hCont
    exact hu.mul_bdd hCont.aestronglyMeasurable (Eventually.of_forall hC)
  have hIntegral : (∫ x, u x * planarExteriorDerivativeCoefficient ω x ∂μ) =
      2 * ∫ x in S, u x * planarExteriorDerivativeCoefficient η x ∂μ := by
    have hPullIntegral : (∫ x in T, u x * planarExteriorDerivativeCoefficient ω x ∂μ) =
        ∫ x in S, -(u x * planarExteriorDerivativeCoefficient α x) ∂μ := by
      rw [← hMap, integral_map J.continuous.measurable.aemeasurable]
      · apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hEven] with x hx
        rw [hx, hCurlα]
        ring
      · rw [hMap]
        exact ((hInt ω hω hωC).restrict (s := T)).aestronglyMeasurable
    have hNeg : (∫ x in S, -(u x * planarExteriorDerivativeCoefficient α x) ∂μ) =
        -(∫ x in S, u x * planarExteriorDerivativeCoefficient α x ∂μ) := integral_neg _
    conv_lhs => rw [← hST]
    rw [integral_add_measure (hInt ω hω hωC).restrict (hInt ω hω hωC).restrict,
      hPullIntegral, hNeg, ← sub_eq_add_neg,
      ← integral_sub (hInt ω hω hωC).restrict (hInt α hα hαC).restrict, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [hCurlη]
    ring
  rw [hIntegral, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact mul_le_mul_of_nonneg_left (hRel η hη hηC hηNorm hTrace) (by norm_num)

/-- A compactly supported smooth unit-test bound gives a finite planar
vector-measure boundary. -/
theorem exists_planarDensityBoundary_of_boundary_test_bound (u : Lp ℝ 1 (volume : Measure Plane))
    {B : ℝ}
    (hTest : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∀ x, ‖ω x‖ ≤ 1) → |∫ x, u x * planarExteriorDerivativeCoefficient ω x| ≤ B) :
    ∃ U : VectorMeasure Plane Plane, IsFiniteMeasure U.variation ∧ HasPlanarDensityBoundary u U := by
  apply exists_planarDensityBoundary_of_planarVariation u
  intro ψ hψ hψC hψNorm v
  by_cases hv : v = 0
  · simp [hv]
  let r := ‖v‖⁻¹
  let a := (-r) • clockwiseQuarterTurn v
  have hr : 0 ≤ r := inv_nonneg.mpr (norm_nonneg v)
  have hvPos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ha : ‖a‖ = 1 := by
    rw [show a = (-r) • clockwiseQuarterTurn v from rfl, norm_smul, norm_neg,
      Real.norm_of_nonneg hr, LatticePolygon.norm_clockwiseQuarterTurn]
    exact inv_mul_cancel₀ hvPos.ne'
  have hQuarter : clockwiseQuarterTurn (clockwiseQuarterTurn v) = -v := by
    ext i
    fin_cases i <;> simp [clockwiseQuarterTurn]
  have hDirection : clockwiseQuarterTurn a = r • v := by
    rw [show a = (-r) • clockwiseQuarterTurn v from rfl, clockwiseQuarterTurn_smul, hQuarter, neg_smul, smul_neg, neg_neg]
  let ℓ := innerSL ℝ a
  let ω (x : Plane) := ψ x • ℓ
  have hω : ContDiff ℝ 1 ω := hψ.smul contDiff_const
  have hωC : HasCompactSupport ω :=
    hψC.comp_left (g := fun c : ℝ => c • ℓ) (zero_smul ℝ ℓ)
  have hUnit (x : Plane) : ‖ω x‖ ≤ 1 := by
    change ‖ψ x • ℓ‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, show ‖ℓ‖ = 1 by rw [innerSL_apply_norm, ha], mul_one]
    exact hψNorm x
  have hCurl (x : Plane) : planarExteriorDerivativeCoefficient ω x = r * fderiv ℝ ψ x v := by
    have hD : fderiv ℝ ω x = (ContinuousLinearMap.smulRight (fderiv ℝ ψ x) ℓ) := by
      exact (((hψ.differentiable one_ne_zero x).hasFDerivAt).smul_const ℓ).fderiv
    have hℓ (i : Fin 2) : ℓ (coordinateVector i) = a i := by
      simp [ℓ, coordinateVector, innerSL_apply_apply, EuclideanSpace.inner_single_right]
    have hCoord : clockwiseQuarterTurn a = a 1 • coordinateVector 0 - a 0 • coordinateVector 1 := by
      ext i
      fin_cases i <;> simp [coordinateVector, clockwiseQuarterTurn, PiLp.smul_apply, PiLp.sub_apply]
    calc
      _ = fderiv ℝ ψ x (clockwiseQuarterTurn a) := by
        rw [planarExteriorDerivativeCoefficient, hD, hCoord, map_sub, map_smul, map_smul]
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, hℓ, smul_eq_mul]
        ring
      _ = _ := by rw [hDirection, map_smul, smul_eq_mul]
  have h := hTest ω hω hωC hUnit
  simp_rw [hCurl, mul_left_comm (u _)] at h
  rw [integral_const_mul, abs_mul, abs_of_nonneg hr] at h
  exact (inv_mul_le_iff₀ hvPos).mp h |>.trans_eq (mul_comm _ _)

/-- A finite relative test bound on one side of a mirror gives a finite
vector-measure boundary for the even extension. -/
theorem exists_planarDensityBoundary_of_reflection_relative_bound
    (J : Plane ≃ₗᵢ[ℝ] Plane) (n : Plane →L[ℝ] ℝ) (hn : n ≠ 0)
    (hReverse : ∀ x, n (J x) = -n x)
    (hFix : ∀ x, n x = 0 → J x = x) (hDet : LinearMap.det J.toLinearEquiv.toLinearMap = -1)
    (u : Lp ℝ 1 (volume : Measure Plane)) (hEven : ∀ᵐ x ∂(volume : Measure Plane), u (J x) = u x)
    (B : ℝ)
    (hRel : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∀ x, ‖ω x‖ ≤ 1) → (∀ x v, n x = 0 → n v = 0 → ω x v = 0) →
      |∫ x in {x | 0 < n x}, u x * planarExteriorDerivativeCoefficient ω x| ≤ B) :
    ∃ U : VectorMeasure Plane Plane, IsFiniteMeasure U.variation ∧ HasPlanarDensityBoundary u U :=
  exists_planarDensityBoundary_of_boundary_test_bound u
    (planarBoundary_test_bound_of_reflection_relative_bound J n hn hReverse hFix hDet u
      (L1.integrable_coeFn u) hEven B hRel)

end MinMax.FlatTorus
