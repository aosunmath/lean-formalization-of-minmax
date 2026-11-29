import MinMax.FlatTorus.AffineDensityRepresentatives

/-!
# Smooth boundary tests near a mirror

For an invariant indicator and a reversing involution, taking the odd
part of a one-form preserves its boundary evaluation. The odd test
vanishes on tangent directions at the mirror.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem pullbackOneForm_apply_apply (g : G) (ω : ContinuousOneForm basis)
    (x : Torus basis) (v : Plane) :
    A.pullbackOneForm g ω x v = ω (A.smulHomeomorph g x) (A.linear g v) := rfl

/-- Antisymmetrization preserves the boundary test of an invariant indicator,
does not increase the pointwise unit bound, and kills mirror tangents. -/
theorem exists_odd_smooth_boundary_test_of_reflection
    (g : G) (hgg : g * g = 1) (hdet : LinearMap.det (A.linear g).toLinearMap = -1)
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ᵐ x ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ x) = f.val x)
    (ω : SmoothTorusOneForm basis) (hω : ∀ x, ‖ω.val x‖ ≤ 1) :
    ∃ η : SmoothTorusOneForm basis, (∀ x, ‖η.val x‖ ≤ 1) ∧
      areaDensityBoundary η.val η.property f.val = areaDensityBoundary ω.val ω.property f.val ∧
      A.pullbackOneForm g η.val = -η.val ∧
      ∀ (x : Torus basis) (v : Plane), A.smulHomeomorph g x = x → A.linear g v = v → η.val x v = 0 := by
  let := A.torusMulAction
  let ι := A.smulHomeomorph g
  let L := A.linear g
  have hι (x : Torus basis) : ι (ι x) = x := by
    change g • g • x = x
    rw [← mul_smul, hgg, one_smul]
  have hL (v : Plane) : L (L v) = v := by
    change (A.linear g * A.linear g) v = v
    rw [← map_mul, hgg, map_one]
    rfl
  let α := A.pullbackSmoothOneForm g ω
  let η : SmoothTorusOneForm basis :=
    ⟨(1 / 2 : ℝ) • (ω.val - α.val), contDiff_const.smul (ω.property.sub α.property)⟩
  have hUnitα (x : Torus basis) : ‖α.val x‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖A.pullbackOneForm g ω.val x v‖ ≤ 1 * ‖v‖
    rw [A.pullbackOneForm_apply_apply]
    exact ((ω.val (ι x)).le_opNorm (L v)).trans (by rw [L.norm_map]; gcongr; exact hω (ι x))
  have hη (x : Torus basis) : ‖η.val x‖ ≤ 1 := by
    change ‖(1 / 2 : ℝ) • (ω.val x - α.val x)‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := (norm_sub_le (ω.val x) (α.val x)).trans (add_le_add (hω x) (hUnitα x))
    linarith
  have hTraceα : areaDensityBoundary α.val α.property f.val = -areaDensityBoundary ω.val ω.property f.val := by
    have hfTrans : A.transportDensity g 1 f.val = f.val := by
      apply Lp.ext
      filter_upwards [A.ae_transportDensity g 1 f.val, hf] with x hx he
      rw [hx, he, one_mul]
    have h := A.transportDensity_boundary g 1 f.val ω
    rw [hfTrans, one_mul, hdet, neg_one_mul] at h
    change areaDensityBoundary ω.val ω.property f.val = -areaDensityBoundary α.val α.property f.val at h
    linarith only [h]
  have hCurl (x : Torus basis) : exteriorDerivativeCoefficient η.val x =
      (1 / 2 : ℝ) * (exteriorDerivativeCoefficient ω.val x - exteriorDerivativeCoefficient α.val x) := by
    have hSub : testDerivative (⇑(ω.val - α.val)) x = testDerivative ω.val x - testDerivative α.val x := by
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [testDerivative_coe]
      exact ((hasFDerivAt_testDerivative ω.property p).sub (hasFDerivAt_testDerivative α.property p)).fderiv
    have hScale : testDerivative η.val x = (1 / 2 : ℝ) • testDerivative (⇑(ω.val - α.val)) x := by
      change testDerivative ((1 / 2 : ℝ) • ⇑(ω.val - α.val)) x = _
      exact testDerivative_smul (ψ := ⇑(ω.val - α.val)) (ω.property.sub α.property) _ _
    simp only [exteriorDerivativeCoefficient, hScale, hSub, smul_apply, sub_apply, smul_eq_mul]
    ring
  have hTraceη : areaDensityBoundary η.val η.property f.val = areaDensityBoundary ω.val ω.property f.val := by
    let μ := latticeArea basis
    have hInt (β : SmoothTorusOneForm basis) : Integrable
        (fun x => f.val x * exteriorDerivativeCoefficient β.val x) μ := by
      let F : C(Torus basis, ℝ) := ⟨_, LatticePolygon.continuous_exteriorDerivativeCoefficient β.val β.property⟩
      exact (L1.integrable_coeFn f.val).mul_bdd F.continuous.aestronglyMeasurable
        (Eventually.of_forall F.norm_coe_le_norm)
    have he : areaDensityBoundary η.val η.property f.val = (1 / 2 : ℝ) *
        (areaDensityBoundary ω.val ω.property f.val - areaDensityBoundary α.val α.property f.val) := by
      rw [areaDensityBoundary_apply, areaDensityBoundary_apply, areaDensityBoundary_apply,
        ← integral_sub (hInt ω) (hInt α), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [hCurl]
      ring
    rw [he, hTraceα]
    ring
  have hOdd : A.pullbackOneForm g η.val = -η.val := by
    apply ContinuousMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    rw [A.pullbackOneForm_apply_apply]
    change (1 / 2 : ℝ) * (ω.val (ι x) (L v) - A.pullbackOneForm g ω.val (ι x) (L v)) =
      -((1 / 2 : ℝ) * (ω.val x v - A.pullbackOneForm g ω.val x v))
    rw [A.pullbackOneForm_apply_apply, A.pullbackOneForm_apply_apply, hι, hL]
    ring
  refine ⟨η, hη, hTraceη, hOdd, ?_⟩
  intro x v hx hv
  have he := congrArg (fun β : ContinuousOneForm basis => β x v) hOdd
  rw [A.pullbackOneForm_apply_apply, hx, hv] at he
  change η.val x v = -(η.val x v) at he
  linarith

end MinMax.FlatTorus.AffineTorusAction
