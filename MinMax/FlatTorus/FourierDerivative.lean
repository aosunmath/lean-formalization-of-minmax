import MinMax.FlatTorus.DifferentiableTests
import MinMax.FlatTorus.FourierVariation
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Fourier indicator derivative as a functional

Testing the distributional derivative against differentiable functions
gives a linear functional bounded in the uniform norm. The directional
bound survives extension to all continuous functions, and the extensions
remain linear in the Euclidean direction.
-/

namespace MinMax.FlatTorus.LatticePolygon

open MeasureTheory Set

variable {basis : LatticeBasis} (P : LatticePolygon basis)

private theorem differentiableTest_integrable (f : P.continuousRealFourierSpace)
    (v : Plane) (ψ : differentiableTestAlgebra basis) :
    Integrable (fun x => negativeIndicator f.val x * testDerivative ψ.val x v) (latticeArea basis) :=
  integrable_negativeIndicator_mul f.val.continuous
    ((continuous_testDerivative ψ.property).clm_apply continuous_const)

private noncomputable def differentiableTestDerivative (f : P.continuousRealFourierSpace)
    (v : Plane) : differentiableTestAlgebra basis →ₗ[ℝ] ℝ where
  toFun ψ := ∫ x, negativeIndicator f.val x * testDerivative ψ.val x v ∂latticeArea basis
  map_add' ψ φ := by
    simp only [Subalgebra.coe_add, ContinuousMap.coe_add, testDerivative_add ψ.property φ.property,
      add_apply, mul_add]
    exact integral_add (P.differentiableTest_integrable f v ψ) (P.differentiableTest_integrable f v φ)
  map_smul' r ψ := by
    simp only [Subalgebra.coe_smul, ContinuousMap.coe_smul, testDerivative_smul ψ.property,
      smul_apply, smul_eq_mul, mul_left_comm (negativeIndicator f.val _)]
    exact integral_const_mul r _

private theorem norm_differentiableTestDerivative_le (f : P.continuousRealFourierSpace)
    (v : Plane) (ψ : differentiableTestAlgebra basis) :
    ‖P.differentiableTestDerivative f v ψ‖ ≤
      P.directionalWidth (clockwiseQuarterTurn v) * ‖ψ.val‖ := by
  rw [Real.norm_eq_abs]
  exact P.integral_negativeIndicator_derivative_le f (continuous_testDerivative ψ.property)
    (hasFDerivAt_testDerivative ψ.property) (norm_nonneg _) (fun x => ψ.val.norm_coe_le_norm x) v

private theorem denseRange_differentiableTestInclusion (basis : LatticeBasis) :
    DenseRange (differentiableTestAlgebra basis).toSubmodule.subtype := by
  change Dense (range (Subtype.val : differentiableTestAlgebra basis → C(Torus basis, ℝ)))
  rw [Subtype.range_coe]
  exact dense_differentiableTestAlgebra basis

/-- The directional derivative of a negative sublevel indicator, paired by
integration by parts with any continuous real test function. The sign corresponds
to pairing the indicator with the derivative of the test. -/
noncomputable def fourierDerivative (f : P.continuousRealFourierSpace) (v : Plane) :
    C(Torus basis, ℝ) →L[ℝ] ℝ :=
  (P.differentiableTestDerivative f v).extendOfNorm
    (differentiableTestAlgebra basis).toSubmodule.subtype

theorem fourierDerivative_apply_of_contDiff (f : P.continuousRealFourierSpace) (v : Plane)
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) :
    P.fourierDerivative f v ψ =
      ∫ x, negativeIndicator f.val x * testDerivative ψ x v ∂latticeArea basis := by
  exact LinearMap.extendOfNorm_eq
    (denseRange_differentiableTestInclusion basis)
    ⟨_, P.norm_differentiableTestDerivative_le f v⟩ ⟨ψ, hψ⟩

/-- The transverse weighted estimate extends from differentiable functions
to every continuous test, by adding the uniform approximation error to
the weight. -/
theorem abs_fourierDerivative_le_weighted (f : P.continuousRealFourierSpace) (w : lattice basis)
    (φ B : C(Torus basis, ℝ))
    (hinv : ∀ x t, B (x + latticeLine basis w t) = B x) (hφ : ∀ x, |φ x| ≤ B x) :
    |P.fourierDerivative f w φ| ≤
      P.directionalWidth (clockwiseQuarterTurn w) * ∫ x, B x ∂latticeProbability basis := by
  let W := P.directionalWidth (clockwiseQuarterTurn w)
  let μ := latticeProbability basis
  let m := ∫ x, B x ∂μ
  have hclosed : IsClosed {ψ : C(Torus basis, ℝ) |
      |P.fourierDerivative f w ψ| ≤ W * (m + ‖ψ - φ‖)} :=
    isClosed_le (P.fourierDerivative f w).continuous.abs (by fun_prop)
  have htest (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) :
      |P.fourierDerivative f w ψ| ≤ W * (m + ‖ψ - φ‖) := by
    let err := ‖ψ - φ‖
    have hpoint (x : Torus basis) : |ψ x| ≤ B x + err := by
      rw [show ψ x = φ x + (ψ - φ) x by simp [ContinuousMap.sub_apply]]
      refine (abs_add_le _ _).trans (add_le_add (hφ x) ?_)
      rw [← Real.norm_eq_abs]
      exact (ψ - φ).norm_coe_le_norm x
    rw [P.fourierDerivative_apply_of_contDiff f w ψ hψ]
    have hweighted := P.integral_negativeIndicator_latticeDerivative_le_weighted f w
      (B := fun x => B x + err) ((continuous_testDerivative hψ).clm_apply continuous_const)
      (hasDerivAt_latticeLine_of_hasFDerivAt (hasFDerivAt_testDerivative hψ) w)
      (B.continuous.add continuous_const) (fun x t => congrArg (· + err) (hinv x t))
      hpoint
    have hBint : Integrable B μ :=
      B.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add hBint (integrable_const err), integral_const, probReal_univ, one_smul] at hweighted
    exact hweighted
  have h := isClosed_property (denseRange_differentiableTestInclusion basis)
    (p := fun ψ => |P.fourierDerivative f w ψ| ≤ W * (m + ‖ψ - φ‖))
    hclosed (fun ψ => htest ψ.val ψ.property) φ
  simpa only [sub_self, norm_zero, add_zero] using h

/-- The norm of the continuous directional functional is bounded by the
rotated support width. -/
theorem norm_fourierDerivative_le (f : P.continuousRealFourierSpace) (v : Plane) :
    ‖P.fourierDerivative f v‖ ≤ P.directionalWidth (clockwiseQuarterTurn v) :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_differentiableTestInclusion basis)
    (mul_nonneg (by norm_num) (P.support_nonneg _)) (P.norm_differentiableTestDerivative_le f v)

/-- All the directional derivatives come from a single linear map of the
direction into bounded functionals. -/
noncomputable def fourierDerivativeLinear (f : P.continuousRealFourierSpace) :
    Plane →ₗ[ℝ] (C(Torus basis, ℝ) →L[ℝ] ℝ) where
  toFun := P.fourierDerivative f
  map_add' u v := by
    apply ContinuousLinearMap.ext
    refine isClosed_property (denseRange_differentiableTestInclusion basis)
      (p := fun ψ => P.fourierDerivative f (u + v) ψ =
        P.fourierDerivative f u ψ + P.fourierDerivative f v ψ) ?_ ?_
    · exact isClosed_eq (P.fourierDerivative f (u + v)).continuous
        ((P.fourierDerivative f u).continuous.add (P.fourierDerivative f v).continuous)
    · intro ψ
      change P.fourierDerivative f (u + v) ψ.val =
        P.fourierDerivative f u ψ.val + P.fourierDerivative f v ψ.val
      simp only [P.fourierDerivative_apply_of_contDiff f _ ψ.val ψ.property, map_add, mul_add]
      exact integral_add (P.differentiableTest_integrable f u ψ) (P.differentiableTest_integrable f v ψ)
  map_smul' r v := by
    apply ContinuousLinearMap.ext
    refine isClosed_property (denseRange_differentiableTestInclusion basis)
      (p := fun ψ => P.fourierDerivative f (r • v) ψ = r * P.fourierDerivative f v ψ) ?_ ?_
    · exact isClosed_eq (P.fourierDerivative f (r • v)).continuous
        ((P.fourierDerivative f v).continuous.const_smul r)
    · intro ψ
      change P.fourierDerivative f (r • v) ψ.val = r * P.fourierDerivative f v ψ.val
      simp only [P.fourierDerivative_apply_of_contDiff f _ ψ.val ψ.property, map_smul,
        smul_eq_mul, mul_left_comm (negativeIndicator f.val _)]
      exact integral_const_mul r _

end MinMax.FlatTorus.LatticePolygon
