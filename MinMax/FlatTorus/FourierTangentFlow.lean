import MinMax.FlatTorus.FourierDifferentiation
import MinMax.FlatTorus.GlobalIntegralCurve
import MinMax.FlatTorus.LoopMeasureEvaluation
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Unit-speed tangent flow on regular Fourier levels

The rotated Fourier gradient is divided by the square root of the sum
of its squared norm and the squared level discrepancy. The denominator
is positive everywhere at a regular level. On the level it is the
norm of the gradient, so the flow has unit speed there.
-/

namespace MinMax.FlatTorus

open Function Set
open scoped InnerProductSpace NNReal

variable {basis : LatticeBasis} {P : LatticePolygon basis}

/-- The gradient in the orthonormal coordinates of the covering plane. -/
noncomputable def fourierGradient (f : P.continuousRealFourierSpace) (q : Torus basis) : Plane :=
  WithLp.toLp 2 fun i => testDerivative f.val q (coordinateVector i)

@[simp] theorem fourierGradient_apply (f : P.continuousRealFourierSpace) (q : Torus basis)
    (i : Fin 2) : fourierGradient f q i = testDerivative f.val q (coordinateVector i) := rfl

theorem testDerivative_eq_inner_fourierGradient (f : P.continuousRealFourierSpace)
    (q : Torus basis) (v : Plane) : testDerivative f.val q v = ⟪fourierGradient f q, v⟫_ℝ := by
  rw [oneForm_apply_eq_coordinate_sum, PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private noncomputable def tangentDenominatorSq (f : P.continuousRealFourierSpace)
    (s : ℝ) (q : Torus basis) : ℝ :=
  ‖fourierGradient f q‖ ^ 2 + (f.val q - s) ^ 2

private theorem tangentDenominatorSq_pos (f : P.continuousRealFourierSpace) {s : ℝ}
    (hs : IsRegularFourierLevel f s) (q : Torus basis) : 0 < tangentDenominatorSq f s q := by
  by_cases h : f.val q = s
  · have hG : fourierGradient f q ≠ 0 := by
      intro hG
      apply hs q h
      ext v
      simp [testDerivative_eq_inner_fourierGradient, hG]
    simp [tangentDenominatorSq, h, sq_pos_of_pos (norm_pos_iff.mpr hG)]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

/-- A bounded tangent field with unit norm on the prescribed regular level. -/
noncomputable def fourierTangentField (f : P.continuousRealFourierSpace) (s : ℝ)
    (q : Torus basis) : Plane :=
  (Real.sqrt (tangentDenominatorSq f s q))⁻¹ • clockwiseQuarterTurn (fourierGradient f q)

theorem testDerivative_fourierTangentField (f : P.continuousRealFourierSpace) (s : ℝ)
    (q : Torus basis) : testDerivative f.val q (fourierTangentField f s q) = 0 := by
  rw [testDerivative_eq_inner_fourierGradient, fourierTangentField, real_inner_smul_right,
    real_inner_comm, inner_clockwiseQuarterTurn]
  ring

theorem norm_fourierTangentField_le (f : P.continuousRealFourierSpace) {s : ℝ}
    (hs : IsRegularFourierLevel f s) (q : Torus basis) : ‖fourierTangentField f s q‖ ≤ 1 := by
  have hPos := Real.sqrt_pos_of_pos (tangentDenominatorSq_pos f hs q)
  rw [fourierTangentField, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPos),
    LatticePolygon.norm_clockwiseQuarterTurn, ← div_eq_inv_mul, div_le_iff₀ hPos, one_mul]
  rw [← Real.sqrt_sq (norm_nonneg (fourierGradient f q))]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem norm_fourierTangentField_of_level (f : P.continuousRealFourierSpace) {s : ℝ}
    (hs : IsRegularFourierLevel f s) {q : Torus basis} (hq : f.val q = s) :
    ‖fourierTangentField f s q‖ = 1 := by
  have hPos := Real.sqrt_pos_of_pos (tangentDenominatorSq_pos f hs q)
  rw [fourierTangentField, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPos),
    LatticePolygon.norm_clockwiseQuarterTurn, tangentDenominatorSq, hq, sub_self, zero_pow (by decide),
    add_zero, Real.sqrt_sq (norm_nonneg _), inv_mul_cancel₀]
  intro hn
  simp [tangentDenominatorSq, hq, hn] at hPos

theorem fourierTangentField_eq_normalized_rotation_of_level (f : P.continuousRealFourierSpace)
    {s : ℝ} {q : Torus basis} (hq : f.val q = s) :
    fourierTangentField f s q = (‖fourierGradient f q‖)⁻¹ • clockwiseQuarterTurn (fourierGradient f q) := by
  simp [fourierTangentField, tangentDenominatorSq, hq, Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 500000 in
theorem contDiff_fourierTangentField (f : P.continuousRealFourierSpace) {s : ℝ}
    (hs : IsRegularFourierLevel f s) :
    ContDiff ℝ 1 (fun x : Plane => fourierTangentField f s (x : Torus basis)) := by
  have hCoord (i : Fin 2) :
      ContDiff ℝ 1 (fun x : Plane => fourierGradient f (x : Torus basis) i) := by
    simpa only [fourierGradient_apply, LatticePolygon.fourierDirectionalDerivative_apply] using
      P.contDiff_continuousRealFourierSpace (P.fourierDirectionalDerivative f (coordinateVector i))
  have hRot : ContDiff ℝ 1 (fun x : Plane => clockwiseQuarterTurn (fourierGradient f (x : Torus basis))) := by
    apply contDiff_piLp' 2
    intro i
    fin_cases i
    · exact hCoord 1
    · exact (hCoord 0).neg
  have hDen : ContDiff ℝ 1 (fun x : Plane => tangentDenominatorSq f s (x : Torus basis)) := by
    have hSq : ContDiff ℝ 1 (fun x : Plane => ‖fourierGradient f (x : Torus basis)‖ ^ 2) := by
      exact (contDiff_piLp' 2 hCoord).norm_sq ℝ
    exact hSq.add (((P.contDiff_continuousRealFourierSpace f).sub contDiff_const).pow 2)
  have hInv : ContDiff ℝ 1 (fun x : Plane => (Real.sqrt (tangentDenominatorSq f s (x : Torus basis)))⁻¹) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hp := tangentDenominatorSq_pos f hs (x : Torus basis)
    exact ((Real.contDiffAt_sqrt hp.ne').comp x hDen.contDiffAt).inv (Real.sqrt_pos_of_pos hp).ne'
  exact hInv.smul hRot

theorem continuous_fourierTangentField (f : P.continuousRealFourierSpace) {s : ℝ}
    (hs : IsRegularFourierLevel f s) : Continuous (fourierTangentField f s) :=
  (QuotientAddGroup.isQuotientMap_mk (lattice basis).toAddSubgroup).continuous_iff.mpr
    (contDiff_fourierTangentField f hs).continuous

/-- Smooth periodic lifts have a global Lipschitz bound, by compactness of the derivative on the torus. -/
theorem exists_lipschitzWith_periodicLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Torus basis → E} (hF : ContDiff ℝ 1 (fun x : Plane => F (x : Torus basis))) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x : Plane => F (x : Torus basis)) := by
  let D : C(Torus basis, Plane →L[ℝ] E) := ⟨testDerivative F, continuous_testDerivative hF⟩
  refine ⟨‖D‖₊, lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable one_ne_zero) (fun x => ?_)⟩
  rw [← testDerivative_coe F]
  exact D.norm_coe_le_norm (x : Torus basis)

/-- Through each lift of a point on a regular Fourier level there is a global unit-speed integral curve. -/
theorem exists_unitSpeed_fourierTangentCurve (f : P.continuousRealFourierSpace) {s : ℝ}
    (hs : IsRegularFourierLevel f s) {x : Plane} (hx : f.val (x : Torus basis) = s) :
    ∃ γ : ℝ → Plane, γ 0 = x ∧
      (∀ t, HasDerivAt γ (fourierTangentField f s (γ t : Torus basis)) t) ∧
      (∀ t, f.val (γ t : Torus basis) = s) ∧ ∀ t, ‖deriv γ t‖ = 1 := by
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_periodicLift (contDiff_fourierTangentField f hs)
  obtain ⟨γ, hγ, hDeriv⟩ := exists_globalIntegralCurve_of_bounded_lipschitz _ (L := 1) hLip
    (fun y => norm_fourierTangentField_le f hs (y : Torus basis)) x
  let u (t : ℝ) := f.val (γ t : Torus basis)
  have hu (t : ℝ) : HasDerivAt u 0 t := by
    have h := (hasFDerivAt_testDerivative (P.contDiff_continuousRealFourierSpace f) (γ t)).comp_hasDerivAt t
      (hDeriv t)
    rwa [testDerivative_fourierTangentField] at h
  have hLevel (t : ℝ) : u t = s := by
    rw [is_const_of_deriv_eq_zero (fun t => (hu t).differentiableAt) (fun t => (hu t).deriv) t 0]
    exact show f.val (γ 0 : Torus basis) = s by rwa [hγ]
  refine ⟨γ, hγ, hDeriv, hLevel, fun t => ?_⟩
  rw [(hDeriv t).deriv]
  exact norm_fourierTangentField_of_level f hs (hLevel t)

end MinMax.FlatTorus
