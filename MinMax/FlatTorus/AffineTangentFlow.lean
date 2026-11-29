import MinMax.FlatTorus.FourierTangentFlow
import MinMax.FlatTorus.RegularAffineLevels
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tangent flow on regular affine Fourier phases

The affine Fourier gradient is the periodic Fourier gradient plus the
constant gradient of the linear height.  A circle-valued discrepancy from a
chosen phase makes its normalized quarter-turn a globally smooth periodic
field, without differentiating the circle-valued phase.  Its lifted flow
preserves the real affine height.
-/

namespace MinMax.FlatTorus

open Function Set
open scoped InnerProductSpace NNReal

variable {basis : LatticeBasis} {P : LatticePolygon basis}

/-- The gradient of the lifted Fourier polynomial plus a linear height. -/
noncomputable def affineFourierGradient (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (q : Torus basis) : Plane :=
  WithLp.toLp 2 fun i => testDerivative f.val q (coordinateVector i) + ℓ (coordinateVector i)

@[simp] theorem affineFourierGradient_apply (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (q : Torus basis) (i : Fin 2) :
    affineFourierGradient f ℓ q i =
      testDerivative f.val q (coordinateVector i) + ℓ (coordinateVector i) := rfl

theorem affineDifferential_eq_inner_affineFourierGradient
    (f : P.continuousRealFourierSpace) (ℓ : Plane →L[ℝ] ℝ)
    (q : Torus basis) (v : Plane) :
    testDerivative f.val q v + ℓ v = ⟪affineFourierGradient f ℓ q, v⟫_ℝ := by
  rw [testDerivative_eq_inner_fourierGradient, oneForm_apply_eq_coordinate_sum,
    PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
  simp [affineFourierGradient_apply, fourierGradient_apply, mul_comm]
  ring

theorem fderiv_affineFourierHeight (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (p : Plane) :
    fderiv ℝ (fun q : Plane => f.val (q : Torus basis) + ℓ q) p =
      testDerivative f.val (p : Torus basis) + ℓ := by
  exact (((hasFDerivAt_testDerivative (P.contDiff_continuousRealFourierSpace f) p).add
    ℓ.hasFDerivAt).fderiv)

/-- Squared circle distance from the selected affine phase.  This is periodic
even though the lifted affine height is not. -/
noncomputable def affinePhaseDiscrepancySq (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) (s : ℝ)
    (q : Torus basis) : ℝ :=
  ‖((AddCircle.toCircle (affineFourierPhase f ℓ hℓ q) : Circle) : ℂ) -
    ((AddCircle.toCircle (s : AddCircle (1 : ℝ)) : Circle) : ℂ)‖ ^ 2

@[simp] theorem affinePhaseDiscrepancySq_coe (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) (s : ℝ) (p : Plane) :
    affinePhaseDiscrepancySq f ℓ hℓ s (p : Torus basis) =
      ‖Complex.exp (↑(2 * Real.pi * f.val (p : Torus basis)) * Complex.I) *
          Complex.exp (↑(2 * Real.pi * ℓ p) * Complex.I) -
        Complex.exp (↑(2 * Real.pi * s) * Complex.I)‖ ^ 2 := by
  rw [affinePhaseDiscrepancySq, affineFourierPhase_coe, AddCircle.toCircle_add]
  simp only [AddCircle.toCircle_apply_mk, Circle.coe_exp, Circle.coe_mul]
  norm_num only [div_one]

theorem affinePhaseDiscrepancySq_nonneg (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) (s : ℝ)
    (q : Torus basis) : 0 ≤ affinePhaseDiscrepancySq f ℓ hℓ s q :=
  sq_nonneg _

theorem affinePhaseDiscrepancySq_eq_zero_iff (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) (s : ℝ)
    (q : Torus basis) :
    affinePhaseDiscrepancySq f ℓ hℓ s q = 0 ↔
      q ∈ affineFourierLevel f ℓ hℓ s := by
  rw [affinePhaseDiscrepancySq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    change affineFourierPhase f ℓ hℓ q = (s : AddCircle (1 : ℝ))
    apply AddCircle.injective_toCircle one_ne_zero
    exact Subtype.ext h
  · intro h
    change affineFourierPhase f ℓ hℓ q = (s : AddCircle (1 : ℝ)) at h
    exact congrArg (fun z : Circle => (z : ℂ))
      (congrArg AddCircle.toCircle h)

private noncomputable def affineTangentDenominatorSq
    (f : P.continuousRealFourierSpace) (ℓ : Plane →L[ℝ] ℝ)
    (hℓ : IsLatticeIntegral basis ℓ) (s : ℝ) (q : Torus basis) : ℝ :=
  ‖affineFourierGradient f ℓ q‖ ^ 2 + affinePhaseDiscrepancySq f ℓ hℓ s q

theorem affineTangentDenominatorSq_pos (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f ℓ s) (q : Torus basis) :
    0 < affineTangentDenominatorSq f ℓ hℓ s q := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
  by_contra h
  have hNonpos : affineTangentDenominatorSq f ℓ hℓ s (p : Torus basis) ≤ 0 :=
    le_of_not_gt h
  have hNorm : ‖affineFourierGradient f ℓ (p : Torus basis)‖ = 0 := by
    have hSq : ‖affineFourierGradient f ℓ (p : Torus basis)‖ ^ 2 = 0 := by
      apply le_antisymm
      · exact (le_add_of_nonneg_right
          (affinePhaseDiscrepancySq_nonneg f ℓ hℓ s (p : Torus basis))).trans
          (by simpa only [affineTangentDenominatorSq] using hNonpos)
      · exact sq_nonneg _
    exact sq_eq_zero_iff.mp hSq
  have hDisc : affinePhaseDiscrepancySq f ℓ hℓ s (p : Torus basis) = 0 := by
    apply le_antisymm
    · exact (le_add_of_nonneg_left
          (sq_nonneg ‖affineFourierGradient f ℓ (p : Torus basis)‖)).trans
          (by simpa only [affineTangentDenominatorSq] using hNonpos)
    · exact affinePhaseDiscrepancySq_nonneg f ℓ hℓ s (p : Torus basis)
  obtain ⟨n, hn⟩ := (mem_affineFourierLevel_coe_iff f ℓ hℓ s p).mp
    ((affinePhaseDiscrepancySq_eq_zero_iff f ℓ hℓ s (p : Torus basis)).mp hDisc)
  apply hs n p hn
  rw [fderiv_affineFourierHeight]
  ext v
  rw [add_apply, affineDifferential_eq_inner_affineFourierGradient]
  simp [norm_eq_zero.mp hNorm]

/-- The normalized clockwise rotation of the affine Fourier gradient. -/
noncomputable def affineTangentField (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) (s : ℝ)
    (q : Torus basis) : Plane :=
  (Real.sqrt (affineTangentDenominatorSq f ℓ hℓ s q))⁻¹ •
    clockwiseQuarterTurn (affineFourierGradient f ℓ q)

/-- On the phase level, the tangent field is the normalized rotation of
the affine gradient. -/
theorem affineTangentField_eq_normalized_rotation_of_level (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ} {q : Torus basis}
    (hq : q ∈ affineFourierLevel f ℓ hℓ s) :
    affineTangentField f ℓ hℓ s q = (‖affineFourierGradient f ℓ q‖)⁻¹ •
      clockwiseQuarterTurn (affineFourierGradient f ℓ q) := by
  rw [affineTangentField, affineTangentDenominatorSq, (affinePhaseDiscrepancySq_eq_zero_iff f ℓ hℓ s q).mpr hq,
    add_zero, Real.sqrt_sq (norm_nonneg _)]

theorem fderiv_affineFourierHeight_affineTangentField
    (f : P.continuousRealFourierSpace) (ℓ : Plane →L[ℝ] ℝ)
    (hℓ : IsLatticeIntegral basis ℓ) (s : ℝ) (p : Plane) :
    fderiv ℝ (fun q : Plane => f.val (q : Torus basis) + ℓ q) p
      (affineTangentField f ℓ hℓ s (p : Torus basis)) = 0 := by
  rw [fderiv_affineFourierHeight, add_apply,
    affineDifferential_eq_inner_affineFourierGradient, affineTangentField,
    real_inner_smul_right, real_inner_comm, inner_clockwiseQuarterTurn]
  ring

theorem norm_affineTangentField_le (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f ℓ s) (q : Torus basis) :
    ‖affineTangentField f ℓ hℓ s q‖ ≤ 1 := by
  have hPos := Real.sqrt_pos_of_pos (affineTangentDenominatorSq_pos f ℓ hℓ hs q)
  rw [affineTangentField, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPos),
    LatticePolygon.norm_clockwiseQuarterTurn, ← div_eq_inv_mul, div_le_iff₀ hPos, one_mul]
  rw [← Real.sqrt_sq (norm_nonneg (affineFourierGradient f ℓ q))]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right
    (affinePhaseDiscrepancySq_nonneg f ℓ hℓ s q))

theorem norm_affineTangentField_of_mem_level (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f ℓ s) {q : Torus basis}
    (hq : q ∈ affineFourierLevel f ℓ hℓ s) :
    ‖affineTangentField f ℓ hℓ s q‖ = 1 := by
  have hPos := Real.sqrt_pos_of_pos (affineTangentDenominatorSq_pos f ℓ hℓ hs q)
  have hDisc : affinePhaseDiscrepancySq f ℓ hℓ s q = 0 :=
    (affinePhaseDiscrepancySq_eq_zero_iff f ℓ hℓ s q).mpr hq
  rw [affineTangentField, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPos),
    LatticePolygon.norm_clockwiseQuarterTurn, affineTangentDenominatorSq, hDisc, add_zero,
    Real.sqrt_sq (norm_nonneg _), inv_mul_cancel₀]
  intro hn
  simp [affineTangentDenominatorSq, hn, hDisc] at hPos

set_option maxHeartbeats 750000 in
theorem contDiff_affineTangentField (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f ℓ s) :
    ContDiff ℝ 1 (fun p : Plane => affineTangentField f ℓ hℓ s (p : Torus basis)) := by
  have hCoord (i : Fin 2) :
      ContDiff ℝ 1 (fun p : Plane => affineFourierGradient f ℓ (p : Torus basis) i) := by
    simpa only [affineFourierGradient_apply,
      LatticePolygon.fourierDirectionalDerivative_apply] using
      (P.contDiff_continuousRealFourierSpace
        (P.fourierDirectionalDerivative f (coordinateVector i))).add contDiff_const
  have hGrad : ContDiff ℝ 1
      (fun p : Plane => affineFourierGradient f ℓ (p : Torus basis)) :=
    contDiff_piLp' 2 hCoord
  have hRot : ContDiff ℝ 1
      (fun p : Plane => clockwiseQuarterTurn (affineFourierGradient f ℓ (p : Torus basis))) := by
    apply contDiff_piLp' 2
    intro i
    fin_cases i
    · exact hCoord 1
    · exact (hCoord 0).neg
  have hFourier := P.contDiff_continuousRealFourierSpace f
  have hExpFourier : ContDiff ℝ 1 (fun p : Plane =>
      Complex.exp (↑(2 * Real.pi * f.val (p : Torus basis)) * Complex.I)) := by
    have hReal : ContDiff ℝ 1 (fun p : Plane => 2 * Real.pi * f.val (p : Torus basis)) :=
      contDiff_const.mul hFourier
    exact ((Complex.ofRealCLM.contDiff.comp hReal).mul contDiff_const).cexp
  have hExpHeight : ContDiff ℝ 1 (fun p : Plane =>
      Complex.exp (↑(2 * Real.pi * ℓ p) * Complex.I)) := by
    have hReal : ContDiff ℝ 1 (fun p : Plane => 2 * Real.pi * ℓ p) :=
      contDiff_const.mul ℓ.contDiff
    exact ((Complex.ofRealCLM.contDiff.comp hReal).mul contDiff_const).cexp
  have hDisc : ContDiff ℝ 1
      (fun p : Plane => affinePhaseDiscrepancySq f ℓ hℓ s (p : Torus basis)) := by
    simpa only [affinePhaseDiscrepancySq_coe] using
      ((hExpFourier.mul hExpHeight).sub contDiff_const).norm_sq ℝ
  have hDen : ContDiff ℝ 1
      (fun p : Plane => affineTangentDenominatorSq f ℓ hℓ s (p : Torus basis)) :=
    hGrad.norm_sq ℝ |>.add hDisc
  have hInv : ContDiff ℝ 1 (fun p : Plane =>
      (Real.sqrt (affineTangentDenominatorSq f ℓ hℓ s (p : Torus basis)))⁻¹) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    have hp := affineTangentDenominatorSq_pos f ℓ hℓ hs (p : Torus basis)
    exact ((Real.contDiffAt_sqrt hp.ne').comp p hDen.contDiffAt).inv
      (Real.sqrt_pos_of_pos hp).ne'
  exact hInv.smul hRot

theorem continuous_affineTangentField (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f ℓ s) :
    Continuous (affineTangentField f ℓ hℓ s) :=
  (QuotientAddGroup.isQuotientMap_mk (lattice basis).toAddSubgroup).continuous_iff.mpr
    (contDiff_affineTangentField f ℓ hℓ hs).continuous

/-- The lifted affine tangent flow through any point exists globally and
preserves the real affine height exactly. -/
theorem exists_affineTangentCurve (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f ℓ s) (x : Plane) :
    ∃ γ : ℝ → Plane, γ 0 = x ∧
      (∀ t, HasDerivAt γ (affineTangentField f ℓ hℓ s (γ t : Torus basis)) t) ∧
      ∀ t, f.val (γ t : Torus basis) + ℓ (γ t) =
        f.val (x : Torus basis) + ℓ x := by
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_periodicLift
    (contDiff_affineTangentField f ℓ hℓ hs)
  obtain ⟨γ, hγ, hDeriv⟩ := exists_globalIntegralCurve_of_bounded_lipschitz _ (L := 1)
    hLip (fun p => norm_affineTangentField_le f ℓ hℓ hs (p : Torus basis)) x
  let u (t : ℝ) := f.val (γ t : Torus basis) + ℓ (γ t)
  have hu (t : ℝ) : HasDerivAt u 0 t := by
    have h := ((hasFDerivAt_testDerivative (P.contDiff_continuousRealFourierSpace f)
      (γ t)).add ℓ.hasFDerivAt).comp_hasDerivAt t (hDeriv t)
    have hTan := fderiv_affineFourierHeight_affineTangentField f ℓ hℓ s (γ t)
    rw [fderiv_affineFourierHeight, add_apply] at hTan
    change HasDerivAt u
      ((testDerivative f.val (γ t : Torus basis) + ℓ)
        (affineTangentField f ℓ hℓ s (γ t : Torus basis))) t at h
    rw [add_apply, hTan] at h
    exact h
  have hHeight (t : ℝ) : u t = u 0 := by
    rw [is_const_of_deriv_eq_zero (fun t => (hu t).differentiableAt)
      (fun t => (hu t).deriv) t 0]
  refine ⟨γ, hγ, hDeriv, fun t => ?_⟩
  exact (hHeight t).trans (by simp only [u, hγ])

/-- A lifted tangent curve starting on the selected affine phase remains on
that phase and has unit speed. -/
theorem exists_unitSpeed_affineTangentCurve (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f ℓ s) {x : Plane}
    (hx : (x : Torus basis) ∈ affineFourierLevel f ℓ hℓ s) :
    ∃ γ : ℝ → Plane, γ 0 = x ∧
      (∀ t, HasDerivAt γ (affineTangentField f ℓ hℓ s (γ t : Torus basis)) t) ∧
      (∀ t, f.val (γ t : Torus basis) + ℓ (γ t) =
        f.val (x : Torus basis) + ℓ x) ∧
      (∀ t, (γ t : Torus basis) ∈ affineFourierLevel f ℓ hℓ s) ∧
      ∀ t, ‖deriv γ t‖ = 1 := by
  obtain ⟨γ, hγ, hDeriv, hHeight⟩ := exists_affineTangentCurve f ℓ hℓ hs x
  obtain ⟨n, hn⟩ := (mem_affineFourierLevel_coe_iff f ℓ hℓ s x).mp hx
  have hLevel (t : ℝ) : (γ t : Torus basis) ∈ affineFourierLevel f ℓ hℓ s :=
    (mem_affineFourierLevel_coe_iff f ℓ hℓ s (γ t)).mpr
      ⟨n, (hHeight t).trans hn⟩
  refine ⟨γ, hγ, hDeriv, hHeight, hLevel, fun t => ?_⟩
  rw [(hDeriv t).deriv]
  exact norm_affineTangentField_of_mem_level f ℓ hℓ hs (hLevel t)

end MinMax.FlatTorus
