import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Continuous tests for an integrable density

On a compact space with a finite regular measure, the uniform bound on
pairing with continuous tests bounds the `L¹` norm of the tested density.
-/

namespace MinMax

open Filter MeasureTheory Set Topology

/-- Multiplication by a bounded measurable test followed by integration
is a continuous linear functional on `L¹`. -/
noncomputable def integralAgainstBoundedTest {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : X → ℝ) (hψ : AEStronglyMeasurable ψ μ) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ B) : Lp ℝ 1 μ →L[ℝ] ℝ := by
  let hint (u : Lp ℝ 1 μ) : Integrable (fun x => u x * ψ x) μ :=
    (L1.integrable_coeFn u).mul_bdd hψ hB
  let L : Lp ℝ 1 μ →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∫ x, u x * ψ x ∂μ
      map_add' := fun u v => by
        rw [← integral_add (hint u) (hint v)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u v] with x hx
        change (u + v) x = u x + v x at hx
        rw [hx, add_mul]
      map_smul' := fun r u => by
        change (∫ x, (r • u) x * ψ x ∂μ) = r * ∫ x, u x * ψ x ∂μ
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul r u] with x hx
        change (r • u) x = r * u x at hx
        rw [hx, mul_assoc] }
  exact L.mkContinuous B fun u => by
    change ‖∫ x, u x * ψ x ∂μ‖ ≤ _
    rw [L1.norm_eq_integral_norm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((L1.integrable_coeFn u).norm.const_mul B) ?_
    filter_upwards [hB] with x hx
    rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

@[simp] theorem integralAgainstBoundedTest_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : X → ℝ) (hψ : AEStronglyMeasurable ψ μ) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ B) (u : Lp ℝ 1 μ) :
    integralAgainstBoundedTest μ ψ hψ hB u = ∫ x, u x * ψ x ∂μ := rfl

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
  {u : X → ℝ}

theorem integral_mul_continuousMap_integrable (hu : Integrable u μ) (ψ : C(X, ℝ)) :
    Integrable (fun x => u x * ψ x) μ :=
  hu.mul_bdd ψ.continuous.aestronglyMeasurable (Eventually.of_forall ψ.norm_coe_le_norm)

omit [OpensMeasurableSpace X] in
theorem norm_integral_mul_continuousMap_le (hu : Integrable u μ) (ψ : C(X, ℝ)) :
    ‖∫ x, u x * ψ x ∂μ‖ ≤ (∫ x, ‖u x‖ ∂μ) * ‖ψ‖ := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hu.norm.mul_const ‖ψ‖) ?_
  exact Eventually.of_forall fun x => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm x) (norm_nonneg _))

/-- Integration against an integrable density is a continuous linear
functional on continuous real tests with the supremum norm. -/
noncomputable def integralMulContinuousMap (hu : Integrable u μ) : C(X, ℝ) →L[ℝ] ℝ := by
  let L : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ψ => ∫ x, u x * ψ x ∂μ
      map_add' := fun ψ η => by
        change (∫ x, u x * (ψ x + η x) ∂μ) = _
        simp_rw [mul_add]
        exact integral_add (integral_mul_continuousMap_integrable hu ψ)
          (integral_mul_continuousMap_integrable hu η)
      map_smul' := fun c ψ => by
        change (∫ x, u x * (c * ψ x) ∂μ) = _
        simp only [mul_left_comm (u _) c, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  exact L.mkContinuous _ (norm_integral_mul_continuousMap_le hu)

@[simp] theorem integralMulContinuousMap_apply (hu : Integrable u μ) (ψ : C(X, ℝ)) :
    integralMulContinuousMap hu ψ = ∫ x, u x * ψ x ∂μ := rfl

private theorem saturatingTest_bound (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ‖a / (‖a‖ + δ)‖ ≤ 1 := by
  have hd : 0 < ‖a‖ + δ := add_pos_of_nonneg_of_pos (norm_nonneg a) hδ
  rw [norm_div, Real.norm_of_nonneg hd.le]
  exact (div_le_one hd).2 (le_add_of_nonneg_right hδ.le)

private theorem saturatingTest_error (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ‖a‖ ≤ a * (a / (‖a‖ + δ)) + δ := by
  have hd : 0 < ‖a‖ + δ := by positivity
  rw [← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ hd]
  nlinarith [sq_abs a, Real.norm_eq_abs a]

variable [R1Space X] [BorelSpace X] [IsFiniteMeasure μ] [μ.Regular]

/-- A bound on all continuous tests implies the same bound on the
integrated absolute value of the density. -/
theorem integral_norm_le_of_continuous_tests (hu : Integrable u μ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ψ : C(X, ℝ), ‖∫ x, u x * ψ x ∂μ‖ ≤ B * ‖ψ‖) :
    (∫ x, ‖u x‖ ∂μ) ≤ B := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (μ.real univ + 3)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, _, hdist, hg, hgInt⟩ := hu.exists_hasCompactSupport_integral_sub_le hδ
  let ψ : C(X, ℝ) := ⟨fun x => g x / (‖g x‖ + δ),
    hg.div (hg.norm.add continuous_const) (fun x => ne_of_gt (by positivity))⟩
  have hψ (x : X) : ‖ψ x‖ ≤ 1 := saturatingTest_bound (g x) hδ
  have hψnorm : ‖ψ‖ ≤ 1 := (ContinuousMap.norm_le ψ zero_le_one).2 hψ
  have hmul : ‖∫ x, (u x - g x) * ψ x ∂μ‖ ≤ δ :=
    (norm_integral_mul_continuousMap_le (hu.sub hgInt) ψ).trans
      ((mul_le_mul (by simpa only [Pi.sub_apply] using hdist) hψnorm (norm_nonneg _) hδ.le).trans_eq (mul_one _))
  have huψ := integral_mul_continuousMap_integrable hu ψ
  have hgψ := integral_mul_continuousMap_integrable hgInt ψ
  have hUg : (∫ x, g x * ψ x ∂μ) ≤ B + δ := by
    rw [show (∫ x, g x * ψ x ∂μ) =
      (∫ x, u x * ψ x ∂μ) - (∫ x, (u x - g x) * ψ x ∂μ) by
      simp_rw [sub_mul]
      rw [integral_sub huψ hgψ, sub_sub_cancel]]
    linarith [(le_abs_self _).trans ((h ψ).trans (mul_le_of_le_one_right hB hψnorm)),
      (neg_le_abs _).trans hmul]
  have hgδ : (∫ x, ‖g x‖ ∂μ) ≤ (∫ x, g x * ψ x ∂μ) + μ.real univ * δ := by
    change (∫ x, ‖g x‖ ∂μ) ≤ (∫ x, g x * ψ x ∂μ) + μ.real univ • δ
    rw [← integral_const δ, ← integral_add hgψ (integrable_const δ)]
    exact integral_mono hgInt.norm (hgψ.add (integrable_const δ))
      (fun x => saturatingTest_error (g x) hδ)
  have hUgNorm : (∫ x, ‖u x‖ ∂μ) ≤ (∫ x, ‖g x‖ ∂μ) + δ := by
    refine (integral_mono hu.norm ((hgInt.norm).add (hu.sub hgInt).norm) (fun x => ?_)).trans ?_
    · change ‖u x‖ ≤ ‖g x‖ + ‖u x - g x‖
      exact norm_le_insert' _ _
    · have hdiff : Integrable (fun x => ‖u x - g x‖) μ := (hu.sub hgInt).norm
      exact (integral_add hgInt.norm hdiff).le.trans (add_le_add le_rfl hdist)
  have hδsum : (μ.real univ + 3) * δ = ε := by
    dsimp [δ]
    field_simp
  linarith

end MinMax
