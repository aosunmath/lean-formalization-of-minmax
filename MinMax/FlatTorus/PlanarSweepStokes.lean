import MinMax.FlatTorus.PlanarTriangleFilling

/-!
# Stokes' formula for smooth plane sweepouts

The pullback of a smooth one-form to a parameter square has exterior
derivative given by its planar curl times the oriented Jacobian. A
periodic sweep from a point to a loop bounds the loop's evaluation by the
integral of the absolute Jacobian.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped Interval

section Sweep

variable {F R T M : ℝ × ℝ → Plane}

set_option maxHeartbeats 600000 in
/-- Stokes' formula for the pullback of an oriented plane one-form to
the parameter square. The two mixed derivatives are given by the same `M`. -/
theorem planarSweep_stokes (hF : Continuous F) (hR : Continuous R) (hT : Continuous T) (hM : Continuous M)
    (hFr : ∀ r u : ℝ, HasDerivAt (fun s => F (s, u)) (R (r, u)) r)
    (hFu : ∀ r u : ℝ, HasDerivAt (fun s => F (r, s)) (T (r, u)) u)
    (hRu : ∀ r u : ℝ, HasDerivAt (fun s => R (r, s)) (M (r, u)) u)
    (hTr : ∀ r u : ℝ, HasDerivAt (fun s => T (s, u)) (M (r, u)) r)
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) :
    (∫ r in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
      parallelogramDet (R (r, u)) (T (r, u)) * planarExteriorDerivativeCoefficient ω (F (r, u))) =
      (∫ u in (0 : ℝ)..1, (ω (F (1, u)) (T (1, u)) - ω (F (0, u)) (T (0, u)))) -
      ∫ r in (0 : ℝ)..1, (ω (F (r, 1)) (R (r, 1)) - ω (F (r, 0)) (R (r, 0))) := by
  let P (p : ℝ × ℝ) := ω (F p) (R p)
  let Q (p : ℝ × ℝ) := ω (F p) (T p)
  let D := fderiv ℝ ω
  let dP (p : ℝ × ℝ) := (D (F p) (T p)) (R p) + ω (F p) (M p)
  let dQ (p : ℝ × ℝ) := (D (F p) (R p)) (T p) + ω (F p) (M p)
  have hD : Continuous D := hω.continuous_fderiv one_ne_zero
  have hωM : Continuous (fun p => ω (F p) (M p)) := (hω.continuous.comp hF).clm_apply hM
  have hdP : Continuous dP := (((hD.comp hF).clm_apply hT).clm_apply hR).add hωM
  have hdQ : Continuous dQ := (((hD.comp hF).clm_apply hR).clm_apply hT).add hωM
  have hP (r u : ℝ) : HasDerivAt (fun s => P (r, s)) (dP (r, u)) u := by
    have h : HasDerivAt (fun s => ω (F (r, s))) (D (F (r, u)) (T (r, u))) u :=
      (hω.differentiable one_ne_zero (F (r, u))).hasFDerivAt.comp_hasDerivAt u (hFu r u)
    exact h.clm_apply (hRu r u)
  have hQ (r u : ℝ) : HasDerivAt (fun s => Q (s, u)) (dQ (r, u)) r := by
    have h : HasDerivAt (fun s => ω (F (s, u))) (D (F (r, u)) (R (r, u))) r :=
      (hω.differentiable one_ne_zero (F (r, u))).hasFDerivAt.comp_hasDerivAt r (hFr r u)
    exact h.clm_apply (hTr r u)
  have hc (r u : ℝ) : dQ (r, u) - dP (r, u) =
      parallelogramDet (R (r, u)) (T (r, u)) * planarExteriorDerivativeCoefficient ω (F (r, u)) := by
    dsimp only [dQ, dP]
    rw [add_sub_add_right_eq_sub, alternating_apply_eq_det]
    rfl
  simp_rw [← hc]
  exact rectangle_stokes hdP hdQ hP hQ

set_option maxHeartbeats 650000 in
/-- A periodic sweep from a point to a closed path bounds the absolute
line integral by the maximum absolute curl times the swept area counted
with absolute Jacobian. -/
theorem abs_planarSweep_boundary_le (hF : Continuous F) (hR : Continuous R) (hT : Continuous T)
    (hM : Continuous M)
    (hFr : ∀ r u : ℝ, HasDerivAt (fun s => F (s, u)) (R (r, u)) r)
    (hFu : ∀ r u : ℝ, HasDerivAt (fun s => F (r, s)) (T (r, u)) u)
    (hRu : ∀ r u : ℝ, HasDerivAt (fun s => R (r, s)) (M (r, u)) u)
    (hTr : ∀ r u : ℝ, HasDerivAt (fun s => T (s, u)) (M (r, u)) r)
    (hFperiodic : ∀ r : ℝ, F (r, 1) = F (r, 0)) (hTzero : ∀ u : ℝ, T (0, u) = 0)
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) {A : ℝ}
    (hA : ∀ x, |planarExteriorDerivativeCoefficient ω x| ≤ A) :
    |∫ u in (0 : ℝ)..1, ω (F (1, u)) (T (1, u))| ≤
      A * ∫ r in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, |parallelogramDet (R (r, u)) (T (r, u))| := by
  have hRperiodic (r : ℝ) : R (r, 1) = R (r, 0) := by
    have h : (fun s : ℝ => F (s, 1)) = fun s => F (s, 0) := funext hFperiodic
    exact (hFr r 1).unique (h.symm ▸ hFr r 0)
  have hs := planarSweep_stokes hF hR hT hM hFr hFu hRu hTr hω
  simp only [hTzero, map_zero, sub_zero, hFperiodic, hRperiodic, sub_self, intervalIntegral.integral_zero] at hs
  rw [← hs]
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let g (p : ℝ × ℝ) := parallelogramDet (R p) (T p)
  let k (p : ℝ × ℝ) := planarExteriorDerivativeCoefficient ω (F p)
  have hcR (i : Fin 2) : Continuous (fun p => R p i) := (PiLp.continuous_apply 2 _ i).comp hR
  have hcT (i : Fin 2) : Continuous (fun p => T p i) := (PiLp.continuous_apply 2 _ i).comp hT
  have hg : Continuous g := ((hcR 0).mul (hcT 1)).sub ((hcR 1).mul (hcT 0))
  have hk : Continuous k := (continuous_planarExteriorDerivativeCoefficient hω).comp hF
  have h₁ : Integrable (fun p => g p * k p) (μ.prod μ) := integrable_unitSquare_of_continuous (hg.mul hk)
  have h₂ : Integrable (fun p => |g p|) (μ.prod μ) := integrable_unitSquare_of_continuous hg.abs
  simp only [intervalIntegral.integral_of_le zero_le_one]
  change |∫ r, ∫ u, g (r, u) * k (r, u) ∂μ ∂μ| ≤ A * ∫ r, ∫ u, |g (r, u)| ∂μ ∂μ
  rw [← integral_prod _ h₁, ← integral_prod _ h₂, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (h₂.const_mul A)
  filter_upwards with p
  change ‖g p * k p‖ ≤ A * |g p|
  rw [Real.norm_eq_abs, abs_mul, mul_comm A]
  exact mul_le_mul_of_nonneg_left (hA (F p)) (abs_nonneg _)

end Sweep

end MinMax.FlatTorus
