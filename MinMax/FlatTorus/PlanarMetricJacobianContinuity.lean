import MinMax.FlatTorus.PlanarMetricAreaCurrentStokes
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Weak continuity identities for planar metric area currents

This file proves the compactly supported distributional Jacobian identity that
moves a derivative off the first coordinate test.  It is the planar
null-Lagrangian step needed before treating simultaneous weak convergence of
both coordinate derivatives by slicing.
-/

namespace MinMax.MetricCurrent

open FlatTorus MeasureTheory Set

private theorem continuous_partial_fderiv {f : Plane → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin 2) :
    Continuous (fun x => fderiv ℝ f x (coordinateVector i)) := by
  exact ((hf.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous_zero

private theorem continuous_planeWedge_fderiv {f g : Plane → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Continuous (fun x => planeWedge (fderiv ℝ f x) (fderiv ℝ g x)) := by
  rw [show (fun x => planeWedge (fderiv ℝ f x) (fderiv ℝ g x)) =
      fun x => fderiv ℝ f x (coordinateVector 0) * fderiv ℝ g x (coordinateVector 1) -
        fderiv ℝ f x (coordinateVector 1) * fderiv ℝ g x (coordinateVector 0) by
    funext x
    rfl]
  exact ((continuous_partial_fderiv hf 0).mul (continuous_partial_fderiv hg 1)).sub
    ((continuous_partial_fderiv hf 1).mul (continuous_partial_fderiv hg 0))

private theorem hasCompactSupport_planeWedge_fderiv_left {f g : Plane → ℝ}
    (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => planeWedge (fderiv ℝ f x) (fderiv ℝ g x)) := by
  refine (hf.fderiv ℝ).mono' ?_
  intro x hx
  apply subset_closure
  change fderiv ℝ f x ≠ 0
  change planeWedge (fderiv ℝ f x) (fderiv ℝ g x) ≠ 0 at hx
  contrapose! hx
  simp [hx, planeWedge]

/-- The integral of `df ∧ dg` vanishes when `f` is compactly supported.
This is planar Stokes without introducing an auxiliary bounded domain. -/
theorem integral_planeWedge_fderiv_eq_zero
    (f g : Plane → ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (hfSupp : HasCompactSupport f) :
    ∫ x, planeWedge (fderiv ℝ f x) (fderiv ℝ g x) = 0 := by
  have hgD : ContDiff ℝ 1 (fderiv ℝ g) :=
    hg.fderiv_right (m := 1) (by norm_num)
  have hgPartial (i : Fin 2) :
      ContDiff ℝ 1 (fun x => fderiv ℝ g x (coordinateVector i)) :=
    hgD.clm_apply contDiff_const
  have hfPartial (i : Fin 2) :
      Continuous (fun x => fderiv ℝ f x (coordinateVector i)) :=
    continuous_partial_fderiv hf i
  have hgSecond (i j : Fin 2) :
      Continuous (fun x =>
        fderiv ℝ (fun y => fderiv ℝ g y (coordinateVector j)) x (coordinateVector i)) :=
    continuous_partial_fderiv (hgPartial j) i
  have hEval (i j : Fin 2) (x : Plane) :
      fderiv ℝ (fun y => fderiv ℝ g y (coordinateVector j)) x (coordinateVector i) =
        fderiv ℝ (fderiv ℝ g) x (coordinateVector i) (coordinateVector j) := by
    rw [fderiv_clm_apply (hgD.differentiable one_ne_zero x)
      (differentiableAt_const (c := coordinateVector j))]
    simp
  have hSymm (x : Plane) :
      fderiv ℝ (fderiv ℝ g) x (coordinateVector 0) (coordinateVector 1) =
        fderiv ℝ (fderiv ℝ g) x (coordinateVector 1) (coordinateVector 0) :=
    (hg.contDiffAt.isSymmSndFDerivAt
      (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq
      (coordinateVector 0) (coordinateVector 1)
  have hIBP (i j : Fin 2) :
      (∫ x, fderiv ℝ g x (coordinateVector j) *
          fderiv ℝ f x (coordinateVector i)) =
        -∫ x, fderiv ℝ (fun y => fderiv ℝ g y (coordinateVector j)) x
            (coordinateVector i) * f x := by
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · exact ((hgSecond i j).mul hf.continuous).integrable_of_hasCompactSupport
        hfSupp.mul_left
    · exact ((hgPartial j).continuous.mul (hfPartial i)).integrable_of_hasCompactSupport
        (hfSupp.fderiv_apply ℝ (coordinateVector i)).mul_left
    · exact ((hgPartial j).continuous.mul hf.continuous).integrable_of_hasCompactSupport
        hfSupp.mul_left
    · exact fun x _ => (hgPartial j).differentiable one_ne_zero x
    · exact fun x _ => hf.differentiable one_ne_zero x
  have hTerm (i j : Fin 2) :
      Integrable (fun x => fderiv ℝ f x (coordinateVector i) *
        fderiv ℝ g x (coordinateVector j)) :=
    ((hfPartial i).mul (hgPartial j).continuous).integrable_of_hasCompactSupport
      (hfSupp.fderiv_apply ℝ (coordinateVector i)).mul_right
  have hEq (i j : Fin 2) :
      (∫ x, fderiv ℝ f x (coordinateVector i) *
          fderiv ℝ g x (coordinateVector j)) =
        -∫ x, fderiv ℝ (fun y => fderiv ℝ g y (coordinateVector j)) x
            (coordinateVector i) * f x := by
    calc
      _ = ∫ x, fderiv ℝ g x (coordinateVector j) *
          fderiv ℝ f x (coordinateVector i) := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact mul_comm _ _
      _ = _ := hIBP i j
  have hMixed :
      (∫ x, fderiv ℝ (fun y => fderiv ℝ g y (coordinateVector 1)) x
          (coordinateVector 0) * f x) =
        ∫ x, fderiv ℝ (fun y => fderiv ℝ g y (coordinateVector 0)) x
          (coordinateVector 1) * f x := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hEval 0 1 x, hEval 1 0 x, hSymm x]
  change (∫ x, fderiv ℝ f x (coordinateVector 0) * fderiv ℝ g x (coordinateVector 1) -
    fderiv ℝ f x (coordinateVector 1) * fderiv ℝ g x (coordinateVector 0)) = 0
  rw [integral_sub (hTerm 0 1) (hTerm 1 0), hEq 0 1, hEq 1 0,
    hMixed, sub_self]

/-- Distributional integration by parts for a compactly supported planar
Jacobian coefficient. -/
theorem integral_mul_planeWedge_fderiv_eq_neg
    (ρ π₁ π₂ : Plane → ℝ) (hρ : ContDiff ℝ 1 ρ) (hπ₁ : ContDiff ℝ 1 π₁)
    (hπ₂ : ContDiff ℝ 2 π₂) (hρSupp : HasCompactSupport ρ) :
    (∫ x, ρ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)) =
      -∫ x, π₁ x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x) := by
  have hπ₂₁ : ContDiff ℝ 1 π₂ := hπ₂.of_le (by norm_num)
  have hLeftInt : Integrable
      (fun x => ρ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)) :=
    (hρ.continuous.mul (continuous_planeWedge_fderiv hπ₁ hπ₂₁)).integrable_of_hasCompactSupport
      hρSupp.mul_right
  have hWedgeSupp :
      HasCompactSupport (fun x => planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x)) :=
    hasCompactSupport_planeWedge_fderiv_left hρSupp
  have hRightInt : Integrable
      (fun x => π₁ x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x)) :=
    (hπ₁.continuous.mul (continuous_planeWedge_fderiv hρ hπ₂₁)).integrable_of_hasCompactSupport
      hWedgeSupp.mul_left
  have hSplit (x : Plane) :
      planeWedge (fderiv ℝ (fun y => ρ y * π₁ y) x) (fderiv ℝ π₂ x) =
        ρ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x) +
          π₁ x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x) := by
    rw [fderiv_fun_mul (hρ.differentiable one_ne_zero x)
      (hπ₁.differentiable one_ne_zero x)]
    simp only [planeWedge, add_apply, smul_apply, smul_eq_mul]
    ring
  have hZero := integral_planeWedge_fderiv_eq_zero (fun x => ρ x * π₁ x) π₂
    (hρ.mul hπ₁) hπ₂ hρSupp.mul_right
  rw [show (∫ x, planeWedge (fderiv ℝ (fun y => ρ y * π₁ y) x) (fderiv ℝ π₂ x)) =
      ∫ x, (ρ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x) +
        π₁ x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ π₂ x)) by
    apply integral_congr_ae
    filter_upwards [] with x
    exact hSplit x,
    integral_add hLeftInt hRightInt] at hZero
  linarith

end MinMax.MetricCurrent
