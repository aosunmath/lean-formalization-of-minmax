import MinMax.FlatTorus.QuotientRelativeLipschitzCurrent

/-!
# Segment relations for intrinsic metric one-currents

This module proves the analytic relations needed to descend pushed interval
currents to oriented affine segments: affine reparametrization, reversal of
orientation, subdivision, and independence from pointwise-equal projected
parametrizations.
-/

namespace MinMax.MetricCurrent

open MeasureTheory
open scoped NNReal

/-- The affine change of real parameter with slope `c` and intercept `d`. -/
def affineReparam (c d t : ℝ) : ℝ := c * t + d

/-- An affine real change of parameter is Lipschitz with constant `|c|`. -/
theorem lipschitzWith_affineReparam (c d : ℝ) :
    LipschitzWith |c|.toNNReal (affineReparam c d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, affineReparam, affineReparam,
    add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
    Real.coe_toNNReal _ (abs_nonneg c)]

/-- Affine substitution for the coefficient-times-coordinate-derivative
integral defining an interval current.  The oriented endpoints make the
formula valid for positive, negative, and zero slopes. -/
theorem integral_mul_deriv_comp_affine (c d a b : ℝ) (f π : LipschitzTest ℝ) :
    (∫ t in a..b, f (affineReparam c d t) *
      deriv (fun x => π (affineReparam c d x)) t) =
      ∫ t in affineReparam c d a..affineReparam c d b, f t * deriv π t := by
  have hd (t : ℝ) :
      deriv (fun x => π (affineReparam c d x)) t =
        c * deriv π (affineReparam c d t) := by
    change deriv (fun x => π (c * x + d)) t = c * deriv π (c * t + d)
    have hMul := deriv_comp_mul_left c (fun u : ℝ => π (u + d)) t
    exact hMul.trans (by simp only [deriv_comp_add_const, smul_eq_mul])
  simp_rw [hd]
  rw [show (fun t => f (affineReparam c d t) *
      (c * deriv π (affineReparam c d t))) =
      fun t => c • (f (affineReparam c d t) *
        deriv π (affineReparam c d t)) by
        funext t
        simp only [smul_eq_mul]
        ring,
    intervalIntegral.integral_smul]
  simpa only [affineReparam] using
    intervalIntegral.smul_integral_comp_mul_add
      (a := a) (b := b) (fun t => f t * deriv π t) c d

/-- The intrinsic interval action is invariant under an oriented affine
change of parameter. -/
theorem intervalCurrentAction_comp_affine (c d a b : ℝ) (f π : LipschitzTest ℝ) :
    intervalCurrentAction a b
        (f.comp (affineReparam c d) (lipschitzWith_affineReparam c d))
        (π.comp (affineReparam c d) (lipschitzWith_affineReparam c d)) =
      intervalCurrentAction (affineReparam c d a) (affineReparam c d b) f π := by
  rw [intervalCurrentAction, intervalCurrentAction]
  simp only [LipschitzTest.coe_comp, Function.comp_apply]
  exact integral_mul_deriv_comp_affine c d a b f π

/-- Reparametrizing the unit interval by `t ↦ 1 - t` reverses the sign of
the interval action. -/
theorem intervalCurrentAction_comp_one_sub (f π : LipschitzTest ℝ) :
    intervalCurrentAction 0 1
        (f.comp (affineReparam (-1) 1) (lipschitzWith_affineReparam (-1) 1))
        (π.comp (affineReparam (-1) 1) (lipschitzWith_affineReparam (-1) 1)) =
      -intervalCurrentAction 0 1 f π := by
  rw [intervalCurrentAction_comp_affine]
  norm_num [affineReparam]
  change intervalCurrentAction 1 0 f π = -intervalCurrentAction 0 1 f π
  rw [intervalCurrentAction, intervalCurrentAction, intervalIntegral.integral_symm]

/-- Cutting an oriented interval at any real parameter subdivides its current
action additively. -/
theorem intervalCurrentAction_subdivision (a c b : ℝ) (f π : LipschitzTest ℝ) :
    intervalCurrentAction a c f π + intervalCurrentAction c b f π =
      intervalCurrentAction a b f π := by
  have hπac : AbsolutelyContinuousOnInterval π a c :=
    π.lipschitzWith.lipschitzOnWith.absolutelyContinuousOnInterval
  have hπcb : AbsolutelyContinuousOnInterval π c b :=
    π.lipschitzWith.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [intervalCurrentAction, intervalCurrentAction, intervalCurrentAction]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hπac.intervalIntegrable_deriv.continuousOn_mul
      f.lipschitzWith.continuous.continuousOn)
    (hπcb.intervalIntegrable_deriv.continuousOn_mul
      f.lipschitzWith.continuous.continuousOn)

section Pushforward

/-- Affine reparametrization of a Lipschitz curve preserves its pushed
interval action, with the corresponding oriented affine endpoints. -/
theorem pushforwardIntervalCurrentAction_comp_affine
    {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0} (c d a b : ℝ)
    (γ : ℝ → X) (hγ : LipschitzWith K γ) (f π : LipschitzTest X) :
    pushforwardIntervalCurrentAction a b (γ ∘ affineReparam c d)
        (hγ.comp (lipschitzWith_affineReparam c d)) f π =
      pushforwardIntervalCurrentAction (affineReparam c d a)
        (affineReparam c d b) γ hγ f π := by
  rw [pushforwardIntervalCurrentAction, pushforwardIntervalCurrentAction,
    intervalCurrentAction, intervalCurrentAction]
  simp only [LipschitzTest.coe_comp, Function.comp_apply]
  exact integral_mul_deriv_comp_affine c d a b (f.comp γ hγ) (π.comp γ hγ)

/-- Reversing a pushed unit-interval parametrization by `t ↦ 1 - t`
negates its action. -/
theorem pushforwardIntervalCurrentAction_comp_one_sub
    {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0}
    (γ : ℝ → X) (hγ : LipschitzWith K γ) (f π : LipschitzTest X) :
    pushforwardIntervalCurrentAction 0 1 (γ ∘ affineReparam (-1) 1)
        (hγ.comp (lipschitzWith_affineReparam (-1) 1)) f π =
      -pushforwardIntervalCurrentAction 0 1 γ hγ f π := by
  rw [pushforwardIntervalCurrentAction_comp_affine]
  norm_num [affineReparam]
  change pushforwardIntervalCurrentAction 1 0 γ hγ f π =
    -pushforwardIntervalCurrentAction 0 1 γ hγ f π
  rw [pushforwardIntervalCurrentAction, pushforwardIntervalCurrentAction,
    intervalCurrentAction, intervalCurrentAction, intervalIntegral.integral_symm]

/-- A pushed interval current is the sum of the two pushed currents obtained
by cutting its parameter interval at `c`. -/
theorem pushforwardIntervalCurrentAction_subdivision
    {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0} (a c b : ℝ)
    (γ : ℝ → X) (hγ : LipschitzWith K γ) (f π : LipschitzTest X) :
    pushforwardIntervalCurrentAction a c γ hγ f π +
        pushforwardIntervalCurrentAction c b γ hγ f π =
      pushforwardIntervalCurrentAction a b γ hγ f π := by
  exact intervalCurrentAction_subdivision a c b (f.comp γ hγ) (π.comp γ hγ)

/-- The pushed action depends only on the pointwise projected curve, not on
the chosen Lipschitz witness or lift used to present it. -/
theorem pushforwardIntervalCurrentAction_congr
    {X : Type*} [PseudoMetricSpace X] {K L : ℝ≥0} {a b : ℝ}
    (γ η : ℝ → X) (hγ : LipschitzWith K γ) (hη : LipschitzWith L η)
    (h : ∀ t, γ t = η t) (f π : LipschitzTest X) :
    pushforwardIntervalCurrentAction a b γ hγ f π =
      pushforwardIntervalCurrentAction a b η hη f π := by
  have hπ : (π.toFun ∘ γ) = π.toFun ∘ η := by
    funext t
    exact congrArg π.toFun (h t)
  rw [pushforwardIntervalCurrentAction, pushforwardIntervalCurrentAction,
    intervalCurrentAction, intervalCurrentAction]
  simp only [LipschitzTest.coe_comp, Function.comp_apply]
  rw [hπ]
  apply intervalIntegral.integral_congr
  intro t _
  simp only
  rw [h t]

end Pushforward

end MinMax.MetricCurrent
