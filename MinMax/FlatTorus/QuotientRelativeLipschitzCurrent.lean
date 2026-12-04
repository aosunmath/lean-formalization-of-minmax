import MinMax.VolumeSpectrum.MonotoneSubstitution

/-!
# Intrinsic Lipschitz interval currents

This module starts an independent, metric definition of one-dimensional
currents.  It defines the action of an oriented real interval on Lipschitz
coefficient and coordinate tests and proves the finite-mass estimate, locality,
and endpoint formula.  These results do not use the flat-torus vector-measure
or polyhedral-chain presentations.

Reference: L. Ambrosio and B. Kirchheim, *Currents in metric spaces*, §3.
-/

namespace MinMax.MetricCurrent

open Filter MeasureTheory Set Topology
open scoped NNReal

/-- A real-valued Lipschitz test function with a specified Lipschitz constant. -/
structure LipschitzTest (X : Type*) [PseudoMetricSpace X] where
  toFun : X → ℝ
  lipschitzConstant : ℝ≥0
  lipschitzWith : LipschitzWith lipschitzConstant toFun

instance LipschitzTest.instCoeFun {X : Type*} [PseudoMetricSpace X] :
    CoeFun (LipschitzTest X) fun _ => X → ℝ :=
  ⟨LipschitzTest.toFun⟩

/-- A constant Lipschitz test, recorded with Lipschitz constant zero. -/
def LipschitzTest.const {X : Type*} [PseudoMetricSpace X] (c : ℝ) : LipschitzTest X where
  toFun := fun _ => c
  lipschitzConstant := 0
  lipschitzWith := LipschitzWith.const c

@[simp] theorem LipschitzTest.coe_const {X : Type*} [PseudoMetricSpace X] (c : ℝ) :
    ⇑(LipschitzTest.const (X := X) c) = fun _ => c := rfl

/-- Pull a Lipschitz test back along a Lipschitz map. -/
def LipschitzTest.comp {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : LipschitzTest Y) (g : X → Y) {K : ℝ≥0} (hg : LipschitzWith K g) : LipschitzTest X where
  toFun := f ∘ g
  lipschitzConstant := f.lipschitzConstant * K
  lipschitzWith := f.lipschitzWith.comp hg

@[simp] theorem LipschitzTest.coe_comp {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : LipschitzTest Y) (g : X → Y) {K : ℝ≥0} (hg : LipschitzWith K g) :
    ⇑(f.comp g hg) = f ∘ g := rfl

/-- The metric one-current action of the oriented interval from `a` to `b`.
The coefficient and coordinate are independent Lipschitz tests. -/
noncomputable def intervalCurrentAction (a b : ℝ) (f π : LipschitzTest ℝ) : ℝ :=
  ∫ t in a..b, f t * deriv π t

/-- The interval action satisfies the defining metric-current mass estimate
with respect to Lebesgue measure restricted to the interval. -/
theorem abs_intervalCurrentAction_le {a b : ℝ} (hab : a ≤ b) (f π : LipschitzTest ℝ) :
    |intervalCurrentAction a b f π| ≤
      (π.lipschitzConstant : ℝ) * ∫ t in Ioc a b, |f t| := by
  have hfInt : Integrable f (volume.restrict (Ioc a b)) :=
    (f.lipschitzWith.continuous.intervalIntegrable a b).1
  have hBoundInt : Integrable (fun t => (π.lipschitzConstant : ℝ) * |f t|)
      (volume.restrict (Ioc a b)) := hfInt.abs.const_mul _
  rw [intervalCurrentAction, intervalIntegral.integral_of_le hab]
  calc
    |∫ t in Ioc a b, f t * deriv π t| = ‖∫ t in Ioc a b, f t * deriv π t‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioc a b, ‖f t * deriv π t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioc a b, (π.lipschitzConstant : ℝ) * |f t| := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hBoundInt
      filter_upwards [] with t
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |f t| * |deriv π t| ≤ |f t| * (π.lipschitzConstant : ℝ) :=
          mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz π.lipschitzWith) (abs_nonneg _)
        _ = (π.lipschitzConstant : ℝ) * |f t| := mul_comm _ _
    _ = (π.lipschitzConstant : ℝ) * ∫ t in Ioc a b, |f t| := by
      rw [integral_const_mul]

/-- Analytic locality: if the coefficient times the coordinate derivative
vanishes almost everywhere on the interval, then the current action vanishes. -/
theorem intervalCurrentAction_eq_zero_of_deriv_eq_zero {a b : ℝ} (hab : a ≤ b)
    (f π : LipschitzTest ℝ)
    (hLocal : ∀ᵐ t ∂volume.restrict (Ioc a b), f t * deriv π t = 0) :
    intervalCurrentAction a b f π = 0 := by
  rw [intervalCurrentAction, intervalIntegral.integral_of_le hab]
  exact integral_eq_zero_of_ae hLocal

/-- Metric-current locality: the interval action vanishes when the coordinate
is constant on an open neighbourhood of the nonzero set of the coefficient. -/
theorem intervalCurrentAction_eq_zero_of_locally_constant {a b c : ℝ} (hab : a ≤ b)
    (f π : LipschitzTest ℝ) {U : Set ℝ} (hU : IsOpen U)
    (hπ : ∀ t ∈ U, π t = c) (hf : ∀ t ∈ Ioc a b, f t ≠ 0 → t ∈ U) :
    intervalCurrentAction a b f π = 0 := by
  apply intervalCurrentAction_eq_zero_of_deriv_eq_zero hab
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  by_cases hft : f t = 0
  · simp [hft]
  · have htU : t ∈ U := hf t ht hft
    have hπc : π =ᶠ[𝓝 t] fun _ => c :=
      (hU.eventually_mem htU).mono fun s hs => hπ s hs
    have hd : deriv π t = 0 := by rw [hπc.deriv_eq, deriv_const]
    simp [hd]

/-- The boundary of the oriented interval is evaluation at its terminal point
minus evaluation at its initial point. -/
theorem intervalCurrentAction_one {a b : ℝ} (π : LipschitzTest ℝ) :
    intervalCurrentAction a b (LipschitzTest.const 1) π = π b - π a := by
  rw [intervalCurrentAction]
  simp only [LipschitzTest.coe_const, one_mul]
  exact (π.lipschitzWith.lipschitzOnWith.absolutelyContinuousOnInterval).integral_deriv_eq_sub

section Pushforward

/-- Push the interval current forward along a globally Lipschitz curve. -/
noncomputable def pushforwardIntervalCurrentAction {X : Type*} [PseudoMetricSpace X]
    {K : ℝ≥0} (a b : ℝ) (γ : ℝ → X)
    (hγ : LipschitzWith K γ) (f π : LipschitzTest X) : ℝ :=
  intervalCurrentAction a b (f.comp γ hγ) (π.comp γ hγ)

/-- The pushed interval current has mass controlled by the pullback of the
coefficient and the product of the coordinate and curve Lipschitz constants. -/
theorem abs_pushforwardIntervalCurrentAction_le {X : Type*} [PseudoMetricSpace X]
    {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (γ : ℝ → X) (hγ : LipschitzWith K γ) (f π : LipschitzTest X) :
    |pushforwardIntervalCurrentAction a b γ hγ f π| ≤
      (π.lipschitzConstant : ℝ) * K * ∫ t in Ioc a b, |f (γ t)| := by
  simpa only [pushforwardIntervalCurrentAction, LipschitzTest.coe_comp, Function.comp_apply,
    LipschitzTest.comp, NNReal.coe_mul, mul_assoc] using
      abs_intervalCurrentAction_le hab (f.comp γ hγ) (π.comp γ hγ)

/-- The boundary of a pushed interval current is the signed pair of image endpoints. -/
theorem pushforwardIntervalCurrentAction_one {X : Type*} [PseudoMetricSpace X]
    {K : ℝ≥0} {a b : ℝ} (γ : ℝ → X)
    (hγ : LipschitzWith K γ) (π : LipschitzTest X) :
    pushforwardIntervalCurrentAction a b γ hγ (LipschitzTest.const 1) π =
      π (γ b) - π (γ a) := by
  rw [pushforwardIntervalCurrentAction, intervalCurrentAction]
  simp only [LipschitzTest.comp, LipschitzTest.coe_const, Function.comp_apply, one_mul]
  exact ((π.comp γ hγ).lipschitzWith.lipschitzOnWith.absolutelyContinuousOnInterval).integral_deriv_eq_sub

/-- A relative coordinate test kills an initial endpoint supported on the
relative set, but leaves the terminal endpoint unchanged. -/
theorem pushforwardIntervalCurrentAction_one_eq_of_initial_mem
    {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0} {a b : ℝ} (γ : ℝ → X)
    (hγ : LipschitzWith K γ) (π : LipschitzTest X) {M : Set X}
    (hπ : ∀ x ∈ M, π x = 0) (ha : γ a ∈ M) :
    pushforwardIntervalCurrentAction a b γ hγ (LipschitzTest.const 1) π = π (γ b) := by
  rw [pushforwardIntervalCurrentAction_one, hπ _ ha, sub_zero]

/-- A pushed interval has zero boundary against relative coordinate tests when
both of its endpoints lie in the relative set. -/
theorem pushforwardIntervalCurrentAction_one_eq_zero_of_endpoints_mem
    {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0} {a b : ℝ} (γ : ℝ → X)
    (hγ : LipschitzWith K γ) (π : LipschitzTest X) {M : Set X}
    (hπ : ∀ x ∈ M, π x = 0) (ha : γ a ∈ M) (hb : γ b ∈ M) :
    pushforwardIntervalCurrentAction a b γ hγ (LipschitzTest.const 1) π = 0 := by
  rw [pushforwardIntervalCurrentAction_one, hπ _ hb, hπ _ ha, sub_self]

end Pushforward

end MinMax.MetricCurrent
