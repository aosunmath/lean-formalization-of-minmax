import MinMax.FlatTorus.QuotientRelativeLipschitzCurrent
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Continuity and algebra for intrinsic metric one-currents

This module proves the Ambrosio--Kirchheim coordinate-continuity axiom for the
oriented interval action.  The proof moves the varying derivative onto the
fixed coefficient by integration by parts and then applies dominated
convergence.  A uniform Lipschitz bound and convergence at one endpoint give
the required uniform bound on the coordinate tests.

It also supplies the elementary additive operations on bundled Lipschitz tests
used by the metric-current API.
-/

namespace MinMax.MetricCurrent

open Filter MeasureTheory Set Topology
open scoped NNReal BoundedContinuousFunction

/-- The sum of two Lipschitz tests, with the sum of their recorded constants. -/
def LipschitzTest.add {X : Type*} [PseudoMetricSpace X]
    (f g : LipschitzTest X) : LipschitzTest X where
  toFun := fun x => f x + g x
  lipschitzConstant := f.lipschitzConstant + g.lipschitzConstant
  lipschitzWith := f.lipschitzWith.add g.lipschitzWith

@[simp] theorem LipschitzTest.coe_add {X : Type*} [PseudoMetricSpace X]
    (f g : LipschitzTest X) :
    ⇑(f.add g) = fun x => f x + g x := rfl

/-- A real scalar multiple of a Lipschitz test. -/
def LipschitzTest.smul {X : Type*} [PseudoMetricSpace X]
    (c : ℝ) (f : LipschitzTest X) : LipschitzTest X where
  toFun := fun x => c * f x
  lipschitzConstant := Real.nnabs c * f.lipschitzConstant
  lipschitzWith := by
    have hc' : LipschitzWith (Real.toNNReal |c|) (fun y : ℝ => c * y) :=
      LipschitzWith.of_dist_le' (by
        intro x y
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul])
    have hc : LipschitzWith (Real.nnabs c) (fun y : ℝ => c * y) := by
      simpa only [Real.toNNReal_abs] using hc'
    exact hc.comp f.lipschitzWith

@[simp] theorem LipschitzTest.coe_smul {X : Type*} [PseudoMetricSpace X]
    (c : ℝ) (f : LipschitzTest X) :
    ⇑(f.smul c) = fun x => c * f x := rfl

/-- Pointwise convergence with a common Lipschitz bound gives a uniform bound
on all coordinate tests on a compact interval. -/
theorem exists_uniform_abs_le_of_tendsto_of_lipschitzConstant_le
    {a b : ℝ} (hab : a ≤ b) (π : ℕ → LipschitzTest ℝ) (πlim : LipschitzTest ℝ)
    (K : ℝ≥0) (hK : ∀ n, (π n).lipschitzConstant ≤ K)
    (hπ : ∀ x, Tendsto (fun n => π n x) atTop (𝓝 (πlim x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n t, t ∈ uIcc a b → |π n t| ≤ C := by
  have hRange : Bornology.IsBounded (range fun n => π n a) :=
    Metric.isBounded_range_of_tendsto (fun n => π n a) (hπ a)
  rcases hRange.exists_pos_norm_le with ⟨R, hRpos, hR⟩
  refine ⟨R + (K : ℝ) * (b - a), ?_, ?_⟩
  · positivity
  intro n t ht
  rw [uIcc_of_le hab] at ht
  have hdist : dist t a ≤ b - a := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact sub_le_sub_right ht.2 a
  have hLip : dist (π n t) (π n a) ≤ (K : ℝ) * (b - a) :=
    calc
      dist (π n t) (π n a) ≤ ((π n).lipschitzConstant : ℝ) * dist t a :=
        (π n).lipschitzWith.dist_le_mul t a
      _ ≤ (K : ℝ) * dist t a :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hK n) dist_nonneg
      _ ≤ (K : ℝ) * (b - a) :=
        mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg K)
  calc
    |π n t| = |π n a + (π n t - π n a)| := by ring_nf
    _ ≤ |π n a| + |π n t - π n a| := abs_add_le _ _
    _ = ‖π n a‖ + dist (π n t) (π n a) := by
      rw [Real.norm_eq_abs, Real.dist_eq]
    _ ≤ R + (K : ℝ) * (b - a) := add_le_add (hR _ ⟨n, rfl⟩) hLip

/-- Integration by parts rewrites the interval action so that the derivative
falls on the fixed coefficient test. -/
theorem intervalCurrentAction_eq_endpoints_sub_integral_deriv
    {a b : ℝ} (f π : LipschitzTest ℝ) :
    intervalCurrentAction a b f π =
      f b * π b - f a * π a - ∫ t in a..b, deriv f t * π t := by
  rw [intervalCurrentAction]
  exact AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul
    f.lipschitzWith.lipschitzOnWith.absolutelyContinuousOnInterval
    π.lipschitzWith.lipschitzOnWith.absolutelyContinuousOnInterval

/-- The interval current is continuous in its coordinate test under pointwise
convergence and a uniform bound on the recorded Lipschitz constants. -/
theorem tendsto_intervalCurrentAction_of_pointwise_of_lipschitzConstant_le
    {a b : ℝ} (hab : a ≤ b) (f : LipschitzTest ℝ)
    (π : ℕ → LipschitzTest ℝ) (πlim : LipschitzTest ℝ) (K : ℝ≥0)
    (hK : ∀ n, (π n).lipschitzConstant ≤ K)
    (hπ : ∀ x, Tendsto (fun n => π n x) atTop (𝓝 (πlim x))) :
    Tendsto (fun n => intervalCurrentAction a b f (π n)) atTop
      (𝓝 (intervalCurrentAction a b f πlim)) := by
  rcases exists_uniform_abs_le_of_tendsto_of_lipschitzConstant_le hab π πlim K hK hπ with
    ⟨C, hC, hbound⟩
  have hfAC : AbsolutelyContinuousOnInterval f a b :=
    f.lipschitzWith.lipschitzOnWith.absolutelyContinuousOnInterval
  have hDeriv : Integrable (deriv f) (volume.restrict (Ioc a b)) :=
    hfAC.intervalIntegrable_deriv.1
  have hDom : Integrable (fun t => C * |deriv f t|) (volume.restrict (Ioc a b)) := by
    simpa only [Real.norm_eq_abs] using hDeriv.norm.const_mul C
  have hIntegral :
      Tendsto (fun n => ∫ t in a..b, deriv f t * π n t) atTop
        (𝓝 (∫ t in a..b, deriv f t * πlim t)) := by
    simp_rw [intervalIntegral.integral_of_le hab]
    apply MeasureTheory.tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Ioc a b)) (fun t => C * |deriv f t|)
    · intro n
      exact hDeriv.aestronglyMeasurable.mul
        (π n).lipschitzWith.continuous.aestronglyMeasurable
    · exact hDom
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |deriv f t| * |π n t| ≤ |deriv f t| * C :=
          mul_le_mul_of_nonneg_left
            (hbound n t (by simpa only [uIcc_of_le hab] using ⟨le_of_lt ht.1, ht.2⟩))
            (abs_nonneg _)
        _ = C * |deriv f t| := mul_comm _ _
    · filter_upwards [] with t
      exact tendsto_const_nhds.mul (hπ t)
  rw [show (fun n => intervalCurrentAction a b f (π n)) =
      fun n => f b * π n b - f a * π n a - ∫ t in a..b, deriv f t * π n t by
        funext n
        exact intervalCurrentAction_eq_endpoints_sub_integral_deriv f (π n),
    intervalCurrentAction_eq_endpoints_sub_integral_deriv f πlim]
  exact ((tendsto_const_nhds.mul (hπ b)).sub
    (tendsto_const_nhds.mul (hπ a))).sub hIntegral

section Linearity

/-- The interval action is additive in its coefficient test. -/
theorem intervalCurrentAction_add_left (a b : ℝ) (f g π : LipschitzTest ℝ) :
    intervalCurrentAction a b (f.add g) π =
      intervalCurrentAction a b f π + intervalCurrentAction a b g π := by
  have hπAC : AbsolutelyContinuousOnInterval π a b :=
    π.lipschitzWith.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [intervalCurrentAction, intervalCurrentAction, intervalCurrentAction]
  simp only [LipschitzTest.coe_add, add_mul]
  rw [intervalIntegral.integral_add]
  · exact hπAC.intervalIntegrable_deriv.continuousOn_mul
      f.lipschitzWith.continuous.continuousOn
  · exact hπAC.intervalIntegrable_deriv.continuousOn_mul
      g.lipschitzWith.continuous.continuousOn

/-- The interval action is homogeneous in its coefficient test. -/
theorem intervalCurrentAction_smul_left (a b c : ℝ) (f π : LipschitzTest ℝ) :
    intervalCurrentAction a b (f.smul c) π = c * intervalCurrentAction a b f π := by
  rw [intervalCurrentAction, intervalCurrentAction]
  simp only [LipschitzTest.coe_smul]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

/-- The interval action is additive in its coordinate test. -/
theorem intervalCurrentAction_add_right (a b : ℝ) (f π ρ : LipschitzTest ℝ) :
    intervalCurrentAction a b f (π.add ρ) =
      intervalCurrentAction a b f π + intervalCurrentAction a b f ρ := by
  have hfAC : AbsolutelyContinuousOnInterval f a b :=
    f.lipschitzWith.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [intervalCurrentAction_eq_endpoints_sub_integral_deriv,
    intervalCurrentAction_eq_endpoints_sub_integral_deriv,
    intervalCurrentAction_eq_endpoints_sub_integral_deriv]
  simp only [LipschitzTest.coe_add, mul_add]
  rw [intervalIntegral.integral_add]
  · ring
  · exact hfAC.intervalIntegrable_deriv.mul_continuousOn
      π.lipschitzWith.continuous.continuousOn
  · exact hfAC.intervalIntegrable_deriv.mul_continuousOn
      ρ.lipschitzWith.continuous.continuousOn

/-- The interval action is homogeneous in its coordinate test. -/
theorem intervalCurrentAction_smul_right (a b c : ℝ) (f π : LipschitzTest ℝ) :
    intervalCurrentAction a b f (π.smul c) = c * intervalCurrentAction a b f π := by
  rw [intervalCurrentAction_eq_endpoints_sub_integral_deriv,
    intervalCurrentAction_eq_endpoints_sub_integral_deriv]
  simp only [LipschitzTest.coe_smul]
  rw [show (fun t => deriv f t * (c * π t)) =
      fun t => c * (deriv f t * π t) by funext t; ring,
    intervalIntegral.integral_const_mul]
  ring

end Linearity

/-- A finite-mass metric one-current on a metric measurable space.

The fields record bilinearity, locality, Ambrosio--Kirchheim coordinate
continuity, and a finite controlling measure. -/
structure MetricOneCurrent (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] where
  action : LipschitzTest X → LipschitzTest X → ℝ
  control : FiniteMeasure X
  add_left : ∀ f g π, action (f.add g) π = action f π + action g π
  smul_left : ∀ c f π, action (f.smul c) π = c * action f π
  add_right : ∀ f π ρ, action f (π.add ρ) = action f π + action f ρ
  smul_right : ∀ c f π, action f (π.smul c) = c * action f π
  locality : ∀ f π c (U : Set X), IsOpen U →
    (∀ x ∈ U, π x = c) → (∀ x, f x ≠ 0 → x ∈ U) → action f π = 0
  coordinate_continuous : ∀ f (π : ℕ → LipschitzTest X) πlim K,
    (∀ n, (π n).lipschitzConstant ≤ K) →
    (∀ x, Tendsto (fun n => π n x) atTop (𝓝 (πlim x))) →
    Tendsto (fun n => action f (π n)) atTop (𝓝 (action f πlim))
  mass_le : ∀ f π, |action f π| ≤
    (π.lipschitzConstant : ℝ) * ∫ x, |f x| ∂(control : Measure X)

/-- Lebesgue measure restricted to a bounded oriented interval, viewed as a
finite measure. -/
noncomputable def intervalControlMeasure (a b : ℝ) : FiniteMeasure ℝ :=
  ⟨volume.restrict (Ioc a b), ⟨by simp⟩⟩

/-- The oriented interval action bundled as a finite-mass metric one-current. -/
noncomputable def intervalMetricOneCurrent {a b : ℝ} (hab : a ≤ b) :
    MetricOneCurrent ℝ where
  action := intervalCurrentAction a b
  control := intervalControlMeasure a b
  add_left := intervalCurrentAction_add_left a b
  smul_left := intervalCurrentAction_smul_left a b
  add_right := intervalCurrentAction_add_right a b
  smul_right := intervalCurrentAction_smul_right a b
  locality := by
    intro f π c U hU hπ hf
    exact intervalCurrentAction_eq_zero_of_locally_constant hab f π hU hπ
      (fun x _ hx => hf x hx)
  coordinate_continuous := by
    intro f π πlim K hK hπ
    exact tendsto_intervalCurrentAction_of_pointwise_of_lipschitzConstant_le
      hab f π πlim K hK hπ
  mass_le := by
    intro f π
    simpa only [intervalControlMeasure, FiniteMeasure.toMeasure_mk] using
      abs_intervalCurrentAction_le hab f π

/-- Absolute values of Lipschitz tests are integrable against finite measures
on compact metric spaces. -/
private theorem integrable_abs_lipschitzTest
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : FiniteMeasure X) (f : LipschitzTest X) :
    Integrable (fun x => |f x|) (μ : Measure X) := by
  let g : C(X, ℝ) := ⟨fun x => |f x|, f.lipschitzWith.continuous.abs⟩
  let gb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact g
  convert gb.integrable (μ := (μ : Measure X)) using 1
  funext x
  rfl

/-- Addition of finite-mass metric one-currents.  The controlling measures add. -/
noncomputable def MetricOneCurrent.add
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (T S : MetricOneCurrent X) : MetricOneCurrent X where
  action f π := T.action f π + S.action f π
  control := T.control + S.control
  add_left := by
    intro f g π
    rw [T.add_left, S.add_left]
    ring
  smul_left := by
    intro c f π
    rw [T.smul_left, S.smul_left]
    ring
  add_right := by
    intro f π ρ
    rw [T.add_right, S.add_right]
    ring
  smul_right := by
    intro c f π
    rw [T.smul_right, S.smul_right]
    ring
  locality := by
    intro f π c U hU hπ hf
    rw [T.locality f π c U hU hπ hf, S.locality f π c U hU hπ hf, add_zero]
  coordinate_continuous := by
    intro f π πlim K hK hπ
    exact (T.coordinate_continuous f π πlim K hK hπ).add
      (S.coordinate_continuous f π πlim K hK hπ)
  mass_le := by
    intro f π
    have hT := T.mass_le f π
    have hS := S.mass_le f π
    have hIntT := integrable_abs_lipschitzTest T.control f
    have hIntS := integrable_abs_lipschitzTest S.control f
    calc
      |T.action f π + S.action f π| ≤ |T.action f π| + |S.action f π| :=
        abs_add_le _ _
      _ ≤ (π.lipschitzConstant : ℝ) * ∫ x, |f x| ∂(T.control : Measure X) +
          (π.lipschitzConstant : ℝ) * ∫ x, |f x| ∂(S.control : Measure X) :=
        add_le_add hT hS
      _ = (π.lipschitzConstant : ℝ) *
          ∫ x, |f x| ∂((T.control + S.control : FiniteMeasure X) : Measure X) := by
        rw [FiniteMeasure.toMeasure_add, integral_add_measure hIntT hIntS]
        ring

/-- Pullback commutes with addition of Lipschitz tests. -/
theorem LipschitzTest.add_comp
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f g : LipschitzTest Y) (φ : X → Y) {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    (f.add g).comp φ hφ = (f.comp φ hφ).add (g.comp φ hφ) := by
  cases f with
  | mk ff fK hf =>
    cases g with
    | mk gg gK hg =>
      simp only [LipschitzTest.add, LipschitzTest.comp, add_mul]
      congr

/-- Pullback commutes with real scalar multiplication of Lipschitz tests. -/
theorem LipschitzTest.smul_comp
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (c : ℝ) (f : LipschitzTest Y) (φ : X → Y) {K : ℝ≥0}
    (hφ : LipschitzWith K φ) :
    (f.smul c).comp φ hφ = (f.comp φ hφ).smul c := by
  cases f with
  | mk ff fK hf =>
    simp only [LipschitzTest.smul, LipschitzTest.comp, mul_assoc]
    congr

/-- Push a finite-mass metric one-current forward along a Lipschitz map.  Its
controlling measure is the pushforward control measure scaled by the Lipschitz
constant of the map. -/
noncomputable def MetricOneCurrent.pushforward
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (T : MetricOneCurrent X) (φ : X → Y) {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    MetricOneCurrent Y where
  action f π := T.action (f.comp φ hφ) (π.comp φ hφ)
  control := K • T.control.map φ
  add_left := by
    intro f g π
    rw [LipschitzTest.add_comp, T.add_left]
  smul_left := by
    intro c f π
    rw [LipschitzTest.smul_comp, T.smul_left]
  add_right := by
    intro f π ρ
    rw [LipschitzTest.add_comp, T.add_right]
  smul_right := by
    intro c f π
    rw [LipschitzTest.smul_comp, T.smul_right]
  locality := by
    intro f π c U hU hπ hf
    exact T.locality (f.comp φ hφ) (π.comp φ hφ) c (φ ⁻¹' U)
      (hφ.continuous.isOpen_preimage U hU)
      (fun x hx => hπ (φ x) hx) (fun x hx => hf (φ x) hx)
  coordinate_continuous := by
    intro f π πlim C hC hπ
    apply T.coordinate_continuous (f.comp φ hφ)
      (fun n => (π n).comp φ hφ) (πlim.comp φ hφ) (C * K)
    · intro n
      change (π n).lipschitzConstant * K ≤ C * K
      simpa only [mul_comm] using mul_le_mul_right (hC n) K
    · intro x
      exact hπ (φ x)
  mass_le := by
    intro f π
    have hmap :
        ∫ y, |f y| ∂(T.control.map φ : Measure Y) =
          ∫ x, |f (φ x)| ∂(T.control : Measure X) := by
      rw [FiniteMeasure.toMeasure_map]
      exact integral_map_of_stronglyMeasurable hφ.continuous.measurable
        f.lipschitzWith.continuous.abs.stronglyMeasurable
    calc
      |T.action (f.comp φ hφ) (π.comp φ hφ)| ≤
          ((π.comp φ hφ).lipschitzConstant : ℝ) *
            ∫ x, |(f.comp φ hφ) x| ∂(T.control : Measure X) :=
        T.mass_le (f.comp φ hφ) (π.comp φ hφ)
      _ = (π.lipschitzConstant : ℝ) *
          ∫ y, |f y| ∂((K • T.control.map φ : FiniteMeasure Y) : Measure Y) := by
        simp only [LipschitzTest.comp, Function.comp_apply, NNReal.coe_mul,
          FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
          NNReal.smul_def, smul_eq_mul]
        rw [hmap]
        ring

end MinMax.MetricCurrent
