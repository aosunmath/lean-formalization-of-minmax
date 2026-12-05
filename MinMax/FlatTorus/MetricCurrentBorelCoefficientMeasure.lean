import MinMax.FlatTorus.MetricCurrentLipschitzCoefficientDensity
import MinMax.FlatTorus.MetricOneCurrentBorelCoefficients
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.VectorMeasure.AddContent

/-! # Countable additivity of Borel coefficient tests -/

namespace MinMax.MetricCurrent.MetricOneCurrent

open Function MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [PseudoMetricSpace X] [CompactSpace X] [BorelSpace X] in
private noncomputable def boundedCoefficientMeasure
    (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ≥0)
    (eval : ∀ S : Set X, MeasurableSet S → ℝ)
    (hBound : ∀ S (hS : MeasurableSet S), |eval S hS| ≤ (c : ℝ) * μ.real S)
    (hAdd : ∀ S U (hS : MeasurableSet S) (hU : MeasurableSet U), Disjoint S U →
      eval (S ∪ U) (hS.union hU) = eval S hS + eval U hU) :
    SignedMeasure X := by
  classical
  let m (S : Set X) : ℝ := if hS : MeasurableSet S then eval S hS else 0
  refine VectorMeasure.of_additive_of_le_measure (μ := c • μ) m ?_ ?_ ?_
  · intro S
    by_cases hS : MeasurableSet S
    · simp only [m, dite_eq_left hS, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
      apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))).mp
      rw [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.coe_toReal]
      exact hBound S hS
    · simp only [m, dite_eq_right hS, enorm_zero, zero_le]
  · intro S U hS hU hDis
    simpa only [m, dite_eq_left hS, dite_eq_left hU, dite_eq_left (hS.union hU)] using
      hAdd S U hS hU hDis
  · intro S hS
    exact dite_eq_right hS

/-- Evaluating a metric one-current against a fixed coordinate and the
indicator of a Borel set is a signed measure. -/
noncomputable def borelCoefficientMeasure (T : MetricOneCurrent X) (π : LipschitzTest X) :
    SignedMeasure X :=
  boundedCoefficientMeasure (T.control : Measure X) π.lipschitzConstant (T.borelCoefficientAction π)
    (T.abs_borelCoefficientAction_le π) (T.borelCoefficientAction_disjoint_union π)

@[simp] theorem borelCoefficientMeasure_apply (T : MetricOneCurrent X) (π : LipschitzTest X)
    (S : Set X) (hS : MeasurableSet S) :
    T.borelCoefficientMeasure π S = T.borelCoefficientAction π S hS := by
  classical
  change (if h : MeasurableSet S then T.borelCoefficientAction π S h else 0) = _
  exact dite_eq_left hS

/-- A Borel coefficient action splits over countably many pairwise disjoint
pieces, allowing independent local chart actions to be assembled. -/
theorem hasSum_borelCoefficientAction_iUnion (T : MetricOneCurrent X) (π : LipschitzTest X)
    (S : ℕ → Set X) (hS : ∀ n, MeasurableSet (S n)) (hDis : Pairwise (Disjoint on S)) :
    HasSum (fun n => T.borelCoefficientAction π (S n) (hS n))
      (T.borelCoefficientAction π (⋃ n, S n) (MeasurableSet.iUnion hS)) := by
  simpa only [T.borelCoefficientMeasure_apply π _ (hS _),
    T.borelCoefficientMeasure_apply π _ (MeasurableSet.iUnion hS)] using
      (T.borelCoefficientMeasure π).hasSum_of_disjoint_iUnion hS hDis

/-- For a fixed `L¹` weight, evaluating its restriction against a coordinate
test is a signed measure in the Borel restricting set. -/
noncomputable def weightedBorelCoefficientMeasure (T : MetricOneCurrent X) (π : LipschitzTest X)
    (u : Lp ℝ 1 (T.control : Measure X)) : SignedMeasure X := by
  let μ := (T.control : Measure X)
  let ν := μ.withDensity (fun x => ‖u x‖ₑ)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity (L1.integrable_coeFn u).2.ne
  refine boundedCoefficientMeasure ν π.lipschitzConstant (T.restrictedCoefficientAction π u) ?_
    (T.restrictedCoefficientAction_disjoint_union π u)
  intro S hS
  have hν : ν.real S = ∫ x in S, ‖u x‖ ∂μ := by
    rw [measureReal_def, withDensity_apply _ hS,
      integral_norm_eq_lintegral_enorm (L1.integrable_coeFn u).integrableOn.aestronglyMeasurable]
  rw [hν]
  exact T.abs_restrictedCoefficientAction_le π u S hS

@[simp] theorem weightedBorelCoefficientMeasure_apply (T : MetricOneCurrent X) (π : LipschitzTest X)
    (u : Lp ℝ 1 (T.control : Measure X)) (S : Set X) (hS : MeasurableSet S) :
    T.weightedBorelCoefficientMeasure π u S = T.restrictedCoefficientAction π u S hS := by
  classical
  change (if h : MeasurableSet S then T.restrictedCoefficientAction π u S h else 0) = _
  exact dite_eq_left hS

/-- Evaluation of a weighted coefficient over a countable disjoint union
is the sum of its evaluations over the pieces. -/
theorem hasSum_restrictedCoefficientAction_iUnion (T : MetricOneCurrent X) (π : LipschitzTest X)
    (u : Lp ℝ 1 (T.control : Measure X)) (S : ℕ → Set X) (hS : ∀ n, MeasurableSet (S n))
    (hDis : Pairwise (Disjoint on S)) :
    HasSum (fun n => T.restrictedCoefficientAction π u (S n) (hS n))
      (T.restrictedCoefficientAction π u (⋃ n, S n) (MeasurableSet.iUnion hS)) := by
  simpa only [T.weightedBorelCoefficientMeasure_apply π u _ (hS _),
    T.weightedBorelCoefficientMeasure_apply π u _ (MeasurableSet.iUnion hS)] using
      (T.weightedBorelCoefficientMeasure π u).hasSum_of_disjoint_iUnion hS hDis

/-- The Borel coefficient tests determine the entire continuous coefficient
functional, and hence determine the original action on Lipschitz tests. -/
theorem l1CoefficientAction_eq_of_borelCoefficientTests
    (T : MetricOneCurrent X) (π : LipschitzTest X)
    (F : Lp ℝ 1 (T.control : Measure X) →L[ℝ] ℝ)
    (hF : ∀ (S : Set X) (hS : MeasurableSet S),
      F (indicatorConstLp 1 hS (measure_ne_top (T.control : Measure X) S) (1 : ℝ)) =
        T.borelCoefficientAction π S hS) :
    F = T.l1CoefficientAction π := by
  let μ := (T.control : Measure X)
  let G := T.l1CoefficientAction π
  apply ContinuousLinearMap.ext
  refine Lp.induction (μ := μ) ENNReal.one_ne_top (fun u => F u = G u) ?_ ?_
    (isClosed_eq F.continuous G.continuous)
  · intro c S hS hFinite
    rw [Lp.simpleFunc.coe_indicatorConst]
    have hSmul : indicatorConstLp (μ := μ) 1 hS hFinite.ne c =
        c • indicatorConstLp (μ := μ) 1 hS hFinite.ne (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := μ) (hs := hS) (hμs := hFinite.ne) (c := c),
        indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := μ) (hs := hS) (hμs := hFinite.ne) (c := (1 : ℝ)),
        Lp.coeFn_smul c (indicatorConstLp (μ := μ) 1 hS hFinite.ne (1 : ℝ))] with x hx hOne hMul
      rw [hx, hMul]
      simp only [Pi.smul_apply, smul_eq_mul, hOne]
      by_cases h : x ∈ S <;> simp [h]
    rw [hSmul, map_smul, map_smul, hF S hS]
    rfl
  · intro f g hf hg _ h₁ h₂
    simp only [map_add, h₁, h₂]

section Metric

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem lipschitzToL1_eq_toLp (μ : FiniteMeasure Y) (f : LipschitzTest Y) :
    lipschitzToL1 μ f = ContinuousMap.toLp 1 (μ : Measure Y) ℝ ⟨f, f.lipschitzWith.continuous⟩ := by
  apply Lp.ext
  have h := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (μ : Measure Y)
    (⟨f, f.lipschitzWith.continuous⟩ : C(Y, ℝ))
  exact (Integrable.coeFn_toL1 _).trans h.symm

/-- On a compact metric space, the continuous `L¹` coefficient action is
uniquely determined by its original Lipschitz tests. -/
theorem l1CoefficientAction_unique (T : MetricOneCurrent Y)
    [(T.control : Measure Y).WeaklyRegular] (π : LipschitzTest Y)
    (F : Lp ℝ 1 (T.control : Measure Y) →L[ℝ] ℝ)
    (hF : ∀ f : LipschitzTest Y, F (lipschitzToL1 T.control f) = T.action f π) :
    F = T.l1CoefficientAction π := by
  apply coefficientFunctional_ext (T.control : Measure Y)
  intro f
  rw [← lipschitzToL1_eq_toLp, hF, T.l1CoefficientAction_lipschitz]

/-- Extending the coefficient to `L¹` preserves addition in the coordinate
variable. -/
theorem l1CoefficientAction_add_coordinate (T : MetricOneCurrent Y)
    [(T.control : Measure Y).WeaklyRegular] (π ρ : LipschitzTest Y) :
    T.l1CoefficientAction (π.add ρ) = T.l1CoefficientAction π + T.l1CoefficientAction ρ := by
  symm
  apply T.l1CoefficientAction_unique
  intro f
  simp only [add_apply, T.l1CoefficientAction_lipschitz, T.add_right]

end Metric

end MinMax.MetricCurrent.MetricOneCurrent
