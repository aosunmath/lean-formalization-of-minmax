import MinMax.FlatTorus.QuotientRelativeMetricCurrentContinuity

/-! # Linear combinations of metric one-current actions -/

namespace MinMax.MetricCurrent

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The metric current that acts by zero on every pair of tests. -/
noncomputable def MetricOneCurrent.zero : MetricOneCurrent X where
  action _ _ := 0
  control := 0
  add_left _ _ _ := by simp
  smul_left _ _ _ := by simp
  add_right _ _ _ := by simp
  smul_right _ _ _ := by simp
  locality _ _ _ _ _ _ _ := rfl
  coordinate_continuous _ _ _ _ _ _ := tendsto_const_nhds
  mass_le _ _ := by simp

/-- Scaling scales the mass control by the absolute value of the scalar. -/
noncomputable def MetricOneCurrent.smul (c : ℝ) (T : MetricOneCurrent X) : MetricOneCurrent X where
  action f π := c * T.action f π
  control := Real.nnabs c • T.control
  add_left f g π := by rw [T.add_left, mul_add]
  smul_left d f π := by rw [T.smul_left, mul_left_comm c d]
  add_right f π ρ := by rw [T.add_right, mul_add]
  smul_right d f π := by rw [T.smul_right, mul_left_comm c d]
  locality f π d U hU hπ hf := by rw [T.locality f π d U hU hπ hf, mul_zero]
  coordinate_continuous f π πlim K hK hπ := (T.coordinate_continuous f π πlim K hK hπ).const_mul c
  mass_le f π := by
    rw [abs_mul, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    calc
      |c| * |T.action f π| ≤ |c| * ((π.lipschitzConstant : ℝ) * ∫ x, |f x| ∂(T.control : Measure X)) :=
        mul_le_mul_of_nonneg_left (T.mass_le f π) (abs_nonneg _)
      _ = _ := by simp only [Real.coe_nnabs]; ring

/-- The variation estimate controls changes in the coefficient test
uniformly over coordinate tests of bounded Lipschitz constant. -/
theorem MetricOneCurrent.abs_sub_action_le_of_uniform_coefficient (T : MetricOneCurrent X)
    (f g π : LipschitzTest X) (ε : ℝ) (h : ∀ q, dist (g q) (f q) ≤ ε) :
    |T.action g π - T.action f π| ≤
      (π.lipschitzConstant : ℝ) * ((T.control : Measure X).real univ * ε) := by
  have hEval := T.mass_le (g.add (f.smul (-1))) π
  rw [T.add_left, T.smul_left, neg_one_mul, ← sub_eq_add_neg] at hEval
  refine hEval.trans (mul_le_mul_of_nonneg_left ?_ π.lipschitzConstant.coe_nonneg)
  change (∫ q, |g.add (f.smul (-1)) q| ∂(T.control : Measure X)) ≤
    (T.control : Measure X).real univ • ε
  rw [← integral_const]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const ε)
  filter_upwards [] with q
  change |g q + -1 * f q| ≤ ε
  simpa only [Real.dist_eq, neg_one_mul, ← sub_eq_add_neg] using h q

/-- Simultaneous convergence of test pairs, with the coefficient converging
uniformly and the coordinate converging pointwise with bounded Lipschitz constants. -/
theorem MetricOneCurrent.tendsto_action_pair
    (T : MetricOneCurrent X) (f π : LipschitzTest X) (g ρ : ℕ → LipschitzTest X)
    (K : ℝ≥0) (hK : ∀ n, (ρ n).lipschitzConstant ≤ K)
    (hρ : ∀ q, Tendsto (fun n => ρ n q) atTop (𝓝 (π q)))
    (ε : ℕ → ℝ) (hε₀ : ∀ n, 0 ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hNear : ∀ n q, dist (g n q) (f q) ≤ ε n) :
    Tendsto (fun n => T.action (g n) (ρ n)) atTop (𝓝 (T.action f π)) := by
  let C := (T.control : Measure X).real univ
  have hDiff : Tendsto (fun n => T.action (g n) (ρ n) - T.action f (ρ n)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (g := fun n => (K : ℝ) * (C * ε n)) ?_ ?_
    · intro n
      rw [Real.dist_eq, sub_zero]
      exact (T.abs_sub_action_le_of_uniform_coefficient f (g n) (ρ n) (ε n) (hNear n)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hK n) (mul_nonneg measureReal_nonneg (hε₀ n)))
    · simpa only [mul_zero] using ((hε.const_mul C).const_mul (K : ℝ))
  have hCoord := T.coordinate_continuous f ρ π K hK hρ
  simpa only [sub_add_cancel, zero_add] using hDiff.add hCoord

end MinMax.MetricCurrent
