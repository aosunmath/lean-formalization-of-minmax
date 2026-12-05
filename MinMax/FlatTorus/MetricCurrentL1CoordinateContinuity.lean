import MinMax.FlatTorus.MetricCurrentBorelCoefficientMeasure

namespace MinMax.MetricCurrent.MetricOneCurrent

open Filter MeasureTheory Set Topology
open scoped NNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem testLp_eq_continuous (μ : FiniteMeasure X) (f : LipschitzTest X) :
    lipschitzToL1 μ f = ContinuousMap.toLp 1 (μ : Measure X) ℝ ⟨f, f.lipschitzWith.continuous⟩ := by
  apply Lp.ext
  exact (Integrable.coeFn_toL1 _).trans (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (μ : Measure X)
    (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ))).symm

/-- The extended coefficient action retains coordinate continuity for
pointwise limits with bounded Lipschitz constants. -/
theorem tendsto_l1CoefficientAction (T : MetricOneCurrent X) [(T.control : Measure X).WeaklyRegular]
    (g : Lp ℝ 1 (T.control : Measure X)) (πs : ℕ → LipschitzTest X) (π : LipschitzTest X)
    (K : ℝ≥0) (hK : ∀ n, (πs n).lipschitzConstant ≤ K)
    (hπ : ∀ x, Tendsto (fun n => πs n x) atTop (𝓝 (π x))) :
    Tendsto (fun n => T.l1CoefficientAction (πs n) g) atTop (𝓝 (T.l1CoefficientAction π g)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let M := (K : ℝ) + (π.lipschitzConstant : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := ε / (4 * M)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨f, hNear⟩ := (denseRange_lipschitzTest_toLp (T.control : Measure X)).mem_nhds
    (Metric.ball_mem_nhds g hδ)
  let a := lipschitzToL1 T.control f
  have hClose : ‖g - a‖ < δ := by
    change ContinuousMap.toLp 1 (T.control : Measure X) ℝ
      (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ)) ∈ Metric.ball g δ at hNear
    rw [← testLp_eq_continuous] at hNear
    simpa only [a, Metric.mem_ball, dist_comm, dist_eq_norm] using hNear
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (T.coordinate_continuous f πs π K hK hπ) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hControl (ρ : LipschitzTest X) (hρ : (ρ.lipschitzConstant : ℝ) ≤ M) :
      dist (T.l1CoefficientAction ρ g) (T.l1CoefficientAction ρ a) < M * δ := by
    rw [Real.dist_eq, ← map_sub]
    exact (T.abs_l1CoefficientAction_le ρ (g - a)).trans_lt
      ((mul_le_mul_of_nonneg_right hρ (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hClose hM))
  have hK₁ : ((πs n).lipschitzConstant : ℝ) ≤ M := by
    have h : ((πs n).lipschitzConstant : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK n
    dsimp [M]
    linarith [π.lipschitzConstant.coe_nonneg]
  have hK₂ : (π.lipschitzConstant : ℝ) ≤ M := by
    dsimp [M]
    linarith [K.coe_nonneg]
  have hMiddle : dist (T.l1CoefficientAction (πs n) a) (T.l1CoefficientAction π a) < ε / 2 := by
    simpa only [a, T.l1CoefficientAction_lipschitz] using hN n hn
  calc
    dist (T.l1CoefficientAction (πs n) g) (T.l1CoefficientAction π g) ≤
        dist (T.l1CoefficientAction (πs n) g) (T.l1CoefficientAction (πs n) a) +
        dist (T.l1CoefficientAction (πs n) a) (T.l1CoefficientAction π a) +
        dist (T.l1CoefficientAction π a) (T.l1CoefficientAction π g) := dist_triangle4 _ _ _ _
    _ < M * δ + ε / 2 + M * δ := by
      have hLast := hControl π hK₂
      rw [dist_comm] at hLast
      exact add_lt_add (add_lt_add (hControl _ hK₁) hMiddle) hLast
    _ = ε := by
      dsimp only [δ]
      field_simp [hM.ne']
      ring

end MinMax.MetricCurrent.MetricOneCurrent
