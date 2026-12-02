import MinMax.FlatTorus.TorusArcChartTransition

/-! # Countable additivity on measurable portions of an embedded torus arc -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal symmDiff

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Countably many disjoint parameter restrictions are absolutely summable
in ambient flat norm. Their sum is the restriction to their union. -/
theorem HasTorusMeasurableArcRestriction.hasSum_of_disjoint
    {x : Plane} {a b : Torus basis} {γ : Path a b} {hx : (x : Torus basis) = a}
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    (S : ℕ → Set I) (hS : ∀ n, MeasurableSet (S n)) (hDis : Pairwise (Disjoint on S))
    (z : ℕ → TorusAmbientFlatChains basis) (hz : ∀ n, HasTorusMeasurableArcRestriction x γ hx (S n) (z n))
    {w : TorusAmbientFlatChains basis} (hw : HasTorusMeasurableArcRestriction x γ hx (⋃ n, S n) w) :
    HasSum z w ∧ Summable (fun n => ‖z n‖) := by
  classical
  let μ := torusArcParameterVariation x γ hx
  let _ : IsFiniteMeasure μ := isFiniteMeasure_torusArcParameterVariation x γ hx hγ hInj
  let U (s : Finset ℕ) := ⋃ n ∈ s, S n
  have hU (s : Finset ℕ) : MeasurableSet (U s) :=
    MeasurableSet.biUnion s.countable_toSet fun n _ => hS n
  have hSub (s : Finset ℕ) : U s ⊆ ⋃ n, S n := by
    intro t ht
    obtain ⟨n, _, htn⟩ := mem_iUnion₂.mp ht
    exact mem_iUnion.mpr ⟨n, htn⟩
  have hFinite (s : Finset ℕ) :
      HasTorusMeasurableArcRestriction x γ hx (U s) (∑ n ∈ s, z n) := by
    induction s using Finset.induction_on with
    | empty =>
      have hStep : IsIntervalStepSet (∅ : Set I) := ⟨{0, 1}, by simp, by simp, by simp⟩
      simpa only [U, Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty, map_zero]
        using hasTorusMeasurableArcRestriction_of_stepSet x γ hx MeasurableSet.empty hStep 0 (by simp)
    | insert n s hn ih =>
      have hDS : Disjoint (S n) (U s) := by
        apply disjoint_left.mpr
        intro t ht hts
        obtain ⟨j, hj, htj⟩ := mem_iUnion₂.mp hts
        have hne : n ≠ j := fun he => hn (he.symm ▸ hj)
        exact disjoint_left.mp (hDis hne) ht htj
      have h := (hz n).symmDiff hγ hInj ih
      rw [hDS.symmDiff_eq_sup] at h
      change HasTorusMeasurableArcRestriction x γ hx (S n ∪ U s) (z n + ∑ j ∈ s, z j) at h
      simpa only [U, Finset.set_biUnion_insert, Finset.sum_insert hn] using h
  have hMeasure : HasSum (fun n => μ.real (S n)) (μ.real (⋃ n, S n)) := by
    have hEq := measure_iUnion (μ := μ) hDis hS
    change HasSum (fun n => (μ (S n)).toReal) ((μ (⋃ n, S n)).toReal)
    rw [hEq, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
    exact ENNReal.hasSum_toReal (hEq ▸ measure_ne_top μ (⋃ n, S n))
  refine ⟨?_, Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hMeasure.summable⟩
  · have hErr (s : Finset ℕ) : μ.real ((⋃ n, S n) ∆ U s) =
        μ.real (⋃ n, S n) - ∑ n ∈ s, μ.real (S n) := by
      rw [symmDiff_of_ge (hSub s), measureReal_sdiff (hSub s) (hU s)]
      congr 1
      exact measureReal_biUnion_finset (fun _ _ _ _ hne => hDis hne) (fun n _ => hS n)
    have hLim : Tendsto (fun s : Finset ℕ => μ.real ((⋃ n, S n) ∆ U s)) atTop (𝓝 0) := by
      simp_rw [hErr]
      simpa only [SummationFilter.unconditional_filter, sub_self] using
        (tendsto_const_nhds (x := μ.real (⋃ n, S n))).sub hMeasure
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hLim.eventually_lt_const hε] with s h
    rw [dist_comm]
    exact (dist_torusMeasurableArcRestrictions_le hγ hInj hw (hFinite s)).trans_lt h
  · exact norm_le_of_hasTorusAmbientMassBound _ ((hz n).hasTorusAmbientMassBound hγ hInj)

end MinMax.FlatTorus
