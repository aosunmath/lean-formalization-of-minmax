import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Continuity sets for finite weak measure limits
-/

namespace MinMax

open Filter MeasureTheory Set Topology

/-- Weakly convergent finite measures converge on every set whose
frontier has zero limiting mass. -/
theorem tendsto_finiteMeasure_apply_of_null_frontier
    {X T : Type*} [Nonempty X] [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] {l : Filter T}
    {μ : FiniteMeasure X} {μs : T → FiniteMeasure X} (hLim : Tendsto μs l (𝓝 μ))
    {S : Set X} (hS : μ (frontier S) = 0) :
    Tendsto (fun t => μs t S) l (𝓝 (μ S)) := by
  by_cases hμ : μ = 0
  · subst μ
    have hUpper : Tendsto (fun t => (μs t).mass) l (𝓝 0) := by simpa using hLim.mass
    have hz : Tendsto (fun t => μs t S) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
        (fun _ => zero_le) (fun t => (μs t).apply_le_mass S)
    simpa using hz
  · have hN := FiniteMeasure.tendsto_normalize_of_tendsto hLim hμ
    have hFront : μ.normalize (frontier S) = 0 := by
      rw [μ.self_eq_mass_mul_normalize] at hS
      exact (mul_eq_zero.mp hS).resolve_left (μ.mass_nonzero_iff.mpr hμ)
    have hP := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hN hFront
    simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hLim.mass.mul hP

end MinMax
