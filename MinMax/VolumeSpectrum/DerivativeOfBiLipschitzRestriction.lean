import MinMax.VolumeSpectrum.IsolatedPoints
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Rademacher

/-! # Nonvanishing derivative under a lower metric bound on a subset -/

namespace MinMax

open Filter MeasureTheory Metric Set Topology

private theorem deriv_ne_zero_of_dist_lower_at_accumulation {f : ℝ → ℝ} {S : Set ℝ} {t c : ℝ}
    (ht : t ∈ S) (hAccum : t ∈ closure (S \ {t})) (hf : DifferentiableAt ℝ f t) (hc : 0 < c)
    (hLower : ∀ u ∈ S, ∀ v ∈ S, c * dist u v ≤ dist (f u) (f v)) : deriv f t ≠ 0 := by
  let _ : NeBot (𝓝[S \ {t}] t) := mem_closure_iff_nhdsWithin_neBot.mp hAccum
  have hLim : Tendsto (fun u => |slope f t u|) (𝓝[S \ {t}] t) (𝓝 |deriv f t|) :=
    ((hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).abs).mono_left
      (nhdsWithin_mono _ fun _ hu => hu.2)
  have hEvent : ∀ᶠ u in 𝓝[S \ {t}] t, c ≤ |slope f t u| := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hNe : u ≠ t := fun h => hu.2 (mem_singleton_iff.mpr h)
    rw [slope_def_field, abs_div, le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hNe))]
    simpa only [Real.dist_eq] using hLower u hu.1 t ht
  have h := ge_of_tendsto hLim hEvent
  intro hZero
  rw [hZero, abs_zero] at h
  exact hc.not_ge h

/-- A Lipschitz real function with a positive lower distance bound on a
measurable set has nonzero derivative almost everywhere on that set. -/
theorem ae_deriv_ne_zero_of_dist_lower {f : ℝ → ℝ} {S : Set ℝ} {L : NNReal} {c : ℝ}
    (hf : LipschitzWith L f) (hS : MeasurableSet S) (hc : 0 < c)
    (hLower : ∀ u ∈ S, ∀ v ∈ S, c * dist u v ≤ dist (f u) (f v)) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict S, deriv f t ≠ 0 := by
  let E := {t ∈ S | t ∉ closure (S \ {t})}
  have hNull : (volume : Measure ℝ) E = 0 := (countable_isolated_points S).measure_zero _
  have hE : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ E :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hNull)
  filter_upwards [ae_restrict_of_ae hE, ae_restrict_mem hS,
    ae_restrict_of_ae (hf.ae_differentiableAt (μ := volume))] with t htE ht htDiff
  have hAccum : t ∈ closure (S \ {t}) := by
    by_contra hn
    exact htE ⟨ht, hn⟩
  exact deriv_ne_zero_of_dist_lower_at_accumulation ht hAccum htDiff hc hLower

end MinMax
