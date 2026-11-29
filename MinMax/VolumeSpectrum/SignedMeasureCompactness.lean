import MinMax.VolumeSpectrum.SignedRiesz
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Weak sequential compactness for bounded signed measures

The integration functionals are bounded in the dual of the separable
space of continuous functions. Sequential Banach–Alaoglu and signed
Riesz representation give a weakly convergent subsequence.
-/

namespace MinMax

open Filter MeasureTheory Metric Set Topology

/-- A sequence of signed measures of bounded total variation on a compact
second-countable space has a weakly convergent subsequence. -/
theorem exists_subseq_signedMeasure_weak {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (m : ℕ → SignedMeasure X) {B : ℝ} (hB : ∀ n, (m n).variation.real univ ≤ B) :
    ∃ (V : SignedMeasure X) (k : ℕ → ℕ), StrictMono k ∧ ∀ f : C(X, ℝ),
      Tendsto (fun n => ∫ᵛ x, f x ∂<•m (k n)) atTop (𝓝 (∫ᵛ x, f x ∂<•V)) := by
  let L (n : ℕ) : WeakDual ℝ C(X, ℝ) := StrongDual.toWeakDual (signedMeasureIntegration (m n))
  have hL (n : ℕ) : L n ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ C(X, ℝ)) B := by
    change signedMeasureIntegration (m n) ∈ closedBall (0 : StrongDual ℝ C(X, ℝ)) B
    exact Metric.mem_closedBall.mpr ((dist_zero_right (signedMeasureIntegration (m n))).trans_le
      ((norm_signedMeasureIntegration_le (m n)).trans (hB n)))
  obtain ⟨Λ, _, k, hk, h⟩ := WeakDual.isSeqCompact_closedBall ℝ C(X, ℝ) 0 B (x := L) hL
  refine ⟨signedRiesz Λ.toStrongDual, k, hk, ?_⟩
  intro f
  rw [integral_signedRiesz]
  exact ((WeakDual.eval_continuous f).tendsto Λ).comp h

end MinMax
