import MinMax.FlatTorus.QuotientRelativeMetricCurrentContinuity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Lipschitz coefficients are dense in the control-measure space -/

namespace MinMax.MetricCurrent

open Function MeasureTheory Set Topology
open scoped NNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private theorem denseRange_lipschitzTest_toContinuousMap :
    DenseRange (fun f : LipschitzTest X => (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ))) := by
  let L : Set C(X, ℝ) := {f | ∃ K : ℝ≥0, LipschitzWith K f}
  have hL : Dense L := by
    apply dense_iff_closure_eq.mpr
    apply ContinuousMap.sublattice_closure_eq_top L
    · exact ⟨ContinuousMap.const X 0, 0, LipschitzWith.const 0⟩
    · intro f hf g hg
      obtain ⟨K, hK⟩ := hf
      obtain ⟨D, hD⟩ := hg
      exact ⟨max K D, hK.min hD⟩
    · intro f hf g hg
      obtain ⟨K, hK⟩ := hf
      obtain ⟨D, hD⟩ := hg
      exact ⟨max K D, hK.max hD⟩
    · intro v x y
      by_cases hxy : y = x
      · subst y
        exact ⟨ContinuousMap.const X (v x), ⟨0, LipschitzWith.const _⟩, rfl, rfl⟩
      let a := (v y - v x) / dist y x
      let d : LipschitzTest X := ⟨(dist · x), 1, LipschitzWith.dist_left x⟩
      let f := (LipschitzTest.const (v x)).add (d.smul a)
      refine ⟨⟨f, f.lipschitzWith.continuous⟩, ⟨_, f.lipschitzWith⟩, ?_, ?_⟩
      · change v x + a * dist x x = v x
        rw [dist_self, mul_zero, add_zero]
      · change v x + a * dist y x = v y
        dsimp [a]
        rw [div_mul_cancel₀ _ (dist_ne_zero.mpr hxy)]
        ring
  apply hL.mono
  rintro f ⟨K, hK⟩
  exact ⟨⟨f, K, hK⟩, ContinuousMap.ext fun _ => rfl⟩

/-- The classes of Lipschitz coefficient tests are dense in `L¹` on a compact
metric space with finite Borel measure. -/
theorem denseRange_lipschitzTest_toLp [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    DenseRange (fun f : LipschitzTest X => ContinuousMap.toLp 1 μ ℝ
      (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ))) := by
  let J : C(X, ℝ) →L[ℝ] Lp ℝ 1 μ := ContinuousMap.toLp 1 μ ℝ
  have hJ : DenseRange J := ContinuousMap.toLp_denseRange (p := 1) ℝ μ ℝ (by norm_num)
  exact DenseRange.comp hJ denseRange_lipschitzTest_toContinuousMap J.continuous

/-- Continuous extensions of a coefficient action to `L¹` agree if they
agree on all Lipschitz tests. -/
theorem coefficientFunctional_ext [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular] {F G : Lp ℝ 1 μ →L[ℝ] ℝ}
    (h : ∀ f : LipschitzTest X, F (ContinuousMap.toLp 1 μ ℝ ⟨f, f.lipschitzWith.continuous⟩) =
      G (ContinuousMap.toLp 1 μ ℝ ⟨f, f.lipschitzWith.continuous⟩)) : F = G := by
  apply DFunLike.coe_injective
  apply Continuous.ext_on (denseRange_lipschitzTest_toLp μ) F.continuous G.continuous
  rintro _ ⟨f, rfl⟩
  exact h f

end MinMax.MetricCurrent
