import MinMax.FlatTorus.LipschitzPathGraphCover
import MinMax.FlatTorus.TorusLoopCurrent

/-!
# Graph carriers for planar path variation

Countably many graphs over the two orthonormal coordinates carry the
variation of a Lipschitz path. Points with zero velocity have no mass.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set Topology
open scoped NNReal ENNReal unitInterval

/-- The variation of a Lipschitz planar path is concentrated on a countable
union of Lipschitz graphs over the two coordinate axes. -/
theorem exists_lipschitz_graphs_carrying_planePathVectorMeasure
    (F : C(I, Plane)) {K : ℝ≥0} (hF : LipschitzWith K F) :
    ∃ gx gy : (ℕ × ℚ × ℚ) → ℝ → ℝ,
      (∀ i, ∃ L : ℝ≥0, LipschitzWith L (gx i)) ∧
      (∀ i, ∃ L : ℝ≥0, LipschitzWith L (gy i)) ∧
      (planePathVectorMeasure F).variation
        ((⋃ i, {p : Plane | p 1 = gx i (p 0)}) ∪ (⋃ i, {p : Plane | p 0 = gy i (p 1)}))ᶜ = 0 := by
  let π (i : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  let q := pathExtension F
  let x (t : ℝ) := π 0 (q t)
  let y (t : ℝ) := π 1 (q t)
  have hq := lipschitzWith_pathExtension hF
  have hx : LipschitzWith (‖π 0‖₊ * K) x := (π 0).lipschitzWith.comp hq
  have hy : LipschitzWith (‖π 1‖₊ * K) y := (π 1).lipschitzWith.comp hq
  obtain ⟨gx, hgx, hX⟩ := exists_countable_lipschitz_graph_cover_of_deriv_ne_zero x y _ hy
  obtain ⟨gy, hgy, hY⟩ := exists_countable_lipschitz_graph_cover_of_deriv_ne_zero y x _ hx
  refine ⟨gx, gy, hgx, hgy, ?_⟩
  let G := (⋃ i, {p : Plane | p 1 = gx i (p 0)}) ∪ (⋃ i, {p : Plane | p 0 = gy i (p 1)})
  have hm : MeasurableSet G := by
    apply (MeasurableSet.iUnion ?_).union (MeasurableSet.iUnion ?_)
    · intro i
      obtain ⟨_, hi⟩ := hgx i
      exact (isClosed_eq (π 1).continuous (hi.continuous.comp (π 0).continuous)).measurableSet
    · intro i
      obtain ⟨_, hi⟩ := hgy i
      exact (isClosed_eq (π 0).continuous (hi.continuous.comp (π 1).continuous)).measurableSet
  have hZero (t : ℝ) (ht : q t ∉ G) : planePathVelocity F t = 0 := by
    have hx0 : deriv x t = 0 := by
      by_contra h
      obtain ⟨i, hi⟩ := hX t h
      exact ht (Or.inl (mem_iUnion.mpr ⟨i, hi.symm⟩))
    have hy0 : deriv y t = 0 := by
      by_contra h
      obtain ⟨i, hi⟩ := hY t h
      exact ht (Or.inr (mem_iUnion.mpr ⟨i, hi.symm⟩))
    ext i
    fin_cases i
    · exact hx0
    · exact hy0
  change (planePathVectorMeasure F).variation Gᶜ = 0
  apply le_antisymm _ bot_le
  let m := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hLe := (VectorMeasure.variation_map_le (μ := m.withDensityᵥ (planePathVelocity F))
    (φ := q)) Gᶜ
  change (planePathVectorMeasure F).variation Gᶜ ≤ _ at hLe
  refine hLe.trans_eq ?_
  rw [Measure.variation_withDensityᵥ (integrable_planePathVelocity hF), Measure.map_apply hq.continuous.measurable hm.compl,
    withDensity_apply _ (hm.compl.preimage hq.continuous.measurable)]
  refine setLIntegral_eq_zero (hm.compl.preimage hq.continuous.measurable) fun t ht => ?_
  simp only [hZero t ht, enorm_zero, Pi.zero_apply]

end MinMax.FlatTorus
