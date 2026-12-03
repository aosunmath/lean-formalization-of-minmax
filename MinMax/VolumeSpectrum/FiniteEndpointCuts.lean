import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Basic

/-! # Metric ball cuts for finite endpoint pairings -/

namespace MinMax

open MeasureTheory Metric Set
open scoped ENNReal

/-- If the sum of the paired distances is below `r`, a ball centered at
`a` with radius between zero and `r` puts both ends of each pair on the
same side. -/
theorem exists_ball_radius_avoiding_pairs {X J : Type*} [PseudoMetricSpace X] [Fintype J]
    (p q : J → X) (a : X) {r : ℝ} (hSmall : ∑ j, dist (p j) (q j) < r) :
    ∃ t ∈ Ioo (0 : ℝ) r, ∀ j, dist (p j) a < t ↔ dist (q j) a < t := by
  classical
  let S (j : J) := uIcc (dist (p j) a) (dist (q j) a)
  have hS (j : J) : (volume : Measure ℝ) (S j) ≤ ENNReal.ofReal (dist (p j) (q j)) := by
    change volume (Icc (min (dist (p j) a) (dist (q j) a)) (max (dist (p j) a) (dist (q j) a))) ≤ _
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    have h := abs_dist_sub_le (p j) (q j) a
    rcases le_total (dist (p j) a) (dist (q j) a) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)] at *
      linarith only [h]
    · rwa [max_eq_left hle, min_eq_right hle, ← abs_of_nonneg (sub_nonneg.mpr hle)]
  have hCover : ¬ Ioo (0 : ℝ) r ⊆ ⋃ j, S j := by
    intro hSub
    have hLe := (measure_mono (μ := (volume : Measure ℝ)) hSub).trans (measure_iUnion_le _)
    rw [Real.volume_Ioo, sub_zero, tsum_fintype] at hLe
    have h := hLe.trans (Finset.sum_le_sum fun j _ => hS j)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)] at h
    exact hSmall.not_ge ((ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => dist_nonneg)).mp h)
  obtain ⟨t, ht, htOff⟩ := not_subset.mp hCover
  refine ⟨t, ht, fun j => ?_⟩
  have hNo : t ∉ S j := fun h => htOff (mem_iUnion.mpr ⟨j, h⟩)
  constructor
  · intro hp
    by_contra hq
    exact hNo ⟨(min_le_left _ _).trans hp.le, (le_of_not_gt hq).trans (le_max_right _ _)⟩
  · intro hq
    by_contra hp
    exact hNo ⟨(min_le_right _ _).trans hq.le, (le_of_not_gt hp).trans (le_max_left _ _)⟩

end MinMax
