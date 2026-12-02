import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Order.IntermediateValue

/-! # Diameter bounds from the length of a connected carrier -/

namespace MinMax

open MeasureTheory Metric Set
open scoped ENNReal

/-- The length of a preconnected carrier bounds the distance between any
two of its points, by projecting to the distance from the first point. -/
theorem edist_le_hausdorffMeasure_of_isPreconnected {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set X} (hS : IsPreconnected S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    edist x y ≤ (μH[1] : Measure X) S := by
  let F (z : X) := dist x z
  have hF : LipschitzWith 1 F := LipschitzWith.dist_right x
  have hRange : Icc 0 (dist x y) ⊆ F '' S := by
    apply (hS.image F hF.continuous.continuousOn).ordConnected.out
    · exact ⟨x, hx, dist_self x⟩
    · exact mem_image_of_mem F hy
  calc
    edist x y = (μH[1] : Measure ℝ) (Icc 0 (dist x y)) := by
      rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, edist_dist]
    _ ≤ (μH[1] : Measure ℝ) (F '' S) := measure_mono hRange
    _ ≤ (μH[1] : Measure X) S := by
      simpa only [ENNReal.rpow_one, ENNReal.coe_one, one_mul] using
        hF.hausdorffMeasure_image_le (d := 1) zero_le_one S

end MinMax
