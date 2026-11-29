import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# Summing vector measures of summable variation

Absolute summability over the product of the measure index and the
pieces of a measurable partition gives countable additivity of the
setwise sum.
-/

namespace MinMax

open Function MeasureTheory Set
open scoped ENNReal

variable {X J E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- A setwise sum of vector measures has variation dominated by the sum
of the component variations. -/
theorem variation_le_sum_of_vectorMeasure_hasSum (m : J → VectorMeasure X E) (M : VectorMeasure X E)
    (hM : ∀ s : Set X, MeasurableSet s → HasSum (fun j => m j s) (M s)) :
    M.variation ≤ Measure.sum (fun j => (m j).variation) := by
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro s hs
  rw [Measure.sum_apply _ hs]
  exact (hM s hs).enorm_le_of_bounded ENNReal.summable.hasSum (fun j => (m j).enorm_measure_le_variation s)

set_option maxHeartbeats 500000 in
/-- A family of vector measures whose total variations are summable has
a vector measure as its setwise sum. -/
theorem exists_vectorMeasure_hasSum_of_variation_summable [CompleteSpace E] (m : J → VectorMeasure X E)
    (hMass : (∑' j, (m j).variation univ) < ∞) :
    ∃ M : VectorMeasure X E, (∀ s : Set X, HasSum (fun j => m j s) (M s)) ∧
      M.variation ≤ Measure.sum (fun j => (m j).variation) := by
  let f (s : Set X) := ∑' j, m j s
  have hSum (s : Set X) : HasSum (fun j => m j s) (f s) := by
    apply Summable.hasSum
    apply Summable.of_enorm
    apply ne_of_lt
    exact (ENNReal.tsum_le_tsum fun j => ((m j).enorm_measure_le_variation s).trans (measure_mono (subset_univ s))).trans_lt hMass
  let M : VectorMeasure X E :=
    { measureOf' := f
      empty' := by simp [f]
      not_measurable' := fun _ hs => by simp [f, VectorMeasure.not_measurable _ hs]
      m_iUnion' := by
        intro s hs hdisj
        let a (p : J × ℕ) := m p.1 (s p.2)
        have hProd : Summable a := by
          apply Summable.of_enorm
          apply ne_of_lt
          rw [ENNReal.tsum_prod']
          calc
            _ ≤ ∑' j, (m j).variation (⋃ n, s n) := by
              apply ENNReal.tsum_le_tsum
              intro j
              rw [measure_iUnion hdisj hs]
              exact ENNReal.tsum_le_tsum fun n => (m j).enorm_measure_le_variation (s n)
            _ < ∞ := (ENNReal.tsum_le_tsum fun _ => measure_mono (subset_univ _)).trans_lt hMass
        have hGrouped := hProd.hasSum.prod_fiberwise (fun j => (m j).m_iUnion hs hdisj)
        have hReorder : HasSum (fun p : ℕ × J => m p.2 (s p.1)) (∑' p, a p) :=
          (Equiv.prodComm ℕ J).hasSum_iff.mpr hProd.hasSum
        have hGrouped' := hReorder.prod_fiberwise (fun n => hSum (s n))
        change HasSum (fun n => f (s n)) (f (⋃ n, s n))
        rw [show f (⋃ n, s n) = ∑' p, a p from hGrouped.tsum_eq]
        exact hGrouped' }
  have hM (s : Set X) : HasSum (fun j => m j s) (M s) := hSum s
  exact ⟨M, hM, variation_le_sum_of_vectorMeasure_hasSum m M fun s _ => hM s⟩

end MinMax
