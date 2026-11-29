import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Averaging integer thresholds over one period

Averaging the absolute difference of integer thresholds over the phase
of the threshold gives the distance of the two real heights. This is the
scalar layer-cake identity for a height with integer monodromy.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set

private theorem intervalIntegrable_floor_sub (a l r : ℝ) :
    IntervalIntegrable (fun s : ℝ => (⌊a - s⌋ : ℝ)) volume l r := by
  apply Antitone.intervalIntegrable
  intro s t h
  change (⌊a - t⌋ : ℝ) ≤ (⌊a - s⌋ : ℝ)
  exact_mod_cast Int.floor_mono (sub_le_sub_left h a)

theorem intervalIntegrable_abs_floor_sub_difference (a b l r : ℝ) :
    IntervalIntegrable (fun s : ℝ => |(⌊a - s⌋ : ℝ) - (⌊b - s⌋ : ℝ)|) volume l r :=
  ((intervalIntegrable_floor_sub a l r).sub (intervalIntegrable_floor_sub b l r)).abs

/-- The mean of the integer thresholds of a real height over one period. -/
theorem integral_floor_sub_unit (a : ℝ) : (∫ s in (0 : ℝ)..1, (⌊a - s⌋ : ℝ)) = a - 1 := by
  let k : ℤ := ⌊a⌋
  let b := a - (k : ℝ)
  have hk₀ : (k : ℝ) ≤ a := Int.floor_le a
  have hk₁ : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  have hb₀ : 0 ≤ b := sub_nonneg.mpr hk₀
  have hb₁ : b ≤ 1 := by dsimp [b]; linarith
  have hLeft : (∫ s in (0 : ℝ)..b, (⌊a - s⌋ : ℝ)) = b * (k : ℝ) := by
    calc
      _ = ∫ _ in (0 : ℝ)..b, (k : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hb₀
        intro s hs
        have hFloor : ⌊a - s⌋ = k := Int.floor_eq_iff.mpr
          ⟨by dsimp [b] at hs; linarith [hs.2], by linarith [hs.1]⟩
        change (⌊a - s⌋ : ℝ) = k
        rw [hFloor]
      _ = _ := by simp
  have hRight : (∫ s in b..(1 : ℝ), (⌊a - s⌋ : ℝ)) = (1 - b) * ((k : ℝ) - 1) := by
    calc
      _ = ∫ _ in b..(1 : ℝ), ((k : ℝ) - 1) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hb₁
        intro s hs
        have hFloor : ⌊a - s⌋ = k - 1 := by
          apply Int.floor_eq_iff.mpr
          push_cast
          dsimp [b] at hs
          exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
        change (⌊a - s⌋ : ℝ) = (k : ℝ) - 1
        rw [hFloor, Int.cast_sub, Int.cast_one]
      _ = _ := by simp [mul_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_floor_sub a 0 b)
    (intervalIntegrable_floor_sub a b 1), hLeft, hRight]
  dsimp [b]
  ring

/-- Periodic averaging of integer threshold differences recovers the distance
between the two heights. There is no restriction on their separation. -/
theorem integral_abs_floor_sub_difference_unit (a b : ℝ) :
    (∫ s in (0 : ℝ)..1, |(⌊a - s⌋ : ℝ) - (⌊b - s⌋ : ℝ)|) = |a - b| := by
  have ordered (x y : ℝ) (h : y ≤ x) :
      (∫ s in (0 : ℝ)..1, |(⌊x - s⌋ : ℝ) - (⌊y - s⌋ : ℝ)|) = x - y := by
    have hf (s : ℝ) : (⌊y - s⌋ : ℝ) ≤ (⌊x - s⌋ : ℝ) := by
      exact_mod_cast Int.floor_mono (sub_le_sub_right h s)
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (hf _))]
    rw [intervalIntegral.integral_sub (intervalIntegrable_floor_sub _ _ _) (intervalIntegrable_floor_sub _ _ _),
      integral_floor_sub_unit, integral_floor_sub_unit]
    ring
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered a b h
  · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [abs_sub_comm] using ordered b a h

end MinMax.FlatTorus
