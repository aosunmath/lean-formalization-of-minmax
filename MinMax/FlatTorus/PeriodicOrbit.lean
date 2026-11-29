import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Monotone
import MinMax.VolumeSpectrum.SimpleArcMeasure

/-!
# First return for orbits of bounded injective length

If equality at two times yields a period and small positive return
times are excluded, any return gives a least positive period.
A bound on injective time intervals forces a return on a sufficiently
long interval.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set
open scoped ENNReal NNReal

/-- A continuous orbit whose injective time intervals have bounded length
has a simple period, provided every repeated point gives a period and
the initial point has no arbitrarily small positive return times. -/
theorem exists_simple_period_of_bounded_injective_time {X : Type*} [TopologicalSpace X] [T2Space X]
    (q : ℝ → X) (hq : Continuous q)
    (hOrbit : ∀ {a b : ℝ}, q a = q b → Periodic q (b - a))
    {δ : ℝ} (hδ : 0 < δ) (hLocal : ∀ t, 0 < t → t < δ → q t ≠ q 0)
    {B : ℝ} (hBound : ∀ b, InjOn q (Icc 0 b) → b ≤ B) :
    ∃ T > 0, Periodic q T ∧ InjOn q (Ico 0 T) ∧ q '' Icc 0 T = range q := by
  let b := B + 1
  have hn : ¬ InjOn q (Icc 0 b) := by
    intro h
    have hB := hBound b h
    dsimp [b] at hB
    linarith
  have hTwo : ∃ s ∈ Icc 0 b, ∃ t ∈ Icc 0 b, q s = q t ∧ s ≠ t := by
    by_contra! H
    apply hn
    intro s hs t ht h
    exact H s hs t ht h
  obtain ⟨s, _, t, _, hst, hne⟩ := hTwo
  let P := {p : ℝ | 0 < p ∧ Periodic q p}
  have hP : P.Nonempty := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨t - s, sub_pos.mpr h, hOrbit hst⟩
    · exact ⟨s - t, sub_pos.mpr h, hOrbit hst.symm⟩
  have hLower : ∀ p ∈ P, δ ≤ p := by
    intro p hp
    by_contra! h
    have he : q p = q 0 := by simpa only [zero_add] using hp.2 0
    exact hLocal p hp.1 h he
  have hBdd : BddBelow P := ⟨δ, hLower⟩
  let T := sInf P
  have hT : 0 < T := hδ.trans_le (le_csInf hP hLower)
  have hClosed : IsClosed {p : ℝ | Periodic q p} := by
    have he : {p : ℝ | Periodic q p} = ⋂ x : ℝ, {p | q (x + p) = q x} := by
      ext p
      simp only [mem_iInter, mem_ofPred_eq, Periodic]
    rw [he]
    exact isClosed_iInter fun x => isClosed_eq (hq.comp (continuous_const.add continuous_id)) continuous_const
  have hMin : Periodic q T :=
    (closure_minimal (fun _ hp => hp.2) hClosed) (csInf_mem_closure hP hBdd)
  have hInj : InjOn q (Ico 0 T) := by
    intro x hx y hy hxy
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · have hm : T ≤ y - x := csInf_le hBdd ⟨sub_pos.mpr h, hOrbit hxy⟩
      linarith only [hm, hx.1, hy.2]
    · have hm : T ≤ x - y := csInf_le hBdd ⟨sub_pos.mpr h, hOrbit hxy.symm⟩
      linarith only [hm, hy.1, hx.2]
  exact ⟨T, hT, hMin, hInj, by simpa only [zero_add] using hMin.image_Icc hT 0⟩

/-- A locally simple unit-speed orbit confined to a set of finite length
has a first positive period, when repeated points imply periodicity. -/
theorem exists_simple_period_of_unit_speed_in_finite_length {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (q : ℝ → X) {K : ℝ≥0} (hq : LipschitzWith K q)
    (hSpeed : ∀ b ≥ 0, eVariationOn q (Icc 0 b) = ENNReal.ofReal b)
    (hOrbit : ∀ {a b : ℝ}, q a = q b → Periodic q (b - a))
    {δ : ℝ} (hδ : 0 < δ) (hLocal : ∀ t, 0 < t → t < δ → q t ≠ q 0)
    {H : Set X} (hH : μH[1] H ≠ ⊤) (hRange : range q ⊆ H) :
    ∃ T > 0, Periodic q T ∧ InjOn q (Ico 0 T) ∧ q '' Icc 0 T = range q := by
  apply exists_simple_period_of_bounded_injective_time q hq.continuous hOrbit hδ hLocal
    (B := (μH[1] H).toReal)
  intro b hb
  by_cases h : 0 ≤ b
  · have he : μH[1] (q '' Icc 0 b) = ENNReal.ofReal b :=
      (hausdorffMeasure_image_Icc_eq_eVariationOn_of_injOn hq h (hb.mono Ioo_subset_Icc_self)).trans (hSpeed b h)
    have hLe : ENNReal.ofReal b ≤ μH[1] H := he.symm.trans_le (measure_mono ((image_subset_range _ _).trans hRange))
    simpa only [ENNReal.toReal_ofReal h] using ENNReal.toReal_mono hH hLe
  · exact (le_of_lt (lt_of_not_ge h)).trans ENNReal.toReal_nonneg

end MinMax.FlatTorus
