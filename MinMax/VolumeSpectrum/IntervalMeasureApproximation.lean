import Mathlib.Data.Set.SymmDiff
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Finite interval approximation in measure

This module approximates a measurable subset of the compact unit interval, for
an arbitrary finite Borel measure on `ℝ`, by a finite union of relative open
intervals. No atomlessness hypothesis is needed, including at the endpoints.

## Main results

* `MinMax.exists_finset_Ioo_measure_symmDiff_lt` — finite relative-open interval
  approximation in symmetric-difference measure.
-/

open MeasureTheory Metric Set
open scoped symmDiff

namespace MinMax

/-- A measurable subset of `[0, 1]` can be approximated in
symmetric-difference measure by the intersection of `[0, 1]` with a finite
union of open intervals. This holds for every finite Borel measure on `ℝ`, with
no atomlessness assumption. -/
theorem exists_finset_Ioo_measure_symmDiff_lt
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    {s : Set ℝ} (hs : MeasurableSet s) (hsI : s ⊆ Icc (0 : ℝ) 1)
    {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ t : Finset (ℝ × ℝ),
      μ (s ∆ (Icc (0 : ℝ) 1 ∩ ⋃ p ∈ t, Ioo p.1 p.2)) < ε := by
  by_cases hεtop : ε = ⊤
  · subst ε
    refine ⟨∅, ?_⟩
    simp
  have hhalf : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨K, hKs, hK, hSK⟩ :=
    hs.exists_isCompact_sdiff_lt (measure_lt_top μ s).ne hhalf
  obtain ⟨U, hsU, hU, -, hUS⟩ :=
    hs.exists_isOpen_sdiff_lt (measure_lt_top μ s).ne hhalf
  let ι := {p : ℝ × ℝ // Ioo p.1 p.2 ⊆ U}
  let c : ι → Set ℝ := fun p => Ioo p.1.1 p.1.2
  have hc : ∀ p, IsOpen (c p) := fun p => isOpen_Ioo
  have hKcover : K ⊆ ⋃ p, c p := by
    intro x hx
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x (hsU (hKs hx))
    let p : ι := ⟨(x - r, x + r), by simpa only [Real.ball_eq_Ioo] using hrU⟩
    refine mem_iUnion_of_mem p ?_
    change x ∈ Ioo (x - r) (x + r)
    constructor <;> linarith
  obtain ⟨q, hKq⟩ := hK.elim_finite_subcover c hc hKcover
  let t : Finset (ℝ × ℝ) := q.image Subtype.val
  refine ⟨t, ?_⟩
  let V := Icc (0 : ℝ) 1 ∩ ⋃ p ∈ t, Ioo p.1 p.2
  have hKV : K ⊆ V := by
    intro x hx
    refine ⟨hsI (hKs hx), ?_⟩
    rcases mem_iUnion.mp (hKq hx) with ⟨p, hp⟩
    rcases mem_iUnion.mp hp with ⟨hpq, hxp⟩
    refine mem_iUnion_of_mem p.1 ?_
    exact mem_iUnion_of_mem (Finset.mem_image.mpr ⟨p, hpq, rfl⟩) hxp
  have hVU : V ⊆ U := by
    intro x hx
    rcases mem_iUnion.mp hx.2 with ⟨p, hp⟩
    rcases mem_iUnion.mp hp with ⟨hpt, hxp⟩
    rcases Finset.mem_image.mp hpt with ⟨i, hiq, rfl⟩
    exact i.2 hxp
  have hsV : s \ V ⊆ s \ K := by
    rintro x ⟨hxs, hxV⟩
    exact ⟨hxs, fun hxK => hxV (hKV hxK)⟩
  have hVs : V \ s ⊆ U \ s := by
    rintro x ⟨hxV, hxs⟩
    exact ⟨hVU hxV, hxs⟩
  change μ (s ∆ V) < ε
  calc
    μ (s ∆ V) = μ ((s \ V) ∪ (V \ s)) := by rw [Set.symmDiff_def]
    _ ≤ μ (s \ V) + μ (V \ s) := measure_union_le _ _
    _ ≤ μ (s \ K) + μ (U \ s) := add_le_add (measure_mono hsV) (measure_mono hVs)
    _ < ε / 2 + ε / 2 := WithTop.add_lt_add hSK hUS
    _ = ε := ENNReal.add_halves ε

end MinMax
