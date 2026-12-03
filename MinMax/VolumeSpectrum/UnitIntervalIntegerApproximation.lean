import MinMax.VolumeSpectrum.IntervalIntegerApproximation
import MinMax.VolumeSpectrum.IntervalStepSets

/-!
# Integer step approximation on the unit interval

This module transfers integer interval-step approximation from the real line
to an arbitrary finite atomless measure on the unit interval.

## Main results

* `MinMax.exists_unitInterval_step_integral_abs_sub_lt` — integrable measurable
  integer weights admit arbitrarily accurate finite interval-step approximations.
-/

open Filter MeasureTheory Set
open scoped unitInterval

namespace MinMax

/-- Clamp both endpoints of a finite real interval family to the unit interval
and take the union of the resulting open order intervals. -/
def unitIntervalUnion (u : Finset (ℝ × ℝ)) : Set I :=
  ⋃ p ∈ u, Ioo (projIcc 0 1 zero_le_one p.1) (projIcc 0 1 zero_le_one p.2)

theorem measurableSet_unitIntervalUnion (u : Finset (ℝ × ℝ)) :
    MeasurableSet (unitIntervalUnion u) := by
  exact u.measurableSet_biUnion fun _ _ => measurableSet_Ioo

theorem isIntervalStepSet_unitIntervalUnion (u : Finset (ℝ × ℝ)) :
    IsIntervalStepSet (unitIntervalUnion u) := by
  let l (p : u) := projIcc 0 1 zero_le_one p.val.1
  let r (p : u) := projIcc 0 1 zero_le_one p.val.2
  have h : unitIntervalUnion u = ⋃ p : u, Ioo (l p) (r p) := by
    ext t
    constructor
    · intro ht
      obtain ⟨p, hp, ht⟩ := mem_iUnion₂.mp ht
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, ht⟩
    · intro ht
      obtain ⟨p, hp⟩ := mem_iUnion.mp ht
      exact mem_iUnion₂.mpr ⟨p.val, p.property, hp⟩
  rw [h]
  exact isIntervalStepSet_iUnion_Ioo l r

theorem mem_unitIntervalUnion_iff_mem_relativeIntervalUnion
    {u : Finset (ℝ × ℝ)} {x : I} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    x ∈ unitIntervalUnion u ↔ (x : ℝ) ∈ relativeIntervalUnion u := by
  have hx0' : (0 : ℝ) < x := lt_of_le_of_ne x.2.1 fun h => hx0 (Subtype.ext h.symm)
  have hx1' : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 fun h => hx1 (Subtype.ext h)
  simp only [unitIntervalUnion, relativeIntervalUnion, mem_inter_iff, mem_Icc,
    mem_iUnion, mem_Ioo]
  constructor
  · rintro ⟨p, hp, hpx⟩
    refine ⟨x.2, p, hp, ?_⟩
    change max 0 (min 1 p.1) < (x : ℝ) ∧
      (x : ℝ) < max 0 (min 1 p.2) at hpx
    simpa [max_lt_iff, min_lt_iff, lt_max_iff, lt_min_iff, hx0', hx1',
      not_lt_of_ge hx0'.le, not_lt_of_ge hx1'.le] using hpx
  · rintro ⟨-, p, hp, hpx⟩
    refine ⟨p, hp, ?_⟩
    change max 0 (min 1 p.1) < (x : ℝ) ∧
      (x : ℝ) < max 0 (min 1 p.2)
    simpa [max_lt_iff, min_lt_iff, lt_max_iff, lt_min_iff, hx0', hx1',
      not_lt_of_ge hx0'.le, not_lt_of_ge hx1'.le] using hpx

/-- Every measurable integrable integer weight on the unit interval admits an
arbitrarily accurate finite integer combination of measurable interval step
sets, for any finite atomless measure. -/
theorem exists_unitInterval_step_integral_abs_sub_lt
    (μ : Measure I) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (m : I → ℤ) (hm : Measurable m) (hmInt : Integrable (fun t => (m t : ℝ)) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Finset ℤ) (T : ℤ → Set I),
      (∀ k, MeasurableSet (T k)) ∧
      (∀ k, IsIntervalStepSet (T k)) ∧
      (∫ t, |(m t : ℝ) - ∑ k ∈ K, (k : ℝ) * (T k).indicator 1 t| ∂μ) < ε := by
  let hcoe : MeasurableEmbedding ((↑) : I → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  let ν : Measure ℝ := μ.map ((↑) : I → ℝ)
  let θ : ℝ → ℤ := Function.extend ((↑) : I → ℝ) m 0
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  have hθ : Measurable θ :=
    hcoe.measurable_extend hm measurable_const
  have hθInt : Integrable (fun x => (θ x : ℝ)) ν := by
    rw [hcoe.integrable_map_iff]
    apply hmInt.congr
    filter_upwards [] with t
    simp [θ]
  have hθSupp (x : ℝ) (hx : θ x ≠ 0) : x ∈ Icc (0 : ℝ) 1 := by
    by_contra hxi
    exact hx (by simp [θ, Function.extend_val_apply' hxi])
  obtain ⟨K, U, hU⟩ := exists_intervalStep_integral_abs_sub_lt_of_integrable
    ν θ hθ hθInt hθSupp hε
  let T : ℤ → Set I := fun k => unitIntervalUnion (U k)
  refine ⟨K, T, fun k => measurableSet_unitIntervalUnion (U k),
    fun k => isIntervalStepSet_unitIntervalUnion (U k), ?_⟩
  have hmap :
      (∫ x, |(θ x : ℝ) - intervalStep K U x| ∂ν) =
        ∫ t, |(m t : ℝ) - intervalStep K U (t : ℝ)| ∂μ := by
    calc
      (∫ x, |(θ x : ℝ) - intervalStep K U x| ∂ν) =
          ∫ t, |(θ (t : ℝ) : ℝ) - intervalStep K U (t : ℝ)| ∂μ := by
        exact hcoe.integral_map (μ := μ)
          (fun x : ℝ => |(θ x : ℝ) - intervalStep K U x|)
      _ = ∫ t, |(m t : ℝ) - intervalStep K U (t : ℝ)| ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with t
        simp [θ]
  rw [hmap] at hU
  have hne0 : ∀ᵐ t : I ∂μ, t ≠ 0 := by
    rw [ae_iff]
    simp
  have hne1 : ∀ᵐ t : I ∂μ, t ≠ 1 := by
    rw [ae_iff]
    simp
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hU
  filter_upwards [hne0, hne1] with t ht0 ht1
  have hstep : (∑ k ∈ K, (k : ℝ) * (T k).indicator 1 t) =
      intervalStep K U (t : ℝ) := by
    change (∑ k ∈ K, (k : ℝ) * (T k).indicator 1 t) =
      ∑ k ∈ K, (k : ℝ) * (relativeIntervalUnion (U k)).indicator 1 (t : ℝ)
    apply Finset.sum_congr rfl
    intro k hk
    have hmem : t ∈ T k ↔ (t : ℝ) ∈ relativeIntervalUnion (U k) := by
      exact mem_unitIntervalUnion_iff_mem_relativeIntervalUnion ht0 ht1
    by_cases htk : t ∈ T k
    · have hrk := hmem.mp htk
      simp [htk, hrk]
    · have hrk : (t : ℝ) ∉ relativeIntervalUnion (U k) := fun h => htk (hmem.mpr h)
      simp [htk, hrk]
  rw [hstep]

end MinMax
