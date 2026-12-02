import MinMax.VolumeSpectrum.FiniteIntervalCells
import MinMax.VolumeSpectrum.IntervalMeasureApproximation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! # Approximation by disjoint intervals for atomless measures -/

namespace MinMax

open Filter Function MeasureTheory Set unitInterval
open scoped symmDiff

private theorem mem_Ioo_projIcc_iff {x : I} (hx : x ∈ Ioo (0 : I) 1) (a b : ℝ) :
    x ∈ Ioo (projIcc 0 1 zero_le_one a) (projIcc 0 1 zero_le_one b) ↔ (x : ℝ) ∈ Ioo a b := by
  have h₀ : 0 < (x : ℝ) := hx.1
  have h₁ : (x : ℝ) < 1 := hx.2
  change (max 0 (min 1 a) < (x : ℝ) ∧ (x : ℝ) < max 0 (min 1 b)) ↔ _
  simp [max_lt_iff, min_lt_iff, lt_max_iff, lt_min_iff, h₀, h₁, not_lt_of_ge h₀.le, not_lt_of_ge h₁.le]

/-- For a finite atomless measure on the unit interval, disjoint open cells
approximate every measurable set in symmetric-difference measure. -/
theorem exists_finset_disjoint_Ioo_measure_symmDiff_lt
    (μ : Measure I) [IsFiniteMeasure μ] [NullSingletonClass μ] {S : Set I} (hS : MeasurableSet S)
    {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ cuts : Finset I, 0 ∈ cuts ∧ 1 ∈ cuts ∧ ∃ t : Finset (I × I),
      t ⊆ intervalCells cuts ∧ μ (S ∆ (⋃ p ∈ t, Ioo p.1 p.2)) < ε := by
  classical
  let j : I → ℝ := Subtype.val
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe measurableSet_Icc
  let ν := μ.map j
  let _ : IsFiniteMeasure ν := μ.isFiniteMeasure_map j
  have hjS : MeasurableSet (j '' S) := hj.measurableSet_image' hS
  have hSub : j '' S ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  obtain ⟨s, hs⟩ := exists_finset_Ioo_measure_symmDiff_lt ν hjS
    hSub hε
  let U := Icc (0 : ℝ) 1 ∩ ⋃ p ∈ s, Ioo p.1 p.2
  let V := j ⁻¹' U
  have hU : MeasurableSet U := measurableSet_Icc.inter
    (MeasurableSet.biUnion s.countable_toSet fun _ _ => measurableSet_Ioo)
  have hApprox : μ (S ∆ V) < ε := by
    change ν ((j '' S) ∆ U) < ε at hs
    rw [Measure.map_apply hj.measurable (hjS.symmDiff hU)] at hs
    have hPre : j ⁻¹' ((j '' S) ∆ U) = S ∆ V := by
      change (j ⁻¹' (j '' S)) ∆ (j ⁻¹' U) = _
      rw [hj.injective.preimage_image]
    rwa [hPre] at hs
  let clamp (a : ℝ) := projIcc 0 1 zero_le_one a
  let cuts : Finset I := insert 0 (insert 1 ((s.image fun p => clamp p.1) ∪ (s.image fun p => clamp p.2)))
  have h₀ : (0 : I) ∈ cuts := Finset.mem_insert_self _ _
  have h₁ : (1 : I) ∈ cuts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let t := (intervalCells cuts).filter fun p => Ioo p.1 p.2 ⊆ V
  have ht : t ⊆ intervalCells cuts := Finset.filter_subset _ _
  have hSelect {p : I × I} (hp : p ∈ intervalCells cuts) {x : I} (hx : x ∈ Ioo p.1 p.2)
      (hV : x ∈ V) : p ∈ t := by
    have hxInt : x ∈ Ioo (0 : I) 1 := ⟨bot_le.trans_lt hx.1, hx.2.trans_le le_top⟩
    obtain ⟨q, hq, hqx⟩ := mem_iUnion₂.mp (show j x ∈ ⋃ a ∈ s, Ioo a.1 a.2 from hV.2)
    have hLeft : clamp q.1 ∈ cuts :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)))
    have hRight : clamp q.2 ∈ cuts :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)))
    have hxQ : x ∈ Ioo (clamp q.1) (clamp q.2) := (mem_Ioo_projIcc_iff hxInt _ _).2 hqx
    apply Finset.mem_filter.mpr ⟨hp, ?_⟩
    rcases intervalCell_subset_Ioo_or_disjoint hp hLeft hRight with h | h
    · intro y hy
      have hyInt : y ∈ Ioo (0 : I) 1 := ⟨bot_le.trans_lt hy.1, hy.2.trans_le le_top⟩
      exact ⟨y.property, mem_iUnion₂.mpr ⟨q, hq, (mem_Ioo_projIcc_iff hyInt _ _).mp (h hy)⟩⟩
    · exact (Set.disjoint_left.mp h hx hxQ).elim
  have hW : V =ᵐ[μ] (⋃ p ∈ t, Ioo p.1 p.2) := by
    have hNull : ∀ᵐ x ∂μ, x ∉ (cuts : Set I) :=
      ae_iff.mpr (by
        simp only [not_not]
        exact cuts.finite_toSet.countable.measure_zero μ)
    filter_upwards [hNull] with x hx
    apply propext
    constructor
    · intro hxV
      have hCover : x ∈ ⋃ p ∈ intervalCells cuts, Ioo p.1 p.2 := by
        rw [iUnion_intervalCells_eq_compl cuts h₀ h₁]
        exact hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hCover
      exact mem_iUnion₂.mpr ⟨p, hSelect hp hxp hxV, hxp⟩
    · rintro hxU
      obtain ⟨p, hp, hxP⟩ := mem_iUnion₂.mp hxU
      exact (Finset.mem_filter.mp hp).2 hxP
  refine ⟨cuts, h₀, h₁, t, ht, ?_⟩
  have he : μ (S ∆ V) = μ (S ∆ (⋃ p ∈ t, Ioo p.1 p.2)) := by
    apply measure_congr
    filter_upwards [hW] with x hx
    change (x ∈ S ∆ V) = (x ∈ S ∆ (⋃ p ∈ t, Ioo p.1 p.2))
    simp only [Set.symmDiff_def, mem_union, Set.mem_sdiff, hx]
  rw [← he]
  exact hApprox

end MinMax
