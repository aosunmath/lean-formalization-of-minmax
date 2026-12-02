import MinMax.VolumeSpectrum.FiniteIntervalCells
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! # Sets with constant membership on finitely many interval cells -/

namespace MinMax

open Filter MeasureTheory Set unitInterval

/-- A set has finitely many interval cuts if membership is constant on
each open cell between cuts. Membership at a cut may be arbitrary. -/
def IsIntervalStepSet (S : Set I) : Prop :=
  ∃ cuts : Finset I, 0 ∈ cuts ∧ 1 ∈ cuts ∧
    ∀ p ∈ intervalCells cuts, ∀ x ∈ Ioo p.1 p.2, ∀ y ∈ Ioo p.1 p.2, x ∈ S ↔ y ∈ S

theorem isIntervalStepSet_iUnion_cells {cuts : Finset I} (h₀ : 0 ∈ cuts) (h₁ : 1 ∈ cuts)
    {t : Finset (I × I)} (h : t ⊆ intervalCells cuts) :
    IsIntervalStepSet (⋃ p ∈ t, Ioo p.1 p.2) := by
  refine ⟨cuts, h₀, h₁, fun p hp x hx y hy => ?_⟩
  have hDis := intervalCells_pairwiseDisjoint cuts
  have hImp (u v : I) (hu : u ∈ Ioo p.1 p.2) (hv : v ∈ Ioo p.1 p.2)
      (hMem : u ∈ ⋃ q ∈ t, Ioo q.1 q.2) : v ∈ ⋃ q ∈ t, Ioo q.1 q.2 := by
    obtain ⟨q, hq, hU⟩ := mem_iUnion₂.mp hMem
    have he : p = q := by
      by_contra! hne
      exact Set.disjoint_left.mp (hDis hp (h hq) hne) hu hU
    exact mem_iUnion₂.mpr ⟨q, hq, he ▸ hv⟩
  exact ⟨hImp x y hx hy, hImp y x hy hx⟩

/-- A finite union of open intervals has cuts at the interval endpoints. -/
theorem isIntervalStepSet_iUnion_Ioo {J : Type*} [Fintype J] (l r : J → I) :
    IsIntervalStepSet (⋃ j, Ioo (l j) (r j)) := by
  classical
  let cuts := insert 0 (insert 1 (Finset.univ.image l ∪ Finset.univ.image r))
  have hLeft (j : J) : l j ∈ cuts := by simp [cuts, Finset.mem_image]
  have hRight (j : J) : r j ∈ cuts := by simp [cuts, Finset.mem_image]
  refine ⟨cuts, by simp [cuts], by simp [cuts], fun p hp x hx y hy => ?_⟩
  have hImp (u v : I) (hu : u ∈ Ioo p.1 p.2) (hv : v ∈ Ioo p.1 p.2)
      (hMem : u ∈ ⋃ j, Ioo (l j) (r j)) : v ∈ ⋃ j, Ioo (l j) (r j) := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hMem
    rcases intervalCell_subset_Ioo_or_disjoint hp (hLeft j) (hRight j) with h | h
    · exact mem_iUnion.mpr ⟨j, h hv⟩
    · exact (disjoint_left.mp h hu hj).elim
  exact ⟨hImp x y hx hy, hImp y x hy hx⟩

private theorem intervalCell_subset_of_refinement {u v : Finset I} (h₀ : 0 ∈ u) (h₁ : 1 ∈ u)
    (hSub : u ⊆ v) {p : I × I} (hp : p ∈ intervalCells v) :
    ∃ q ∈ intervalCells u, Ioo p.1 p.2 ⊆ Ioo q.1 q.2 := by
  obtain ⟨_, _, hLt, hDis⟩ := mem_intervalCells.mp hp
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hLt
  have hX : x ∉ (u : Set I) := fun h => Set.disjoint_left.mp hDis (hSub h) hx
  have hCover : x ∈ ⋃ q ∈ intervalCells u, Ioo q.1 q.2 := by
    rw [iUnion_intervalCells_eq_compl u h₀ h₁]
    exact hX
  obtain ⟨q, hq, hX⟩ := mem_iUnion₂.mp hCover
  have hcut := mem_intervalCells.mp hq
  rcases intervalCell_subset_Ioo_or_disjoint hp (hSub hcut.1) (hSub hcut.2.1) with h | h
  · exact ⟨q, hq, h⟩
  · exact (Set.disjoint_left.mp h hx hX).elim

theorem IsIntervalStepSet.sdiff {S T : Set I} (hS : IsIntervalStepSet S) (hT : IsIntervalStepSet T) :
    IsIntervalStepSet (S \ T) := by
  classical
  obtain ⟨u, hu₀, hu₁, hu⟩ := hS
  obtain ⟨v, hv₀, hv₁, hv⟩ := hT
  refine ⟨u ∪ v, Finset.mem_union_left _ hu₀, Finset.mem_union_left _ hu₁, ?_⟩
  intro p hp x hx y hy
  obtain ⟨a, ha, hA⟩ := intervalCell_subset_of_refinement hu₀ hu₁ Finset.subset_union_left hp
  obtain ⟨b, hb, hB⟩ := intervalCell_subset_of_refinement hv₀ hv₁ Finset.subset_union_right hp
  exact and_congr (hu a ha x (hA hx) y (hA hy)) (not_congr (hv b hb x (hB hx) y (hB hy)))

/-- For an atomless measure, a set with finitely many cuts is almost
everywhere a disjoint union of some of its open cells. -/
theorem IsIntervalStepSet.exists_cells_ae_eq {S : Set I} (hS : IsIntervalStepSet S)
    [MeasurableSpace I] (μ : Measure I) [NullSingletonClass μ] :
    ∃ cuts : Finset I, ∃ t : Finset (I × I), t ⊆ intervalCells cuts ∧
      S =ᵐ[μ] (⋃ p ∈ t, Ioo p.1 p.2) := by
  classical
  obtain ⟨cuts, h₀, h₁, h⟩ := hS
  let t := (intervalCells cuts).filter fun p => Ioo p.1 p.2 ⊆ S
  refine ⟨cuts, t, Finset.filter_subset _ _, ?_⟩
  have hNull : ∀ᵐ x ∂μ, x ∉ (cuts : Set I) :=
    ae_iff.mpr (by
      simp only [not_not]
      exact cuts.finite_toSet.countable.measure_zero μ)
  filter_upwards [hNull] with x hx
  apply propext
  constructor
  · intro hxS
    have hCover : x ∈ ⋃ p ∈ intervalCells cuts, Ioo p.1 p.2 := by
      rw [iUnion_intervalCells_eq_compl cuts h₀ h₁]
      exact hx
    obtain ⟨p, hp, hP⟩ := mem_iUnion₂.mp hCover
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, fun y hy => (h p hp x hP y hy).mp hxS⟩, hP⟩
  · intro hxU
    obtain ⟨p, hp, hP⟩ := mem_iUnion₂.mp hxU
    exact (Finset.mem_filter.mp hp).2 hP

end MinMax
