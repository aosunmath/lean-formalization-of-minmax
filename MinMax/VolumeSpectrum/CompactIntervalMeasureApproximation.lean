import MinMax.VolumeSpectrum.CompactIntervalPairedCover
import MinMax.VolumeSpectrum.IntervalMeasureApproximation
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Topology.MetricSpace.Thickening

/-! # Approximation of a compact parameter set by short intervals -/

namespace MinMax

open Function MeasureTheory Metric Set unitInterval
open scoped ENNReal symmDiff

/-- A compact set is well approximated in measure by the open interiors
of any sufficiently fine finite closed cover with endpoints in the set.
Removing all endpoints has measure zero for an atomless measure. -/
theorem exists_measureReal_symmDiff_iUnion_Ioo_lt_of_isCompact (μ : Measure I)
    [IsFiniteMeasure μ] [NullSingletonClass μ] {S : Set I} (hS : IsCompact S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {J : Type} [Fintype J] (l r : J → I),
      (∀ j, l j ∈ S) → S ⊆ (⋃ j, Icc (l j) (r j)) →
      (∀ j, dist (l j) (r j) ≤ δ) → μ.real (S ∆ (⋃ j, Ioo (l j) (r j))) < ε := by
  obtain ⟨O, hSO, hO, _, hErr⟩ := hS.isClosed.measurableSet.exists_isOpen_sdiff_lt
    (μ := μ) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨δ, hδ, hNear⟩ := hS.exists_cthickening_subset_open hO hSO
  refine ⟨δ, hδ, fun {J} _ l r hL hCover hMesh => ?_⟩
  let U := ⋃ j, Ioo (l j) (r j)
  have hSub : U ⊆ O := by
    intro x hx
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    have hl : ((l j : I) : ℝ) < x := hx.1
    have hr : (x : ℝ) < r j := hx.2
    have hDist : dist x (l j) ≤ dist (l j) (r j) := by
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hl.le), abs_of_nonpos (sub_nonpos.mpr (hl.trans hr).le)]
      linarith
    exact hNear (mem_cthickening_of_dist_le _ _ _ _ (hL j) (hDist.trans (hMesh j)))
  have hMiss : S \ U ⊆ range l ∪ range r := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hCover hx.1)
    rcases hj.1.eq_or_lt with he | hf
    · exact Or.inl ⟨j, he⟩
    rcases hj.2.eq_or_lt with he | hg
    · exact Or.inr ⟨j, he.symm⟩
    exact (hx.2 (mem_iUnion.mpr ⟨j, hf, hg⟩)).elim
  have hNull : μ (S \ U) = 0 :=
    measure_mono_null hMiss (((finite_range l).union (finite_range r)).countable.measure_zero μ)
  have hBound : μ (S ∆ U) ≤ μ (O \ S) := by
    rw [Set.symmDiff_def]
    refine (measure_union_le _ _).trans ?_
    rw [hNull, zero_add]
    exact measure_mono (sdiff_subset_sdiff_left hSub)
  exact ENNReal.toReal_lt_of_lt_ofReal (hBound.trans_lt hErr)

/-- A paired compact cover in unit-interval subtype coordinates. The same
finite index set labels the intervals in both parametrizations. -/
theorem exists_paired_compactIntervalCover_unitInterval {S : Set I} (hS : IsCompact S)
    {φ : I → I} (hφ : ContinuousOn φ S) (hOrder : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset ℕ) (l r p q : s → I),
      (∀ j, l j ∈ S ∧ r j ∈ S) ∧ (∀ j, l j ≤ r j ∧ p j ≤ q j) ∧
      (∀ j, dist (l j) (r j) ≤ δ ∧ dist (p j) (q j) ≤ δ) ∧
      S ⊆ (⋃ j, Icc (l j) (r j)) ∧ φ '' S ⊆ (⋃ j, Icc (p j) (q j)) ∧
      Pairwise (Disjoint on fun j => Ioo (l j) (r j)) ∧
      Pairwise (Disjoint on fun j => Ioo (p j) (q j)) ∧
      (∀ j, (p j = φ (l j) ∧ q j = φ (r j)) ∨ (q j = φ (l j) ∧ p j = φ (r j))) := by
  let A : Set ℝ := Subtype.val '' S
  let g : ℝ → I := projIcc 0 1 zero_le_one
  let f (x : ℝ) : ℝ := φ (g x)
  have hSub : A ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨u, _, rfl⟩
    exact u.property
  have hg (x : I) : g (x : ℝ) = x := projIcc_of_mem zero_le_one x.property
  have hMaps : MapsTo g A S := by
    rintro _ ⟨u, hu, rfl⟩
    rwa [hg u]
  have hContG : Continuous g := continuous_projIcc
  have hCont : ContinuousOn f A := continuous_subtype_val.comp_continuousOn
    (hφ.comp hContG.continuousOn hMaps)
  have hLift {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) : g x < g y := by
    change (g x : ℝ) < (g y : ℝ)
    rw [show g x = ⟨x, hSub hx⟩ from projIcc_of_mem zero_le_one (hSub hx),
      show g y = ⟨y, hSub hy⟩ from projIcc_of_mem zero_le_one (hSub hy)]
    exact hxy
  have hfOrd : StrictMonoOn f A ∨ StrictAntiOn f A := hOrder.imp
    (fun h _ hx _ hy hxy => h (hMaps hx) (hMaps hy) (hLift hx hy hxy))
    (fun h _ hx _ hy hxy => h (hMaps hx) (hMaps hy) (hLift hx hy hxy))
  obtain ⟨C, hTarget, hCov', hSep'⟩ := exists_paired_compactIntervalCover
    (hS.image continuous_subtype_val) hSub hCont (fun x _ => (φ (g x)).property) hfOrd hδ
  let l (j : C.indices) : I := ⟨C.left j, hSub (C.left_mem j j.property)⟩
  let r (j : C.indices) : I := ⟨C.right j, hSub (C.right_mem j j.property)⟩
  let p (j : C.indices) : I :=
    ⟨min (f (C.left j)) (f (C.right j)), by
      rcases min_choice (f (C.left j)) (f (C.right j)) with h | h
      · exact h.symm ▸ (hTarget j j.property).1
      · exact h.symm ▸ (hTarget j j.property).2.1⟩
  let q (j : C.indices) : I :=
    ⟨max (f (C.left j)) (f (C.right j)), by
      rcases max_choice (f (C.left j)) (f (C.right j)) with h | h
      · exact h.symm ▸ (hTarget j j.property).1
      · exact h.symm ▸ (hTarget j j.property).2.1⟩
  have h₁ (j : C.indices) : f (C.left j) = (φ (l j) : ℝ) := by
    change (φ (g (l j : ℝ)) : ℝ) = _
    rw [hg]
  have h₂ (j : C.indices) : f (C.right j) = (φ (r j) : ℝ) := by
    change (φ (g (r j : ℝ)) : ℝ) = _
    rw [hg]
  have hEnds (j : C.indices) : (p j = φ (l j) ∧ q j = φ (r j)) ∨
      (q j = φ (l j) ∧ p j = φ (r j)) := by
    rcases le_total (f (C.left j)) (f (C.right j)) with h | h
    · exact Or.inl ⟨Subtype.ext ((min_eq_left h).trans (h₁ j)), Subtype.ext ((max_eq_right h).trans (h₂ j))⟩
    · exact Or.inr ⟨Subtype.ext ((max_eq_left h).trans (h₁ j)), Subtype.ext ((min_eq_right h).trans (h₂ j))⟩
  have hOrd (j : C.indices) : l j ≤ r j ∧ p j ≤ q j :=
    ⟨C.left_le_right j j.property, (min_le_left _ _).trans (le_max_left _ _)⟩
  refine ⟨C.indices, l, r, p, q, ?_, hOrd, ?_, ?_, ?_, ?_, ?_, hEnds⟩
  · intro j
    exact ⟨hg (l j) ▸ hMaps (C.left_mem j j.property), hg (r j) ▸ hMaps (C.right_mem j j.property)⟩
  · intro j
    constructor
    · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (C.left_le_right j j.property)), neg_sub]
      exact (C.mesh_lt j j.property).le
    · have hpq : (p j : ℝ) ≤ (q j : ℝ) := (hOrd j).2
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub]
      change max (f (C.left j)) (f (C.right j)) - min (f (C.left j)) (f (C.right j)) ≤ δ
      rw [max_sub_min_eq_abs]
      exact (hTarget j j.property).2.2.le
  · intro u hu
    obtain ⟨i, hi, hui⟩ := C.cover (u : ℝ) (mem_image_of_mem _ hu)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hui⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hFu : f (u : ℝ) = (φ u : ℝ) := by simp [f, hg]
    obtain ⟨i, hi, hui⟩ := hCov' (φ u : ℝ) ⟨u, mem_image_of_mem _ hu, hFu⟩
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hui⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    have h := C.pairwiseDisjoint_interior i.property j.property (fun he => hij (Subtype.ext he))
    exact disjoint_left.mp h (show (x : ℝ) ∈ _ from hx) (show (x : ℝ) ∈ _ from hy)
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    have h := hSep' i.property j.property (fun he => hij (Subtype.ext he))
    exact disjoint_left.mp h (show (x : ℝ) ∈ _ from hx) (show (x : ℝ) ∈ _ from hy)

end MinMax
