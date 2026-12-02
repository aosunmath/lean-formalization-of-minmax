import MinMax.FlatTorus.TorusAmbientMassAlgebra
import MinMax.FlatTorus.TorusRectifiableArcRestriction

/-! # Finite cell restrictions of an embedded Lipschitz arc -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

local instance : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
  Measure.nullSingletonClass_hausdorff _ (by norm_num)

/-- Removing an interval's endpoints does not change the restricted measure. -/
theorem restrict_torusPathVectorMeasure_image_Icc_eq_image_Ioo
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ) (s t : I) :
    (torusPathVectorMeasure x γ hx).restrict (γ '' Icc s t) =
      (torusPathVectorMeasure x γ hx).restrict (γ '' Ioo s t) := by
  let V := torusPathVectorMeasure x γ hx
  let C : Set (Torus basis) := γ '' Icc s t
  let O : Set (Torus basis) := γ '' Ioo s t
  let e := γ.continuous.isClosedEmbedding hInj
  have hC : MeasurableSet C := e.measurableEmbedding.measurableSet_image' measurableSet_Icc
  have hO : MeasurableSet O := e.measurableEmbedding.measurableSet_image' measurableSet_Ioo
  have hSub : O ⊆ C := image_mono Ioo_subset_Icc_self
  have hEnds : C \ O ⊆ {γ s, γ t} := by
    rintro _ ⟨⟨u, hu, rfl⟩, huO⟩
    have h : u ∉ Ioo s t := fun hh => huO ⟨u, hh, rfl⟩
    rcases hu.1.eq_or_lt with e | e
    · exact Or.inl (congrArg γ e.symm)
    rcases hu.2.eq_or_lt with f | f
    · exact Or.inr (congrArg γ f)
    exact (h ⟨e, f⟩).elim
  have hV : V.variation ≤ (μH[1] : Measure (Torus basis)) := by
    rw [variation_torusPathVectorMeasure_eq_hausdorffMeasure x γ hx hγ hInj.injOn]
    exact Measure.restrict_le_self
  have hEndsNull : (μH[1] : Measure (Torus basis)) ({γ s, γ t} : Set (Torus basis)) = 0 :=
    ((finite_singleton (γ t)).insert (γ s)).countable.measure_zero _
  have hNull : V.variation (C \ O) = 0 :=
    le_antisymm ((hV _).trans_eq (measure_mono_null hEnds hEndsNull)) zero_le
  have hZero : V.restrict (C \ O) = 0 := by
    apply VectorMeasure.variation_eq_zero.mp
    rw [VectorMeasure.variation_restrict (hC.diff hO)]
    exact Measure.restrict_eq_zero.mpr hNull
  have h := V.restrict_inter_add_sdiff hC hO
  rw [inter_eq_right.mpr hSub, hZero, add_zero] at h
  exact h.symm

private theorem exists_torusArcGenerated_restrict_image_Ioo
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ) {s t : I} (hst : s < t) :
    ∃ W : torusArcGeneratedOneChains basis,
      W.val = (torusPathVectorMeasure x γ hx).restrict (γ '' Ioo s t) ∧
      HasTorusAmbientMassBound (torusArcGeneratedInAmbientCompletion basis W)
        ((torusPathVectorMeasure x γ hx).variation.real (γ '' Ioo s t)) := by
  obtain ⟨W, hW, hMass⟩ := exists_torusArcGenerated_restrict_image_Icc x γ hx hγ hInj hst
  have he := restrict_torusPathVectorMeasure_image_Icc_eq_image_Ioo x γ hx hγ hInj s t
  have hClose := (γ.continuous.isClosedEmbedding hInj).measurableEmbedding.measurableSet_image'
    (measurableSet_Icc (a := s) (b := t))
  have hOpen := (γ.continuous.isClosedEmbedding hInj).measurableEmbedding.measurableSet_image'
    (measurableSet_Ioo (a := s) (b := t))
  have hLength := congrArg (fun v : VectorMeasure (Torus basis) Plane => v.variation.real univ) he
  rw [measureReal_def, measureReal_def, VectorMeasure.variation_restrict hClose, VectorMeasure.variation_restrict hOpen,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hLength
  refine ⟨W, hW.trans he, ?_⟩
  rw [measureReal_def, ← hLength]
  exact hMass

/-- On a finite union of disjoint open intervals, the restricted arc
measure is the sum of the individually restricted arc measures. -/
theorem restrict_torusPathVectorMeasure_image_iUnion_Ioo_eq_sum
    {J : Type*} [Fintype J] (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) (hInj : Injective γ)
    (l r : J → I) (hDis : Pairwise (Disjoint on fun p => Ioo (l p) (r p))) :
    let V := torusPathVectorMeasure x γ hx
    V.restrict (γ '' (⋃ p, Ioo (l p) (r p))) = ∑ p, V.restrict (γ '' Ioo (l p) (r p)) := by
  classical
  intro V
  let C (p : J) : Set (Torus basis) := γ '' Ioo (l p) (r p)
  have hC (p : J) : MeasurableSet (C p) :=
    (γ.continuous.isClosedEmbedding hInj).measurableEmbedding.measurableSet_image' measurableSet_Ioo
  have hDC : Pairwise (Disjoint on C) := fun _ _ hne =>
    (hDis hne).image hInj.injOn (subset_univ _) (subset_univ _)
  have hSum (s : Finset J) : V.restrict (⋃ p ∈ s, C p) = ∑ p ∈ s, V.restrict (C p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hSep : Disjoint (C p) (⋃ j ∈ s, C j) := by
        apply disjoint_left.mpr
        intro y hyp hy
        obtain ⟨j, hj, hy⟩ := mem_iUnion₂.mp hy
        have hne : p ≠ j := fun h => hp (h.symm ▸ hj)
        exact disjoint_left.mp (hDC hne) hyp hy
      rw [Finset.set_biUnion_insert, V.restrict_union hSep (hC p)
        (MeasurableSet.biUnion s.countable_toSet fun j _ => hC j), ih, Finset.sum_insert hp]
  rw [image_iUnion]
  simpa only [Finset.mem_univ, iUnion_true] using hSum Finset.univ

/-- Restricting an embedded arc to finitely many disjoint parameter
intervals gives an ambient mod-two chain bounded in mass by the variation
on the union of the interval traces. -/
theorem exists_torusArcGenerated_restrict_disjoint_cells
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    (s : Finset (I × I)) (hOrder : ∀ p ∈ s, p.1 < p.2)
    (hDis : (s : Set (I × I)).PairwiseDisjoint fun p => Ioo p.1 p.2) :
    let V := torusPathVectorMeasure x γ hx
    let S : Set (Torus basis) := γ '' (⋃ p ∈ s, Ioo p.1 p.2)
    ∃ W : torusArcGeneratedOneChains basis, W.val = V.restrict S ∧
      HasTorusAmbientMassBound (torusArcGeneratedInAmbientCompletion basis W) (V.variation.real S) := by
  classical
  intro V S
  let C (p : s) : Set (Torus basis) := γ '' Ioo p.val.1 p.val.2
  have hC (p : s) : MeasurableSet (C p) :=
    (γ.continuous.isClosedEmbedding hInj).measurableEmbedding.measurableSet_image' measurableSet_Ioo
  have hDC : Pairwise (Disjoint on C) := by
    intro p q hne
    exact (hDis p.property q.property (fun h => hne (Subtype.ext h))).image
      hInj.injOn (subset_univ _) (subset_univ _)
  have hSet : S = ⋃ p : s, C p := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨p, hp, hu⟩ := mem_iUnion₂.mp hu
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, u, hu, rfl⟩
    · rintro hy
      obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.mp hy
      exact ⟨u, mem_iUnion₂.mpr ⟨p.val, p.property, hu⟩, rfl⟩
  choose W hW hMass using fun p : s => exists_torusArcGenerated_restrict_image_Ioo x γ hx hγ hInj
    (hOrder p.val p.property)
  let B (p : s) := V.variation.real (C p)
  have hM : (∑ p : s, B p) = V.variation.real S := by
    let _ : IsFiniteMeasure V.variation := isFiniteMeasure_variation_torusPathVectorMeasure x γ hx hγ
    rw [hSet, measureReal_def, measure_iUnion hDC hC, tsum_fintype, ENNReal.toReal_sum]
    · rfl
    · exact fun p _ => measure_ne_top _ _
  refine ⟨∑ p, W p, ?_, ?_⟩
  · have hDis' : Pairwise (Disjoint on fun p : s => Ioo p.val.1 p.val.2) :=
      fun p q hne => hDis p.property q.property (fun h => hne (Subtype.ext h))
    have h := restrict_torusPathVectorMeasure_image_iUnion_Ioo_eq_sum x γ hx hInj
      (fun p : s => p.val.1) (fun p : s => p.val.2) hDis'
    simp only [image_iUnion] at h
    rw [hSet, h]
    exact map_sum (torusArcGeneratedOneChains basis).subtype W Finset.univ |>.trans (Finset.sum_congr rfl fun p _ => hW p)
  · let _ := torusAmbientPolyhedralFlatGroup basis
    let A := torusArcGeneratedInAmbientCompletion basis
    have hSum := (hasTorusAmbientMassBound_tsum (fun p => A (W p)) B hMass
      (fun _ => measureReal_nonneg) (hasSum_fintype B).summable).2.2
    rw [tsum_fintype, tsum_fintype, hM] at hSum
    change HasTorusAmbientMassBound (A (∑ p, W p)) _
    rw [map_sum A]
    exact hSum

end MinMax.FlatTorus
