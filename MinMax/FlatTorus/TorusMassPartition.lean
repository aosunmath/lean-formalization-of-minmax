import MinMax.FlatTorus.TorusMassAddGroup
import MinMax.FlatTorus.TorusPrefixRestrictionBounds
import MinMax.FlatTorus.TorusSmallSquareCover
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.Order.Disjointed

/-!
# Partitioning an oriented indicator into mass modifications

The classes of disjoint restrictions add to the original class. The
oriented restrictions themselves depend continuously on the filling in `L¹`.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Measurable sets which agree almost everywhere give identical restrictions. -/
theorem torusRestrictedFilling_congr_ae (u : IndicatorFilling (latticeArea basis))
    {S T : Set (Torus basis)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hST : S =ᵐ[latticeArea basis] T) :
    torusRestrictedFilling u S hS = torusRestrictedFilling u T hT := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ae_densitySplice_zero_eq_indicator S hS u.val,
    ae_densitySplice_zero_eq_indicator T hT u.val, hST] with x hx hy h
  change (densitySplice S hS 0 u.val) x = (densitySplice T hT 0 u.val) x
  rw [hx, hy]
  have hMem : x ∈ S ↔ x ∈ T := Iff.of_eq h
  by_cases hxS : x ∈ S
  · rw [indicator_of_mem hxS, indicator_of_mem (hMem.mp hxS)]
  · rw [indicator_of_notMem hxS, indicator_of_notMem (fun hxT => hxS (hMem.mpr hxT))]

theorem HasTorusIndicatorRestrictionBound.congr_ae
    {S T : Set (Torus basis)} {hS : MeasurableSet S} {hT : MeasurableSet T}
    (hST : S =ᵐ[latticeArea basis] T) (h : HasTorusIndicatorRestrictionBound S hS) :
    HasTorusIndicatorRestrictionBound T hT := by
  obtain ⟨A, B, hA, hB, hCut⟩ := h
  exact ⟨A, B, hA, hB, fun u => torusRestrictedFilling_congr_ae u.val hS hT hST ▸ hCut u⟩

/-- A measurable restriction is nonexpanding in the oriented filling norm. -/
theorem lipschitzWith_torusRestrictedFilling (S : Set (Torus basis)) (hS : MeasurableSet S) :
    LipschitzWith 1 (fun u => torusRestrictedFilling u S hS) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  change ‖densitySplice S hS 0 u.val - densitySplice S hS 0 v.val‖ ≤ ‖u.val - v.val‖
  rw [densitySplice_sub_densitySplice, sub_self]
  simpa only [sub_zero] using norm_densitySplice_sub_left_le S hS 0 (u.val - v.val)

private theorem torusFillingSymmetricDifference_restrictions_of_disjoint
    (u : IndicatorFilling (latticeArea basis)) (S T : Set (Torus basis))
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hDisjoint : Disjoint S T) :
    torusFillingSymmetricDifference (torusRestrictedFilling u S hS) (torusRestrictedFilling u T hT) =
      torusRestrictedFilling u (S ∪ T) (hS.union hT) := by
  let s := torusRestrictedFilling u S hS
  let t := torusRestrictedFilling u T hT
  apply Subtype.ext
  change densityParity (s.val - t.val) = densitySplice (S ∪ T) (hS.union hT) 0 u.val
  apply Lp.ext
  filter_upwards [ae_densityParity_sub_eq_abs_sub t.val s.val t.property s.property,
    ae_densitySplice_zero_eq_indicator S hS u.val, ae_densitySplice_zero_eq_indicator T hT u.val,
    ae_densitySplice_zero_eq_indicator (S ∪ T) (hS.union hT) u.val, u.property] with x hP hS' hT' hU h01
  have hNonneg : 0 ≤ u.val x := by rcases h01 with h | h <;> norm_num [h]
  rw [hP, hU, show s.val x = _ from hS', show t.val x = _ from hT']
  by_cases hs : x ∈ S
  · have ht : x ∉ T := fun ht => disjoint_left.mp hDisjoint hs ht
    rw [indicator_of_mem hs, indicator_of_notMem ht, indicator_of_mem (show x ∈ S ∪ T from Or.inl hs),
      sub_zero, abs_of_nonneg hNonneg]
  · by_cases ht : x ∈ T
    · rw [indicator_of_notMem hs, indicator_of_mem ht,
        indicator_of_mem (show x ∈ S ∪ T from Or.inr ht), zero_sub, abs_neg, abs_of_nonneg hNonneg]
    · rw [indicator_of_notMem hs, indicator_of_notMem ht,
        indicator_of_notMem (show x ∉ S ∪ T from fun h => h.elim hs ht), sub_self, abs_zero]

/-- The sum of the classes of disjoint restrictions is the class of the
restriction to their union. -/
theorem sum_torusRestrictedClasses_value_of_disjoint {J : Type*}
    (s : Finset J) (A : J → Set (Torus basis)) (hA : ∀ j, MeasurableSet (A j))
    (hDisjoint : (s : Set J).PairwiseDisjoint A)
    (u : IndicatorFilling (latticeArea basis)) (d : J → FinitePerimeterIndicatorClass basis)
    (hd : ∀ j ∈ s, (d j).val = IndicatorFilling.project (latticeArea basis) (torusRestrictedFilling u (A j) (hA j))) :
    (∑ j ∈ s, d j).val = IndicatorFilling.project (latticeArea basis)
      (torusRestrictedFilling u (⋃ j ∈ s, A j) (MeasurableSet.biUnion s.countable_toSet (fun j _ => hA j))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      apply congrArg (IndicatorFilling.project (latticeArea basis))
      apply Subtype.ext
      change (0 : Lp ℝ 1 (latticeArea basis)) = densitySplice (⋃ j ∈ (∅ : Finset J), A j)
        (MeasurableSet.biUnion Finset.empty.countable_toSet (fun j _ => hA j)) 0 u.val
      symm
      have hEmpty : (⋃ j ∈ (∅ : Finset J), A j) = ∅ := by simp
      rw [densitySplice_congr_set hEmpty _ MeasurableSet.empty, densitySplice_empty]
  | @insert j s hj ih =>
      let T := ⋃ k ∈ s, A k
      have hT : MeasurableSet T := MeasurableSet.biUnion s.countable_toSet (fun k _ => hA k)
      have hDisjoint' : (s : Set J).PairwiseDisjoint A := by
        intro i hi k hk hne
        exact hDisjoint (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hk) hne
      have hHead := hd j (Finset.mem_insert_self j s)
      have hTail := ih hDisjoint' (fun k hk => hd k (Finset.mem_insert_of_mem hk))
      let a := torusRestrictedFilling u (A j) (hA j)
      let b := torusRestrictedFilling u T hT
      let a' : FinitePerimeterFilling basis := ⟨a, by
        have h := (d j).property
        rwa [hHead, torusIndicatorClassPerimeter_project] at h⟩
      let b' : FinitePerimeterFilling basis := ⟨b, by
        have h := (∑ k ∈ s, d k).property
        rwa [hTail, torusIndicatorClassPerimeter_project] at h⟩
      have ha : d j = finitePerimeterIndicatorClass a' := FinitePerimeterIndicatorClass.ext hHead
      have hb : (∑ k ∈ s, d k) = finitePerimeterIndicatorClass b' := FinitePerimeterIndicatorClass.ext hTail
      have hSep : Disjoint (A j) T := by
        apply disjoint_left.mpr
        intro x hx ht
        obtain ⟨k, h⟩ := mem_iUnion.mp ht
        obtain ⟨hk, hxk⟩ := mem_iUnion.mp h
        have hne : j ≠ k := fun he => hj (he ▸ hk)
        exact disjoint_left.mp (hDisjoint (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hk) hne) hx hxk
      rw [Finset.sum_insert hj, ha, hb]
      change (torusMassSymmetricDifference (finitePerimeterIndicatorClass a') (finitePerimeterIndicatorClass b')).val = _
      rw [torusMassSymmetricDifference_project]
      apply congrArg (IndicatorFilling.project (latticeArea basis))
      change torusFillingSymmetricDifference a b = _
      rw [torusFillingSymmetricDifference_restrictions_of_disjoint u (A j) T (hA j) hT hSep]
      apply Subtype.ext
      exact densitySplice_congr_set (Finset.set_biUnion_insert _ _ _).symm ((hA j).union hT)
        (MeasurableSet.biUnion (insert j s).countable_toSet (fun k _ => hA k)) 0 u.val

/-- The sum formula for restrictions also holds for almost-everywhere
disjoint patches. -/
theorem sum_torusRestrictedClasses_value_of_ae_disjoint {J : Type*} [Fintype J]
    (A : J → Set (Torus basis)) (hA : ∀ j, MeasurableSet (A j))
    (hDisjoint : Pairwise (fun i j => AEDisjoint (latticeArea basis) (A i) (A j)))
    (u : IndicatorFilling (latticeArea basis)) (d : J → FinitePerimeterIndicatorClass basis)
    (hd : ∀ j, (d j).val = IndicatorFilling.project (latticeArea basis) (torusRestrictedFilling u (A j) (hA j))) :
    (∑ j, d j).val = IndicatorFilling.project (latticeArea basis)
      (torusRestrictedFilling u (⋃ j, A j) (MeasurableSet.iUnion hA)) := by
  classical
  obtain ⟨N, hN, hNull, hPair⟩ := exists_null_pairwise_disjoint_sdiff hDisjoint
  let D (j : J) := A j \ N j
  have hD (j : J) : MeasurableSet (D j) := (hA j).diff (hN j)
  have hAe (j : J) : D j =ᵐ[latticeArea basis] A j := sdiff_null_ae_eq_self (hNull j)
  have hDisjoint' : ((Finset.univ : Finset J) : Set J).PairwiseDisjoint D :=
    fun i _ j _ hij => hPair hij
  have hd' (j : J) (_ : j ∈ (Finset.univ : Finset J)) :
      (d j).val = IndicatorFilling.project (latticeArea basis) (torusRestrictedFilling u (D j) (hD j)) := by
    rw [torusRestrictedFilling_congr_ae u (hD j) (hA j) (hAe j)]
    exact hd j
  rw [sum_torusRestrictedClasses_value_of_disjoint Finset.univ D hD hDisjoint' u d hd']
  apply congrArg (IndicatorFilling.project (latticeArea basis))
  apply torusRestrictedFilling_congr_ae
  have h := ae_eq_set_biUnion (Finset.univ : Finset J).countable_toSet (fun j _ => hAe j)
  simpa only [Finset.mem_coe, Finset.mem_univ, iUnion_true] using h

/-- Bounded restrictions to projected squares of side `r` give a finite
partition by bounded cuts, each contained in one such square. -/
theorem exists_torusSmallSquare_partition_of_bounds {r : ℝ} (hr : 0 < r)
    (hSquare : ∀ o : Plane, HasTorusIndicatorRestrictionBound
      ((fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o r)
      (measurableSet_image_torusProjection (measurableSet_planarDyadicSquare _ _))) :
    ∃ N > 0, ∃ (o : Fin N → Plane) (A : Fin N → Set (Torus basis)) (hA : ∀ i, MeasurableSet (A i)),
      (∀ i, A i ⊆ (fun p : Plane => (p : Torus basis)) '' planarDyadicSquare (o i) r ∧
        HasTorusIndicatorRestrictionBound (A i) (hA i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (⋃ i, A i) = univ := by
  classical
  obtain ⟨s, hs⟩ := exists_finite_torusDyadicSquare_cover basis hr
  let π (p : Plane) := (p : Torus basis)
  have hs₀ : 0 < s.card := by
    have h : (0 : Torus basis) ∈ ⋃ o ∈ s, π '' planarDyadicSquare o r := by rw [hs]; exact mem_univ _
    obtain ⟨o, ho⟩ := mem_iUnion.mp h
    obtain ⟨hs', _⟩ := mem_iUnion.mp ho
    exact Finset.card_pos.mpr ⟨o, hs'⟩
  let d := s.equivFin.symm
  let o (i : Fin s.card) : Plane := (d i).val
  let S (i : Fin s.card) := π '' planarDyadicSquare (o i) r
  let A := disjointed S
  have hS (i : Fin s.card) : MeasurableSet (S i) :=
    measurableSet_image_torusProjection (measurableSet_planarDyadicSquare _ _)
  have hEq (i : Fin s.card) : A i = S i \ (⋃ j ∈ Finset.Iio i, S j) := by
    change disjointed S i = _
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
  have hA (i : Fin s.card) : MeasurableSet (A i) := by
    rw [hEq i]
    exact (hS i).diff (MeasurableSet.biUnion (Finset.Iio i).countable_toSet (fun j _ => hS j))
  refine ⟨s.card, hs₀, o, A, hA, fun i => ⟨disjointed_subset S i, ?_⟩, disjoint_disjointed S, ?_⟩
  · have hPrev := HasTorusIndicatorRestrictionBound.biUnion_finset (Finset.Iio i) S hS
      (fun j _ => hSquare (o j))
    exact ((hSquare (o i)).diff hPrev).congr (hEq i).symm
  · change (⋃ i, disjointed S i) = univ
    rw [iUnion_disjointed, ← hs]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨o i, mem_iUnion.mpr ⟨(d i).property, hi⟩⟩
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      obtain ⟨hps, hMem⟩ := mem_iUnion.mp hp
      obtain ⟨i, hi⟩ := d.surjective ⟨p, hps⟩
      refine mem_iUnion.mpr ⟨i, ?_⟩
      exact Eq.mpr (congrArg (fun z : ↥s => x ∈ π '' planarDyadicSquare z.val r) hi) hMem

end MinMax.FlatTorus
