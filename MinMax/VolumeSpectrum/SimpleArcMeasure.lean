import MinMax.VolumeSpectrum.LipschitzArcLength
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Hausdorff length of a simple arc

Cumulative variation gives a parametrization with Lipschitz constant one.
For the reverse inequality, each subarc has Hausdorff length at least
its chord length, and injectivity lets us add these bounds along a partition.
-/

namespace MinMax

open Function MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {f : ℝ → X} {a b : ℝ}

/-- The image of a Lipschitz path has Hausdorff length at most its variation. -/
theorem hausdorffMeasure_image_Icc_le_eVariationOn {K : ℝ≥0}
    (hf : LipschitzWith K f) (hab : a ≤ b) : μH[1] (f '' Icc a b) ≤ eVariationOn f (Icc a b) := by
  let V := variationOnFromTo f univ a
  let R := V '' Icc a b
  let q := invFunOn V (Icc a b)
  have hV : Monotone V := monotoneOn_univ.mp
    (variationOnFromTo.monotoneOn (hf.locallyBoundedVariationOn univ) (mem_univ a))
  have hq (r : ℝ) (hr : r ∈ R) : q r ∈ Icc a b ∧ V (q r) = r := by
    obtain ⟨x, hx, rfl⟩ := hr
    exact ⟨invFunOn_apply_mem hx, invFunOn_apply_eq hx⟩
  have hdist (x y : ℝ) : dist (f x) (f y) ≤ dist (V x) (V y) := by
    have h (u v : ℝ) (huv : u ≤ v) : dist (f u) (f v) ≤ dist (V u) (V v) := by
      rw [dist_comm (V u), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hV huv))]
      exact dist_le_cumulativeVariation_diff hf a huv
    rcases le_total x y with hxy | hyx
    · exact h x y hxy
    · simpa only [dist_comm] using h y x hyx
  have hLip : LipschitzOnWith 1 (f ∘ q) R := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Function.comp_apply, NNReal.coe_one, one_mul, (hq x hx).2, (hq y hy).2] using hdist (q x) (q y)
  have himg : (f ∘ q) '' R = f '' Icc a b := by
    apply le_antisymm
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨q r, (hq r hr).1, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨V x, mem_image_of_mem V hx, ?_⟩
      apply dist_eq_zero.mp
      have hv := hdist (q (V x)) x
      have he : V (q (V x)) = V x := (hq (V x) (mem_image_of_mem V hx)).2
      rw [he, dist_self] at hv
      exact le_antisymm hv dist_nonneg
  have hVa : V a = 0 := variationOnFromTo.self f univ a
  have hVb : V b = (eVariationOn f (Icc a b)).toReal := by
    simp only [V, variationOnFromTo.eq_of_le f univ hab, univ_inter]
  have hR : R ⊆ Icc 0 (eVariationOn f (Icc a b)).toReal := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hVa ▸ hV hx.1, hVb ▸ hV hx.2⟩
  have hfinit : eVariationOn f (Icc a b) ≠ ∞ :=
    ((eVariationOn_Icc_le_of_lipschitz hf a b).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))).ne
  calc
    μH[1] (f '' Icc a b) ≤ μH[1] R := by
      simpa only [himg, ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
        hLip.hausdorffMeasure_image_le (d := 1) zero_le_one
    _ ≤ μH[1] (Icc 0 (eVariationOn f (Icc a b)).toReal) := measure_mono hR
    _ = eVariationOn f (Icc a b) := by
      rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_toReal hfinit]

private theorem edist_le_hausdorffMeasure_image_Icc (hf : Continuous f) (hab : a ≤ b) :
    edist (f a) (f b) ≤ μH[1] (f '' Icc a b) := by
  let q (x : X) := dist x (f a)
  have hq : LipschitzWith 1 q := LipschitzWith.dist_left (f a)
  have hi : Icc 0 (dist (f b) (f a)) ⊆ q '' (f '' Icc a b) := by
    have h := (isPreconnected_Icc.image f hf.continuousOn).intermediate_value
      (mem_image_of_mem f (left_mem_Icc.mpr hab)) (mem_image_of_mem f (right_mem_Icc.mpr hab))
      hq.continuous.continuousOn
    simpa only [q, dist_self] using h
  calc
    edist (f a) (f b) = μH[1] (Icc 0 (dist (f b) (f a))) := by
      rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, edist_dist, dist_comm]
    _ ≤ μH[1] (q '' (f '' Icc a b)) := measure_mono hi
    _ ≤ μH[1] (f '' Icc a b) := by
      simpa only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
        hq.hausdorffMeasure_image_le (d := 1) zero_le_one (f '' Icc a b)

/-- A continuous injective arc has variation at most its Hausdorff length. -/
theorem eVariationOn_le_hausdorffMeasure_image_Icc_of_injOn (hf : Continuous f)
    (hinj : InjOn f (Ioo a b)) : eVariationOn f (Icc a b) ≤ μH[1] (f '' Icc a b) := by
  classical
  let : NullSingletonClass (μH[1] : Measure X) := Measure.nullSingletonClass_hausdorff X zero_lt_one
  apply iSup_le
  rintro ⟨n, ⟨t, hmono, ht⟩⟩
  let E (i : ℕ) : Set X := {f (t i)} ∪ ({f a} ∪ {f b})
  let S (i : ℕ) := (f '' Icc (t i) (t (i + 1))) \ E i
  have hsub (i : ℕ) : Icc (t i) (t (i + 1)) ⊆ Icc a b := Icc_subset_Icc (ht i).1 (ht (i + 1)).2
  have hparam (i : ℕ) {x : ℝ} (hx : x ∈ Icc (t i) (t (i + 1))) (he : f x ∉ E i) :
      x ∈ Ioc (t i) (t (i + 1)) ∧ x ∈ Ioo a b := by
    simp only [E, mem_union, mem_singleton_iff, not_or] at he
    have hxab := hsub i hx
    exact ⟨⟨lt_of_le_of_ne hx.1 (fun h => he.1 (congrArg f h.symm)), hx.2⟩,
      lt_of_le_of_ne hxab.1 (fun h => he.2.1 (congrArg f h.symm)),
      lt_of_le_of_ne hxab.2 (fun h => he.2.2 (congrArg f h))⟩
  have hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨⟨x, hx, rfl⟩, hxi⟩ ⟨⟨y, hy, hxy⟩, hyj⟩
    obtain ⟨hx', hx0⟩ := hparam i hx hxi
    obtain ⟨hy', hy0⟩ := hparam j hy (by simpa only [hxy] using hyj)
    have he := hinj hx0 hy0 hxy.symm
    subst y
    rcases lt_or_gt_of_ne hij with h | h
    · exact (not_lt_of_ge (hx'.2.trans (hmono h))) hy'.1
    · exact (not_lt_of_ge (hy'.2.trans (hmono h))) hx'.1
  have hm (i : ℕ) : MeasurableSet (S i) :=
    (isCompact_Icc.image hf).isClosed.measurableSet.diff
      ((measurableSet_singleton _).union ((measurableSet_singleton _).union (measurableSet_singleton _)))
  have hz (i : ℕ) : μH[1] (E i) = 0 :=
    measure_union_null (measure_singleton _) (measure_union_null (measure_singleton _) (measure_singleton _))
  calc
    _ ≤ ∑ i ∈ Finset.range n, μH[1] (S i) := by
      apply Finset.sum_le_sum
      intro i _
      change edist (f (t (i + 1))) (f (t i)) ≤ μH[1] ((f '' Icc (t i) (t (i + 1))) \ E i)
      rw [measure_sdiff_null (hz i), edist_comm]
      exact edist_le_hausdorffMeasure_image_Icc hf (hmono (Nat.le_succ _))
    _ = μH[1] (⋃ i ∈ Finset.range n, S i) := (measure_biUnion_finset hd (fun i _ => hm i)).symm
    _ ≤ μH[1] (f '' Icc a b) := by
      apply measure_mono
      exact iUnion₂_subset fun i _ => sdiff_subset.trans (image_mono (hsub i))

/-- Hausdorff length of an injective Lipschitz arc equals its variation. -/
theorem hausdorffMeasure_image_Icc_eq_eVariationOn_of_injOn {K : ℝ≥0}
    (hf : LipschitzWith K f) (hab : a ≤ b) (hinj : InjOn f (Ioo a b)) :
    μH[1] (f '' Icc a b) = eVariationOn f (Icc a b) :=
  le_antisymm (hausdorffMeasure_image_Icc_le_eVariationOn hf hab)
    (eVariationOn_le_hausdorffMeasure_image_Icc_of_injOn hf.continuous hinj)

private theorem measure_image_eq_of_Ioo_subset_Icc {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [NullSingletonClass μ] (g : ℝ → Y) {u v : ℝ} {s : Set ℝ}
    (hlo : Ioo u v ⊆ s) (hhi : s ⊆ Icc u v) : μ (g '' s) = μ (g '' Icc u v) := by
  apply le_antisymm (measure_mono (image_mono hhi))
  rw [← measure_sdiff_null (measure_union_null (μ := μ) (measure_singleton (g u)) (measure_singleton (g v)) :
    μ ({g u} ∪ {g v}) = 0)]
  apply measure_mono
  rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
  simp only [mem_union, mem_singleton_iff, not_or] at hx'
  exact ⟨x, hlo ⟨lt_of_le_of_ne hx.1 (fun h => hx'.1 (congrArg g h.symm)),
    lt_of_le_of_ne hx.2 (fun h => hx'.2 (congrArg g h))⟩, rfl⟩

/-- If a real parameter measure gives the length of every closed
subinterval, its pushforward along a simple Lipschitz arc is length measure
on the arc. The parameter measure and Hausdorff measure ignore endpoints. -/
theorem map_restrict_eq_hausdorffMeasure_of_subinterval_length {K : ℝ≥0}
    [MeasurableSpace.CountablySeparated X] {μ : Measure ℝ} [NullSingletonClass μ]
    (hf : LipschitzWith K f) (hab : a ≤ b) (hinj : InjOn f (Ioo a b))
    (hlength : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → μ (Icc u v) = eVariationOn f (Icc u v)) :
    (μ.restrict (Ioo a b)).map f = (μH[1] : Measure X).restrict (f '' Icc a b) := by
  let D := Ioo a b
  let : StandardBorelSpace D := (measurableSet_Ioo : MeasurableSet D).standardBorel
  let : NullSingletonClass (μH[1] : Measure X) := Measure.nullSingletonClass_hausdorff X zero_lt_one
  let c : D → ℝ := Subtype.val
  have hc : Measurable c := measurable_subtype_coe
  have hh : MeasurableEmbedding (f ∘ c) := (hf.continuous.measurable.comp hc).measurableEmbedding
    (fun x y hxy => Subtype.ext (hinj x.property y.property hxy))
  let ν := (Measure.comap (f ∘ c) (μH[1] : Measure X)).map c
  have hν (u v : ℝ) : ν (Ioc u v) = μH[1] (f '' (Ioc u v ∩ D)) := by
    rw [Measure.map_apply hc measurableSet_Ioc, hh.comap_apply]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, ⟨hx, x.property⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.2⟩, hx.1, rfl⟩
  have hne : μ (Icc a b) ≠ ∞ := by
    rw [hlength a b le_rfl hab le_rfl]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (eVariationOn_Icc_le_of_lipschitz hf a b)
  have heq : μ.restrict D = ν := by
    apply Measure.ext_of_Ioc'
    · intro u v _
      rw [Measure.restrict_apply measurableSet_Ioc]
      exact ne_top_of_le_ne_top hne (measure_mono (inter_subset_right.trans Ioo_subset_Icc_self))
    intro u v _
    rw [Measure.restrict_apply measurableSet_Ioc, hν]
    let l := max u a
    let r := min v b
    have hlo : Ioo l r ⊆ Ioc u v ∩ D := fun _ hx =>
      ⟨⟨(le_max_left u a).trans_lt hx.1, (hx.2.trans_le (min_le_left v b)).le⟩,
        (le_max_right u a).trans_lt hx.1, hx.2.trans_le (min_le_right v b)⟩
    have hhi : Ioc u v ∩ D ⊆ Icc l r := fun _ hx =>
      ⟨max_le hx.1.1.le hx.2.1.le, le_min hx.1.2 hx.2.2.le⟩
    by_cases hlr : l ≤ r
    · have hl : a ≤ l := le_max_right u a
      have hr : r ≤ b := min_le_right v b
      have hsimple : InjOn f (Ioo l r) := hinj.mono (hlo.trans inter_subset_right)
      simpa only [image_id] using calc
        μ (id '' (Ioc u v ∩ D)) = μ (id '' Icc l r) := measure_image_eq_of_Ioo_subset_Icc id hlo hhi
        _ = eVariationOn f (Icc l r) := by rw [image_id, hlength l r hl hlr hr]
        _ = μH[1] (f '' Icc l r) := (hausdorffMeasure_image_Icc_eq_eVariationOn_of_injOn hf hlr hsimple).symm
        _ = μH[1] (f '' (Ioc u v ∩ D)) := (measure_image_eq_of_Ioo_subset_Icc f hlo hhi).symm
    · have he : Ioc u v ∩ D = ∅ := eq_empty_of_subset_empty (by rwa [Icc_eq_empty_of_lt (lt_of_not_ge hlr)] at hhi)
      simp only [he, image_empty, measure_empty]
  have hrange : range (f ∘ c) = f '' D := by
    rw [range_comp]
    congr 1
    exact Subtype.range_coe
  rw [heq]
  change ((Measure.comap (f ∘ c) (μH[1] : Measure X)).map c).map f = _
  rw [Measure.map_map hf.continuous.measurable hc, hh.map_comap, hrange]
  apply Measure.restrict_congr_set
  have hEq : f '' Icc a b = (f '' Ioo a b) ∪ ({f a} ∪ {f b}) := by
    rw [← image_singleton (f := f) (a := a), ← image_singleton (f := f) (a := b),
      ← image_union, ← image_union]
    congr 1
    ext x
    simp only [mem_union, mem_Ioo, mem_Icc, mem_singleton_iff]
    constructor
    · intro hx
      rcases eq_or_lt_of_le hx.1 with rfl | hax
      · exact Or.inr (Or.inl rfl)
      rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact Or.inr (Or.inr rfl)
      exact Or.inl ⟨hax, hxb⟩
    · rintro (hx | rfl | rfl)
      · exact ⟨hx.1.le, hx.2.le⟩
      · exact ⟨le_rfl, hab⟩
      · exact ⟨hab, le_rfl⟩
  have hnull : ({f a} ∪ {f b}) =ᵐ[(μH[1] : Measure X)] (∅ : Set X) :=
    ae_eq_empty.mpr (measure_union_null (measure_singleton _) (measure_singleton _))
  rw [hEq]
  simpa only [union_empty] using (ae_eq_set_union .rfl hnull).symm

end MinMax
