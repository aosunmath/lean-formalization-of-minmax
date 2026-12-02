import MinMax.FlatTorus.TorusArcOrderedCarrierCover
import MinMax.FlatTorus.TorusBiLipschitzArcPatches
import MinMax.FlatTorus.TorusMeasurableArcChartIndependence

/-! # Independence of embedded arc charts on arbitrary overlaps -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem signedSlopePatch_strictMonoOn_or_strictAntiOn
    (f : ℝ → ℝ) (δ : ℝ) (i : SignedSlopePatchIndex) :
    StrictMonoOn f (signedSlopePatch f δ i) ∨ StrictAntiOn f (signedSlopePatch f δ i) := by
  cases hi : i.2.2.2
  · right
    intro u hu v hv huv
    have h := signedSlopePatch_order i hu hv huv
    rw [signedSlopeIncrement, hi] at h
    have hPos := mul_pos (signedSlopeConstant_pos i) (sub_pos.mpr huv)
    simpa using hPos.trans_le h
  · left
    intro u hu v hv huv
    have h := signedSlopePatch_order i hu hv huv
    rw [signedSlopeIncrement, hi] at h
    have hPos := mul_pos (signedSlopeConstant_pos i) (sub_pos.mpr huv)
    simpa using hPos.trans_le h

private theorem exists_compact_ordered_carriers_of_biLipschitz_overlap
    {a b c d : Torus basis} {γ : Path a b} {η : Path c d} {x : Plane}
    {hx : (x : Torus basis) = a} {K L : NNReal} (hγ : LipschitzWith K γ) (hη : LipschitzWith L η)
    (hγI : Injective γ)
    {S : Set (Torus basis)} (hS : IsCompact S) (hSγ : S ⊆ range γ) (hSη : S ⊆ range η)
    {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hLowerγ : ∀ u ∈ γ ⁻¹' S, ∀ v ∈ γ ⁻¹' S, m * dist u v ≤ dist (γ u) (γ v))
    (hLowerη : ∀ u ∈ η ⁻¹' S, ∀ v ∈ η ⁻¹' S, n * dist u v ≤ dist (η u) (η v)) :
    ∃ P : ℕ → Set (Torus basis), (∀ j, IsCompact (P j)) ∧
      (μH[1] : Measure (Torus basis)) (S \ ⋃ j, P j) = 0 ∧
      ∀ j, StrictMonoOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' P j) ∨
        StrictAntiOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' P j) := by
  let D := γ ⁻¹' S
  let φ := invFun (η : I → Torus basis) ∘ γ
  have hD : MeasurableSet D := hS.isClosed.measurableSet.preimage γ.continuous.measurable
  have hAgree (t : I) (ht : t ∈ D) : γ t = η (φ t) := (invFun_eq (hSη ht)).symm
  have hIm : φ '' D ⊆ η ⁻¹' S := by
    rintro _ ⟨t, ht, rfl⟩
    change η (φ t) ∈ S
    rwa [← hAgree t ht]
  obtain ⟨f, _, hf, hF, hDeriv⟩ := exists_real_extension_of_biLipschitz_torusArcTransition
    hγ hη hD hAgree hm hn hLowerγ (fun u hu v hv => hLowerη u (hIm hu) v (hIm hv))
  obtain ⟨e, he⟩ := exists_surjective_nat SignedSlopePatchIndex
  let Q (j : ℕ) := signedSlopePatch f 1 (e j)
  have hQ (j : ℕ) : IsCompact (Q j) := isCompact_signedSlopePatch hf.continuous 1 (e j)
  have hOrder (j : ℕ) : StrictMonoOn f (Q j) ∨ StrictAntiOn f (Q j) :=
    signedSlopePatch_strictMonoOn_or_strictAntiOn f 1 (e j)
  have hImg : MeasurableSet (Subtype.val '' D) := unitInterval.measurableEmbedding_coe.measurableSet_image' hD
  have hAE : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Subtype.val '' D), t ∈ ⋃ j, Q j := by
    filter_upwards [ae_restrict_mem hImg, hDeriv] with t ht hNZ
    have htI : t ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨u, _, rfl⟩ := ht
      exact u.property
    obtain ⟨i, hi⟩ := mem_signedSlopePatch_of_deriv_ne_zero zero_lt_one htI hNZ
    obtain ⟨j, hj⟩ := he i
    exact mem_iUnion.mpr ⟨j, by simpa only [Q, hj] using hi⟩
  have hNull := ae_iff.mp hAE
  change ((volume : Measure ℝ).restrict (Subtype.val '' D)) (⋃ j, Q j)ᶜ = 0 at hNull
  rw [Measure.restrict_apply (MeasurableSet.iUnion fun j => (hQ j).isClosed.measurableSet).compl] at hNull
  have hNull' : (volume : Measure ℝ) (Subtype.val '' D \ ⋃ j, Q j) = 0 := by
    simpa only [Set.sdiff_eq, inter_comm] using hNull
  obtain ⟨P, hP, _, hPnull, hPord⟩ := exists_compact_ordered_carriers_of_parameter_patches
    (η := η) (hx := hx) hγ hγI hS hSγ hF Q hQ hOrder hNull'
  exact ⟨P, hP, hPnull, hPord⟩

/-- The intersection of two embedded Lipschitz torus traces has a countable
cover by compact ordered chart patches, up to a length-null set. -/
theorem exists_compact_ordered_carriers_for_common_torus_arc_trace
    {a b c d : Torus basis} {γ : Path a b} {η : Path c d} {x y : Plane}
    {hx : (x : Torus basis) = a} {hy : (y : Torus basis) = c}
    {K L : NNReal} (hγ : LipschitzWith K γ) (hη : LipschitzWith L η) (hγI : Injective γ) (hηI : Injective η) :
    ∃ P : ℕ → Set (Torus basis), (∀ n, IsCompact (P n)) ∧
      (μH[1] : Measure (Torus basis)) ((range γ ∩ range η) \ ⋃ n, P n) = 0 ∧
      ∀ n, StrictMonoOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' P n) ∨
        StrictAntiOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' P n) := by
  obtain ⟨G, hG, hGcov, hGlo⟩ := exists_compact_biLipschitz_torusArc_patches x γ hx hγ hγI
  obtain ⟨E, hE, hEcov, hElo⟩ := exists_compact_biLipschitz_torusArc_patches y η hy hη hηI
  let A (i : ℕ) := γ '' G i
  let B (j : ℕ) := η '' E j
  apply exists_ordered_carrier_cover_of_refined_intersections A B
    (hausdorffMeasure_range_sdiff_iUnion_arcImages_eq_zero x γ hx hγ hγI G
      (fun i => (hG i).isClosed.measurableSet) hGcov)
    (hausdorffMeasure_range_sdiff_iUnion_arcImages_eq_zero y η hy hη hηI E
      (fun j => (hE j).isClosed.measurableSet) hEcov)
  intro i j
  have hA : IsCompact (A i) := (hG i).image γ.continuous
  have hB : IsCompact (B j) := (hE j).image η.continuous
  have hPreγ : γ ⁻¹' (A i ∩ B j) ⊆ G i := (preimage_mono inter_subset_left).trans_eq (preimage_image_eq _ hγI)
  have hPreη : η ⁻¹' (A i ∩ B j) ⊆ E j := (preimage_mono inter_subset_right).trans_eq (preimage_image_eq _ hηI)
  obtain ⟨m, hm, hLoγ⟩ := hGlo i
  obtain ⟨n, hn, hLoη⟩ := hElo j
  exact exists_compact_ordered_carriers_of_biLipschitz_overlap (hx := hx) hγ hη hγI (hA.inter_right hB.isClosed)
    (inter_subset_left.trans (image_subset_range _ _)) (inter_subset_right.trans (image_subset_range _ _)) hm hn
    (fun u hu v hv => hLoγ u (hPreγ hu) v (hPreγ hv))
    (fun u hu v hv => hLoη u (hPreη hu) v (hPreη hv))

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Any two embedded torus arcs give the same mod-two flat restriction
to a measurable subset of their common trace. -/
theorem HasTorusMeasurableArcRestriction.eq_of_common_trace_subset
    {a b c d : Torus basis} {γ : Path a b} {η : Path c d} {x y : Plane}
    {hx : (x : Torus basis) = a} {hy : (y : Torus basis) = c}
    {K L : NNReal} (hγ : LipschitzWith K γ) (hη : LipschitzWith L η) (hγI : Injective γ) (hηI : Injective η)
    {S : Set (Torus basis)} (hS : MeasurableSet S) (hSγ : S ⊆ range γ) (hSη : S ⊆ range η)
    {z w : TorusAmbientFlatChains basis}
    (hZ : HasTorusMeasurableArcRestriction x γ hx (γ ⁻¹' S) z)
    (hW : HasTorusMeasurableArcRestriction y η hy (η ⁻¹' S) w) : z = w := by
  obtain ⟨P, hP, hNull, hOrder⟩ := exists_compact_ordered_carriers_for_common_torus_arc_trace
    (hx := hx) (hy := hy) hγ hη hγI hηI
  have hNull' := measure_mono_null (sdiff_subset_sdiff_left (subset_inter hSγ hSη)) hNull
  exact hZ.eq_of_countable_ordered_carriers hγ hη hγI hηI hS hSγ hSη P
    (fun n => (hP n).isClosed.measurableSet) hNull' hOrder hW

end MinMax.FlatTorus
