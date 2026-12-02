import MinMax.FlatTorus.TorusCompactArcRestriction
import MinMax.FlatTorus.TorusMeasurableArcRestrictionSum

/-! # Independence of ordered embedded charts on measurable arc carriers -/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set unitInterval
open scoped ENNReal symmDiff

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Measurable restrictions on a shared trace agree whenever the transition
preserves or reverses order on the selected carrier. -/
theorem HasTorusMeasurableArcRestriction.eq_of_measurable_ordered_carrier
    {a b c d : Torus basis} {γ : Path a b} {η : Path c d} {x y : Plane}
    {hx : (x : Torus basis) = a} {hy : (y : Torus basis) = c}
    {K L : NNReal} (hγ : LipschitzWith K γ) (hη : LipschitzWith L η)
    (hγI : Injective γ) (hηI : Injective η)
    {S : Set (Torus basis)} (hS : MeasurableSet S) (hSγ : S ⊆ range γ) (hSη : S ⊆ range η)
    (hOrder : StrictMonoOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' S) ∨
      StrictAntiOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' S))
    {z w : TorusAmbientFlatChains basis}
    (hZ : HasTorusMeasurableArcRestriction x γ hx (γ ⁻¹' S) z)
    (hW : HasTorusMeasurableArcRestriction y η hy (η ⁻¹' S) w) : z = w := by
  let μ := (μH[1] : Measure (Torus basis)).restrict (range γ)
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ]
    rw [← variation_torusPathVectorMeasure_eq_hausdorffMeasure x γ hx hγ hγI.injOn]
    exact isFiniteMeasure_variation_torusPathVectorMeasure x γ hx hγ
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨C, hCS, hC, hSmall⟩ := hS.exists_isCompact_sdiff_lt (μ := μ)
    (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have hCm := hC.isClosed.measurableSet
  have hDiff : S \ C ⊆ range γ := sdiff_subset.trans hSγ
  change ((μH[1] : Measure (Torus basis)).restrict (range γ)) (S \ C) < _ at hSmall
  rw [Measure.restrict_apply (hS.diff hCm), inter_eq_left.mpr hDiff] at hSmall
  have hErr := ENNReal.toReal_lt_of_lt_ofReal hSmall
  obtain ⟨u, hu, _⟩ := existsUnique_torusMeasurableArcRestriction x γ hx hγ hγI
    (hCm.preimage γ.continuous.measurable)
  obtain ⟨v, hv, _⟩ := existsUnique_torusMeasurableArcRestriction y η hy hη hηI
    (hCm.preimage η.continuous.measurable)
  have hCOrder := hOrder.imp (fun h => h.mono (preimage_mono hCS)) (fun h => h.mono (preimage_mono hCS))
  have hUV := hu.eq_of_compact_common_carrier hγ hη hγI hηI hC
    (hCS.trans hSγ) (hCS.trans hSη) hCOrder hv
  have hZnear := dist_torusMeasurableArcRestrictions_le hγ hγI hZ hu
  have hWnear := dist_torusMeasurableArcRestrictions_le hη hηI hW hv
  rw [symmDiff_of_ge (preimage_mono hCS), ← preimage_sdiff, measureReal_def,
    torusArcParameterVariation_preimage_eq_hausdorff x γ hx hγ hγI (hS.diff hCm) hDiff] at hZnear
  rw [symmDiff_of_ge (preimage_mono hCS), ← preimage_sdiff, measureReal_def,
    torusArcParameterVariation_preimage_eq_hausdorff y η hy hη hηI (hS.diff hCm) (sdiff_subset.trans hSη)] at hWnear
  have hTri := dist_triangle z u w
  rw [hUV, dist_comm v w] at hTri
  rw [hUV] at hZnear
  linarith only [hTri, hZnear, hWnear, hErr]

/-- Any two embedded Lipschitz parametrizations of the same trace give the
same mod-two restriction to each measurable portion of that trace. -/
theorem HasTorusMeasurableArcRestriction.eq_of_same_trace
    {a b c d : Torus basis} {γ : Path a b} {η : Path c d} {x y : Plane}
    {hx : (x : Torus basis) = a} {hy : (y : Torus basis) = c}
    {K L : NNReal} (hγ : LipschitzWith K γ) (hη : LipschitzWith L η)
    (hγI : Injective γ) (hηI : Injective η) (hRange : range γ = range η)
    {S : Set (Torus basis)} (hS : MeasurableSet S) (hSub : S ⊆ range γ)
    {z w : TorusAmbientFlatChains basis}
    (hZ : HasTorusMeasurableArcRestriction x γ hx (γ ⁻¹' S) z)
    (hW : HasTorusMeasurableArcRestriction y η hy (η ⁻¹' S) w) : z = w :=
  hZ.eq_of_measurable_ordered_carrier hγ hη hγI hηI hS hSub (hRange ▸ hSub)
    ((strictMono_or_strictAnti_invFun_comp_torusArc_of_range_eq γ η hγI hηI hRange).imp
      (fun h => h.strictMonoOn _) (fun h => h.strictAntiOn _)) hW

/-- A countable cover by measurable ordered patches suffices for agreement
of two restrictions, provided the uncovered portion has length zero. -/
theorem HasTorusMeasurableArcRestriction.eq_of_countable_ordered_carriers
    {a b c d : Torus basis} {γ : Path a b} {η : Path c d} {x y : Plane}
    {hx : (x : Torus basis) = a} {hy : (y : Torus basis) = c}
    {K L : NNReal} (hγ : LipschitzWith K γ) (hη : LipschitzWith L η)
    (hγI : Injective γ) (hηI : Injective η)
    {S : Set (Torus basis)} (hS : MeasurableSet S) (hSγ : S ⊆ range γ) (hSη : S ⊆ range η)
    (P : ℕ → Set (Torus basis)) (hP : ∀ n, MeasurableSet (P n))
    (hNull : (μH[1] : Measure (Torus basis)) (S \ (⋃ n, P n)) = 0)
    (hOrder : ∀ n, StrictMonoOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' P n) ∨
      StrictAntiOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' P n))
    {z w : TorusAmbientFlatChains basis}
    (hZ : HasTorusMeasurableArcRestriction x γ hx (γ ⁻¹' S) z)
    (hW : HasTorusMeasurableArcRestriction y η hy (η ⁻¹' S) w) : z = w := by
  let A (n : ℕ) := disjointed (fun n => S ∩ P n) n
  let U := ⋃ n, A n
  have hAm (n : ℕ) : MeasurableSet (A n) := MeasurableSet.disjointed (fun n => hS.inter (hP n)) n
  have hDis : Pairwise (Disjoint on A) := disjoint_disjointed _
  have hSub (n : ℕ) : A n ⊆ S ∩ P n := disjointed_subset _ _
  have hU : U = S ∩ ⋃ n, P n := by
    change (⋃ n, disjointed (fun n => S ∩ P n) n) = _
    rw [iUnion_disjointed, inter_iUnion]
  have hUm : MeasurableSet U := MeasurableSet.iUnion hAm
  have hUS : U ⊆ S := hU ▸ inter_subset_left
  have hMiss : (μH[1] : Measure (Torus basis)) (S \ U) = 0 := by
    convert hNull using 2
    rw [hU]
    ext t
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  choose u hu _ using fun n => existsUnique_torusMeasurableArcRestriction x γ hx hγ hγI
    ((hAm n).preimage γ.continuous.measurable)
  choose v hv _ using fun n => existsUnique_torusMeasurableArcRestriction y η hy hη hηI
    ((hAm n).preimage η.continuous.measurable)
  have hEq (n : ℕ) : u n = v n := (hu n).eq_of_measurable_ordered_carrier hγ hη hγI hηI (hAm n)
    ((hSub n).trans (inter_subset_left.trans hSγ)) ((hSub n).trans (inter_subset_left.trans hSη))
    ((hOrder n).imp (fun h => h.mono (preimage_mono ((hSub n).trans inter_subset_right)))
      (fun h => h.mono (preimage_mono ((hSub n).trans inter_subset_right)))) (hv n)
  obtain ⟨zU, hzU, _⟩ := existsUnique_torusMeasurableArcRestriction x γ hx hγ hγI
    (hUm.preimage γ.continuous.measurable)
  obtain ⟨wU, hwU, _⟩ := existsUnique_torusMeasurableArcRestriction y η hy hη hηI
    (hUm.preimage η.continuous.measurable)
  have hγSum := HasTorusMeasurableArcRestriction.hasSum_of_disjoint hγ hγI (fun n => γ ⁻¹' A n)
    (fun n => (hAm n).preimage γ.continuous.measurable)
    (fun _ _ hne => (hDis hne).preimage γ) u hu (by rw [← preimage_iUnion]; exact hzU)
  have hηSum := HasTorusMeasurableArcRestriction.hasSum_of_disjoint hη hηI (fun n => η ⁻¹' A n)
    (fun n => (hAm n).preimage η.continuous.measurable)
    (fun _ _ hne => (hDis hne).preimage η) v hv (by rw [← preimage_iUnion]; exact hwU)
  have hUV := hγSum.1.unique ((funext hEq).symm ▸ hηSum.1)
  have hZdist := dist_torusMeasurableArcRestrictions_le hγ hγI hZ hzU
  have hWdist := dist_torusMeasurableArcRestrictions_le hη hηI hW hwU
  rw [symmDiff_of_ge (preimage_mono hUS), ← preimage_sdiff, measureReal_def,
    torusArcParameterVariation_preimage_eq_hausdorff x γ hx hγ hγI (hS.diff hUm) (sdiff_subset.trans hSγ),
    hMiss, ENNReal.toReal_zero] at hZdist
  rw [symmDiff_of_ge (preimage_mono hUS), ← preimage_sdiff, measureReal_def,
    torusArcParameterVariation_preimage_eq_hausdorff y η hy hη hηI (hS.diff hUm) (sdiff_subset.trans hSη),
    hMiss, ENNReal.toReal_zero] at hWdist
  exact (dist_le_zero.mp hZdist).trans (hUV.trans (dist_le_zero.mp hWdist).symm)

end MinMax.FlatTorus
