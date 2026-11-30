import MinMax.FlatTorus.TorusDyadicCellConcentration
import MinMax.FlatTorus.TorusDyadicPrefixPerimeter

/-!
# Mass estimates between projected dyadic prefixes

When a prefix is refined, only the last partial square contributes to
the mass distance from the original prefix.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

private abbrev π (basis : LatticeBasis) (p : Plane) : Torus basis := p

/-- The torus indicator obtained by restricting to a projected planar prefix. -/
noncomputable def torusDyadicPrefixFilling (u : IndicatorFilling (latticeArea basis))
    (o : Plane) (r : ℝ) (n k : ℕ) : IndicatorFilling (latticeArea basis) :=
  torusRestrictedFilling u (π basis '' planarDyadicPrefix o r n k)
    (measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _))

private theorem torusDyadicPrefixFilling_congr (u : IndicatorFilling (latticeArea basis))
    {o p : Plane} {r s : ℝ} {n k m j : ℕ}
    (h : planarDyadicPrefix o r n k = planarDyadicPrefix p s m j) :
    torusDyadicPrefixFilling u o r n k = torusDyadicPrefixFilling u p s m j := by
  apply Subtype.ext
  exact densitySplice_congr_set (congrArg (π basis '' ·) h)
    (measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _))
    (measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _)) 0 u.val

@[simp] theorem torusDyadicPrefixFilling_zero (u : IndicatorFilling (latticeArea basis))
    (o : Plane) (r : ℝ) (n : ℕ) :
    torusDyadicPrefixFilling u o r n 0 = (emptyFinitePerimeterFilling basis).val := by
  apply Subtype.ext
  change densitySplice (π basis '' planarDyadicPrefix o r n 0)
    (measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _)) 0 u.val = 0
  exact (densitySplice_congr_set (by simp : π basis '' planarDyadicPrefix o r n 0 = ∅)
    _ MeasurableSet.empty 0 u.val).trans (densitySplice_empty _ _ _)

theorem torusDyadicPrefixFilling_full (u : IndicatorFilling (latticeArea basis))
    (o : Plane) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    torusDyadicPrefixFilling u o r n (4 ^ n) = torusDyadicPrefixFilling u o r 0 1 :=
  torusDyadicPrefixFilling_congr u ((planarDyadicPrefix_full o hr n).trans
    (by simpa using (planarDyadicPrefix_full o hr 0).symm))

/-- The exact symmetric-difference mass across a refinement is the
perimeter of the restriction inside the single partially completed cell. -/
theorem torusFillingMassCost_dyadicPrefix_refine (u : IndicatorFilling (latticeArea basis))
    (o : Plane) {r : ℝ} (hr : 0 ≤ r) (hInj : InjOn (π basis) (planarDyadicSquare o r))
    (n m k t : ℕ) (hk : k < 4 ^ n) (ht : t ≤ 4 ^ m) :
    torusFillingMassCost (torusDyadicPrefixFilling u o r (n + m) (4 ^ m * k + t))
      (torusDyadicPrefixFilling u o r n k) =
        torusAreaDensityPerimeter
          (torusDyadicPrefixFilling u (planarDyadicCellOrigin o r n k) (r / 2 ^ n) m t).val := by
  let S := planarDyadicPrefix o r n k
  let T := planarDyadicPrefix (planarDyadicCellOrigin o r n k) (r / 2 ^ n) m t
  have hS : MeasurableSet (π basis '' S) :=
    measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _)
  have hT : MeasurableSet (π basis '' T) :=
    measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _)
  have hDisj := (planarDyadicPrefix_refine_disjoint o hr n m k t hk ht).image hInj
    (planarDyadicPrefix_subset_square o hr n k hk.le)
    ((planarDyadicPrefix_subset_square _ (div_nonneg hr (by positivity)) m t ht).trans
      (planarDyadicCell_subset_square o hr n k hk))
  have hUnion : π basis '' planarDyadicPrefix o r (n + m) (4 ^ m * k + t) =
      (π basis '' S) ∪ (π basis '' T) := by
    rw [planarDyadicPrefix_refine o hr n m k t ht, image_union]
  have hFilling : torusDyadicPrefixFilling u o r (n + m) (4 ^ m * k + t) =
      torusRestrictedFilling u ((π basis '' S) ∪ (π basis '' T)) (hS.union hT) := by
    apply Subtype.ext
    exact densitySplice_congr_set hUnion
      (measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _))
      (hS.union hT) 0 u.val
  rw [hFilling]
  exact torusFillingMassCost_restrict_union u _ _ hS hT hDisj

/-- The prefix bounds on a fixed chart produce controlled dyadic meshes
with a vanishing error at every refinement depth. -/
theorem torusDyadicPrefix_mass_mesh_of_chart
    (u : IndicatorFilling (latticeArea basis))
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval U ω.val) (o : Plane) {R r : ℝ}
    (hr : 0 < r) (hSmall : 2 * r < R) (hInj : InjOn (π basis) (ball o R))
    (hBound : ∀ (c : Plane) {s : ℝ}, 0 < s → planarDyadicSquare c s ⊆ ball o R →
      ∀ (n k : ℕ), k ≤ 4 ^ n →
        torusAreaDensityPerimeter (torusDyadicPrefixFilling u c s n k).val ≤
          U.variation (π basis '' planarDyadicPrefix c s n k) +
            ENNReal.ofReal ((2 * planarBoxRestrictionConstant) * (3 * s))) :
      (∀ n k : ℕ, k ≤ 4 ^ n →
        (torusAreaDensityPerimeter (torusDyadicPrefixFilling u o r n k).val).toReal ≤
            U.variation.real (π basis '' planarDyadicSquare o r) +
              (2 * planarBoxRestrictionConstant) * (3 * r) ∧
        torusAreaDensityPerimeter (torusDyadicPrefixFilling u o r n k).val ≠ ∞) ∧
      (∀ n m k t : ℕ, k < 4 ^ n → t ≤ 4 ^ m →
        (torusFillingMassCost (torusDyadicPrefixFilling u o r (n + m) (4 ^ m * k + t))
          (torusDyadicPrefixFilling u o r n k)).toReal ≤ torusDyadicCellError U.variation o r n) ∧
      Tendsto (torusDyadicCellError U.variation o r) atTop (𝓝 0) := by
  have hSquare : planarDyadicSquare o r ⊆ ball o R :=
    (planarDyadicSquare_subset_closedBall o r).trans (closedBall_subset_ball hSmall)
  have hConstant (s : ℝ) (hs : 0 ≤ s) : 0 ≤ (2 * planarBoxRestrictionConstant) * (3 * s) :=
    mul_nonneg (mul_nonneg two_pos.le planarBoxRestrictionConstant_nonneg) (by positivity)
  refine ⟨fun n k hk => ?_, fun n m k t hk ht => ?_, ?_⟩
  · have h := (hBound o hr hSquare n k hk).trans (add_le_add
      (measure_mono (image_mono (planarDyadicPrefix_subset_square o hr.le n k hk))) le_rfl)
    have hFin : U.variation (π basis '' planarDyadicSquare o r) +
        ENNReal.ofReal ((2 * planarBoxRestrictionConstant) * (3 * r)) ≠ ∞ := ENNReal.add_ne_top.mpr
      ⟨measure_ne_top U.variation _, ENNReal.ofReal_ne_top⟩
    refine ⟨?_, ne_top_of_le_ne_top hFin h⟩
    simpa only [torusDyadicPrefixFilling, ENNReal.toReal_add (measure_ne_top U.variation _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (hConstant r hr.le), Measure.real_def] using ENNReal.toReal_mono hFin h
  · let c := planarDyadicCellOrigin o r n k
    have hSide : 0 < r / (2 : ℝ) ^ n := div_pos hr (by positivity)
    have hCell : planarDyadicSquare c (r / 2 ^ n) ⊆ planarDyadicSquare o r :=
      planarDyadicCell_subset_square o hr.le n k hk
    rw [torusFillingMassCost_dyadicPrefix_refine u o hr.le (hInj.mono hSquare) n m k t hk ht]
    have h := (hBound c hSide (hCell.trans hSquare) m t ht).trans (add_le_add
      (measure_mono (image_mono (planarDyadicPrefix_subset_square c hSide.le m t ht))) le_rfl)
    have hFin : U.variation (π basis '' planarDyadicSquare c (r / 2 ^ n)) +
        ENNReal.ofReal ((2 * planarBoxRestrictionConstant) * (3 * (r / 2 ^ n))) ≠ ∞ := ENNReal.add_ne_top.mpr
      ⟨measure_ne_top U.variation _, ENNReal.ofReal_ne_top⟩
    apply le_trans _ (torusDyadicCellVariation_add_le_error U.variation o r n k hk)
    simpa only [torusDyadicPrefixFilling, planarDyadicCell, c,
      ENNReal.toReal_add (measure_ne_top U.variation _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (hConstant _ hSide.le), Measure.real_def] using ENNReal.toReal_mono hFin h
  · let _ := nullSingletonClass_variation_of_areaIndicatorBoundary u U hU
    exact tendsto_torusDyadicCellError U.variation o hr.le

/-- For an indicator with finite boundary, a small chart provides all
dyadic meshes and one vanishing mass error for their refinements. -/
theorem exists_torusDyadicPrefix_mass_mesh
    (u : IndicatorFilling (latticeArea basis))
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval U ω.val) (o : Plane) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → 2 * r < R →
      (∀ n k : ℕ, k ≤ 4 ^ n →
        (torusAreaDensityPerimeter (torusDyadicPrefixFilling u o r n k).val).toReal ≤
            U.variation.real (π basis '' planarDyadicSquare o r) +
              (2 * planarBoxRestrictionConstant) * (3 * r) ∧
        torusAreaDensityPerimeter (torusDyadicPrefixFilling u o r n k).val ≠ ∞) ∧
      (∀ n m k t : ℕ, k < 4 ^ n → t ≤ 4 ^ m →
        (torusFillingMassCost (torusDyadicPrefixFilling u o r (n + m) (4 ^ m * k + t))
          (torusDyadicPrefixFilling u o r n k)).toReal ≤ torusDyadicCellError U.variation o r n) ∧
      Tendsto (torusDyadicCellError U.variation o r) atTop (𝓝 0) := by
  obtain ⟨R, hR, hInj, hBound⟩ := exists_torusDyadicPrefixPerimeter_chart u U hU o
  exact ⟨R, hR, fun _ hr hSmall => torusDyadicPrefix_mass_mesh_of_chart u U hU o hr hSmall hInj hBound⟩

end MinMax.FlatTorus
