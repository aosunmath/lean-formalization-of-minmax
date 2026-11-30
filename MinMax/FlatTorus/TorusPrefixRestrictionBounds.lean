import MinMax.FlatTorus.TorusMassRestrictionContinuity
import MinMax.FlatTorus.PlanarDyadicPrefixRefinement

/-!
# Restriction bounds on finite unions of dyadic cells

Bounds for individual projected cells imply bounds for every finite prefix.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private abbrev π (basis : LatticeBasis) (p : Plane) : Torus basis := p

/-- A restriction whose perimeter is controlled by the original perimeter
and filling norm, with constants fixed by the cut. -/
def HasTorusIndicatorRestrictionBound (S : Set (Torus basis)) (hS : MeasurableSet S) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ u : FinitePerimeterFilling basis,
    torusAreaDensityPerimeter (torusRestrictedFilling u.val S hS).val ≤
      ENNReal.ofReal (A * (torusAreaDensityPerimeter u.val.val).toReal + B * ‖u.val.val‖)

theorem HasTorusIndicatorRestrictionBound.congr {S T : Set (Torus basis)}
    {hS : MeasurableSet S} {hT : MeasurableSet T} (h : S = T)
    (hBound : HasTorusIndicatorRestrictionBound S hS) : HasTorusIndicatorRestrictionBound T hT := by
  subst T
  exact hBound

theorem hasTorusIndicatorRestrictionBound_empty (basis : LatticeBasis) :
    HasTorusIndicatorRestrictionBound (∅ : Set (Torus basis)) MeasurableSet.empty := by
  refine ⟨0, 0, le_rfl, le_rfl, fun u => ?_⟩
  change torusAreaDensityPerimeter (densitySplice ∅ MeasurableSet.empty 0 u.val.val) ≤ _
  rw [densitySplice_empty]
  unfold torusAreaDensityPerimeter
  simp

private theorem torusAreaDensityPerimeter_add_le (u v : Lp ℝ 1 (latticeArea basis)) :
    torusAreaDensityPerimeter (u + v) ≤ torusAreaDensityPerimeter u + torusAreaDensityPerimeter v := by
  unfold torusAreaDensityPerimeter
  apply iSup_le
  intro ω
  rw [map_add]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add
    (le_iSup (fun η : {ω : SmoothTorusOneForm basis // ∀ x, ‖ω.val x‖ ≤ 1} =>
      ENNReal.ofReal |areaDensityBoundary η.val.val η.val.property u|) ω)
    (le_iSup (fun η : {ω : SmoothTorusOneForm basis // ∀ x, ‖ω.val x‖ ≤ 1} =>
      ENNReal.ofReal |areaDensityBoundary η.val.val η.val.property v|) ω)

private theorem torusAreaDensityPerimeter_neg (u : Lp ℝ 1 (latticeArea basis)) :
    torusAreaDensityPerimeter (-u) = torusAreaDensityPerimeter u := by
  unfold torusAreaDensityPerimeter
  simp only [map_neg, abs_neg]

/-- The complement of a bounded restriction satisfies the same kind of bound. -/
theorem HasTorusIndicatorRestrictionBound.compl {S : Set (Torus basis)} {hS : MeasurableSet S}
    (h : HasTorusIndicatorRestrictionBound S hS) : HasTorusIndicatorRestrictionBound Sᶜ hS.compl := by
  obtain ⟨A, B, hA, hB, hCut⟩ := h
  refine ⟨1 + A, B, add_nonneg zero_le_one hA, hB, fun u => ?_⟩
  let s := (torusRestrictedFilling u.val S hS).val
  have he : (torusRestrictedFilling u.val Sᶜ hS.compl).val = u.val.val - s := by
    change densitySplice Sᶜ hS.compl 0 u.val.val = u.val.val - s
    apply Lp.ext
    filter_upwards [ae_densitySplice_zero_eq_indicator Sᶜ hS.compl u.val.val,
      ae_densitySplice_zero_eq_indicator S hS u.val.val, Lp.coeFn_sub u.val.val s] with x hc hs hsub
    rw [hc, hsub, Pi.sub_apply, show s x = _ from hs]
    by_cases hx : x ∈ S
    · rw [indicator_of_notMem (show x ∉ Sᶜ from fun h => h hx), indicator_of_mem hx, sub_self]
    · rw [indicator_of_mem (show x ∈ Sᶜ from hx), indicator_of_notMem hx, sub_zero]
  rw [he, sub_eq_add_neg]
  refine (torusAreaDensityPerimeter_add_le _ _).trans ?_
  rw [torusAreaDensityPerimeter_neg]
  refine (add_le_add le_rfl (hCut u)).trans_eq ?_
  rw [← ENNReal.ofReal_toReal u.property, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
    (add_nonneg (mul_nonneg hA ENNReal.toReal_nonneg) (mul_nonneg hB (norm_nonneg _)))]
  congr 1
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  ring

/-- Restrictions to intersections are compositions of bounded cuts. -/
theorem HasTorusIndicatorRestrictionBound.inter
    {S T : Set (Torus basis)} {hS : MeasurableSet S} {hT : MeasurableSet T}
    (hSB : HasTorusIndicatorRestrictionBound S hS) (hTB : HasTorusIndicatorRestrictionBound T hT) :
    HasTorusIndicatorRestrictionBound (S ∩ T) (hS.inter hT) := by
  obtain ⟨A, B, hA, hB, hCutS⟩ := hSB
  obtain ⟨C, D, hC, hD, hCutT⟩ := hTB
  refine ⟨C * A, C * B + D, mul_nonneg hC hA, add_nonneg (mul_nonneg hC hB) hD, fun u => ?_⟩
  let s : FinitePerimeterFilling basis := ⟨torusRestrictedFilling u.val S hS,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCutS u)⟩
  have he : (torusRestrictedFilling u.val (S ∩ T) (hS.inter hT)).val = (torusRestrictedFilling s.val T hT).val := by
    change densitySplice (S ∩ T) (hS.inter hT) 0 u.val.val = densitySplice T hT 0 s.val.val
    apply Lp.ext
    filter_upwards [ae_densitySplice_zero_eq_indicator (S ∩ T) (hS.inter hT) u.val.val,
      ae_densitySplice_zero_eq_indicator T hT s.val.val, ae_densitySplice_zero_eq_indicator S hS u.val.val]
      with x hBoth ht hs
    rw [hBoth, ht]
    by_cases h : x ∈ T
    · rw [indicator_of_mem h, show s.val.val x = _ from hs]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem (show x ∈ S ∩ T from ⟨hx, h⟩), indicator_of_mem hx]
      · rw [indicator_of_notMem (fun hst : x ∈ S ∩ T => hx hst.1), indicator_of_notMem hx]
    · rw [indicator_of_notMem (fun hst : x ∈ S ∩ T => h hst.2), indicator_of_notMem h]
  rw [he]
  refine (hCutT s).trans (ENNReal.ofReal_le_ofReal ?_)
  have hPer := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hCutS u)
  rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hA ENNReal.toReal_nonneg) (mul_nonneg hB (norm_nonneg _)))] at hPer
  have hNorm : ‖s.val.val‖ ≤ ‖u.val.val‖ := by
    simpa only [sub_zero, s, torusRestrictedFilling] using norm_densitySplice_sub_left_le S hS 0 u.val.val
  let P := (torusAreaDensityPerimeter u.val.val).toReal
  let L := ‖u.val.val‖
  calc
    _ ≤ C * (A * P + B * L) + D * L :=
      add_le_add (mul_le_mul_of_nonneg_left hPer hC) (mul_le_mul_of_nonneg_left hNorm hD)
    _ = _ := by ring

theorem HasTorusIndicatorRestrictionBound.diff {S T : Set (Torus basis)}
    {hS : MeasurableSet S} {hT : MeasurableSet T}
    (hSB : HasTorusIndicatorRestrictionBound S hS) (hTB : HasTorusIndicatorRestrictionBound T hT) :
    HasTorusIndicatorRestrictionBound (S \ T) (hS.diff hT) := hSB.inter hTB.compl

theorem HasTorusIndicatorRestrictionBound.union {S T : Set (Torus basis)}
    {hS : MeasurableSet S} {hT : MeasurableSet T}
    (hSB : HasTorusIndicatorRestrictionBound S hS) (hTB : HasTorusIndicatorRestrictionBound T hT) :
    HasTorusIndicatorRestrictionBound (S ∪ T) (hS.union hT) :=
  HasTorusIndicatorRestrictionBound.congr (by rw [compl_inter, compl_compl, compl_compl])
    (hSB.compl.inter hTB.compl).compl

theorem HasTorusIndicatorRestrictionBound.biUnion_finset {J : Type*} (s : Finset J)
    (A : J → Set (Torus basis)) (hA : ∀ j, MeasurableSet (A j))
    (hBound : ∀ j ∈ s, HasTorusIndicatorRestrictionBound (A j) (hA j)) :
    HasTorusIndicatorRestrictionBound (⋃ j ∈ s, A j)
      (MeasurableSet.biUnion s.countable_toSet fun j _ => hA j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact (hasTorusIndicatorRestrictionBound_empty basis).congr (by simp)
  | @insert j s hj ih =>
      exact ((hBound j (Finset.mem_insert_self j s)).union
        (ih fun k hk => hBound k (Finset.mem_insert_of_mem hk))).congr (Finset.set_biUnion_insert _ _ _).symm

/-- The perimeter of a restriction to a disjoint union is bounded by the
sum of the two restriction perimeters. -/
theorem HasTorusIndicatorRestrictionBound.union_of_disjoint
    {S T : Set (Torus basis)} {hS : MeasurableSet S} {hT : MeasurableSet T}
    (h : Disjoint S T) (hSB : HasTorusIndicatorRestrictionBound S hS)
    (hTB : HasTorusIndicatorRestrictionBound T hT) : HasTorusIndicatorRestrictionBound (S ∪ T) (hS.union hT) := by
  obtain ⟨A, B, hA, hB, hCutS⟩ := hSB
  obtain ⟨C, D, hC, hD, hCutT⟩ := hTB
  refine ⟨A + C, B + D, add_nonneg hA hC, add_nonneg hB hD, fun u => ?_⟩
  let s := (torusRestrictedFilling u.val S hS).val
  let t := (torusRestrictedFilling u.val T hT).val
  let P := (torusAreaDensityPerimeter u.val.val).toReal
  let L := ‖u.val.val‖
  have hSum : (torusRestrictedFilling u.val (S ∪ T) (hS.union hT)).val = t + s := by
    apply sub_eq_iff_eq_add.mp
    change densitySplice (S ∪ T) (hS.union hT) 0 u.val.val - densitySplice S hS 0 u.val.val =
      densitySplice T hT 0 u.val.val
    rw [densitySplice_union_sub_of_disjoint S T hS hT h, sub_zero]
  rw [hSum]
  refine (torusAreaDensityPerimeter_add_le t s).trans ((add_le_add (hCutT u) (hCutS u)).trans_eq ?_)
  change ENNReal.ofReal (C * P + D * L) + ENNReal.ofReal (A * P + B * L) = _
  rw [← ENNReal.ofReal_add (add_nonneg (mul_nonneg hC ENNReal.toReal_nonneg) (mul_nonneg hD (norm_nonneg _)))
    (add_nonneg (mul_nonneg hA ENNReal.toReal_nonneg) (mul_nonneg hB (norm_nonneg _)))]
  congr 1
  change C * P + D * L + (A * P + B * L) = (A + C) * P + (B + D) * L
  ring

/-- Fixed restrictions to the cells of one dyadic mesh control each
prefix whenever the root square is injectively projected. -/
theorem hasTorusIndicatorRestrictionBound_dyadicPrefix_of_cells
    (o : Plane) {r : ℝ} (hr : 0 ≤ r) (hInj : InjOn (π basis) (planarDyadicSquare o r))
    (n k : ℕ) (hk : k ≤ 4 ^ n)
    (hCell : ∀ i < 4 ^ n, HasTorusIndicatorRestrictionBound (π basis '' planarDyadicCell o r n i)
      (measurableSet_image_torusProjection (measurableSet_planarDyadicCell _ _ _ _))) :
    HasTorusIndicatorRestrictionBound (π basis '' planarDyadicPrefix o r n k)
      (measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _)) := by
  induction k with
  | zero =>
      exact (hasTorusIndicatorRestrictionBound_empty basis).congr (by simp)
  | succ k ih =>
      have hk' : k < 4 ^ n := hk
      have h := (disjoint_planarDyadicPrefix_nextCell o hr n k hk').image hInj
        (planarDyadicPrefix_subset_square o hr n k hk'.le) (planarDyadicCell_subset_square o hr n k hk')
      have hBound := HasTorusIndicatorRestrictionBound.union_of_disjoint h (ih hk'.le) (hCell k hk')
      have hEq : π basis '' planarDyadicPrefix o r n (k + 1) =
          (π basis '' planarDyadicPrefix o r n k) ∪ (π basis '' planarDyadicCell o r n k) := by
        rw [planarDyadicPrefix_succ, image_union]
      exact hBound.congr hEq.symm

end MinMax.FlatTorus
