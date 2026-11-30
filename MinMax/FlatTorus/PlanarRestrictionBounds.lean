import MinMax.FlatTorus.PlanarBoundaryMeasure
import MinMax.FlatTorus.SpliceParity

/-!
# Composition of fixed planar density cuts

A cut estimate on nonnegative densities may be applied successively.
Every cut preserves nonnegativity and does not increase the density norm.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

/-- A fixed measurable cut with a linear perimeter estimate for nonnegative densities. -/
def HasNonnegativePlanarRestrictionBound (S : Set Plane) (hS : MeasurableSet S) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane),
      ∀ [IsFiniteMeasure U.variation], HasPlanarDensityBoundary u U →
        (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ u x) →
        ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧
          HasPlanarDensityBoundary (densitySplice S hS 0 u) W ∧
          W.variation.real univ ≤ A * U.variation.real univ + B * ‖u‖

theorem HasNonnegativePlanarRestrictionBound.congr {S T : Set Plane}
    {hS : MeasurableSet S} {hT : MeasurableSet T} (he : S = T)
    (h : HasNonnegativePlanarRestrictionBound S hS) : HasNonnegativePlanarRestrictionBound T hT := by
  subst T
  exact h

theorem hasNonnegativePlanarRestrictionBound_univ :
    HasNonnegativePlanarRestrictionBound (univ : Set Plane) MeasurableSet.univ := by
  refine ⟨1, 0, zero_le_one, le_rfl, fun u U hUfin hU _ => ⟨U, hUfin, ?_, ?_⟩⟩
  · rwa [densitySplice_univ]
  · simp

theorem hasNonnegativePlanarRestrictionBound_empty :
    HasNonnegativePlanarRestrictionBound (∅ : Set Plane) MeasurableSet.empty := by
  let Z : VectorMeasure Plane Plane := 0
  have hZfin : IsFiniteMeasure Z.variation := by
    change IsFiniteMeasure (0 : VectorMeasure Plane Plane).variation
    rw [VectorMeasure.variation_zero]
    infer_instance
  refine ⟨0, 0, le_rfl, le_rfl, fun u _ _ _ _ => ⟨Z, hZfin, ?_, ?_⟩⟩
  · rw [densitySplice_empty]
    intro ω _ _
    simp [Z, vectorMeasureOneFormEval_zero]
  · simp [Z, VectorMeasure.variation_zero]

/-- Fixed restriction estimates are stable under taking intersections. -/
theorem HasNonnegativePlanarRestrictionBound.inter {S T : Set Plane}
    {hS : MeasurableSet S} {hT : MeasurableSet T}
    (hSB : HasNonnegativePlanarRestrictionBound S hS) (hTB : HasNonnegativePlanarRestrictionBound T hT) :
    HasNonnegativePlanarRestrictionBound (S ∩ T) (hS.inter hT) := by
  obtain ⟨A, B, hA, hB, hCutS⟩ := hSB
  obtain ⟨C, D, hC, hD, hCutT⟩ := hTB
  refine ⟨C * A, C * B + D, mul_nonneg hC hA, add_nonneg (mul_nonneg hC hB) hD, ?_⟩
  intro u U _ hU hu
  let v := densitySplice S hS 0 u
  obtain ⟨V, hVfin, hV, hVmass⟩ := hCutS u U hU hu
  let _ := hVfin
  have hv : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ v x := by
    filter_upwards [ae_densitySplice_zero_eq_indicator S hS u, hu] with x hx hu'
    rw [show v x = _ from hx]
    by_cases h : x ∈ S
    · rwa [indicator_of_mem h]
    · rw [indicator_of_notMem h]
  have hNorm : ‖v‖ ≤ ‖u‖ := by
    simpa only [sub_zero, v] using norm_densitySplice_sub_left_le S hS 0 u
  obtain ⟨W, hWfin, hW, hWmass⟩ := hCutT v V hV hv
  have he : densitySplice (S ∩ T) (hS.inter hT) 0 u = densitySplice T hT 0 v := by
    apply Lp.ext
    filter_upwards [ae_densitySplice_zero_eq_indicator (S ∩ T) (hS.inter hT) u,
      ae_densitySplice_zero_eq_indicator T hT v, ae_densitySplice_zero_eq_indicator S hS u]
      with x hST ht hs
    rw [hST, ht]
    by_cases hxT : x ∈ T
    · rw [indicator_of_mem hxT, show v x = _ from hs]
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem (show x ∈ S ∩ T from ⟨hxS, hxT⟩), indicator_of_mem hxS]
      · rw [indicator_of_notMem (fun hx : x ∈ S ∩ T => hxS hx.1), indicator_of_notMem hxS]
    · rw [indicator_of_notMem (fun hx : x ∈ S ∩ T => hxT hx.2), indicator_of_notMem hxT]
  refine ⟨W, hWfin, he.symm ▸ hW, hWmass.trans ?_⟩
  calc
    _ ≤ C * (A * U.variation.real univ + B * ‖u‖) + D * ‖u‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hVmass hC) (mul_le_mul_of_nonneg_left hNorm hD)
    _ = _ := by ring

theorem HasNonnegativePlanarRestrictionBound.biInter_finset {J : Type*} (s : Finset J)
    (S : J → Set Plane) (hS : ∀ j, MeasurableSet (S j))
    (h : ∀ j ∈ s, HasNonnegativePlanarRestrictionBound (S j) (hS j)) :
    HasNonnegativePlanarRestrictionBound (⋂ j ∈ s, S j)
      (MeasurableSet.biInter s.countable_toSet fun j _ => hS j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact hasNonnegativePlanarRestrictionBound_univ.congr (by simp)
  | @insert j s _ ih =>
      exact ((h j (Finset.mem_insert_self j s)).inter
        (ih fun k hk => h k (Finset.mem_insert_of_mem hk))).congr (Finset.set_biInter_insert _ _ _).symm

theorem HasNonnegativePlanarRestrictionBound.iInter {J : Type*} [Finite J]
    (S : J → Set Plane) (hS : ∀ j, MeasurableSet (S j))
    (h : ∀ j, HasNonnegativePlanarRestrictionBound (S j) (hS j)) :
    HasNonnegativePlanarRestrictionBound (⋂ j, S j) (MeasurableSet.iInter hS) := by
  let _ := Fintype.ofFinite J
  exact (HasNonnegativePlanarRestrictionBound.biInter_finset Finset.univ S hS
    (fun j _ => h j)).congr (by simp)

end MinMax.FlatTorus
