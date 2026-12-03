import MinMax.FlatTorus.TorusRectifiableCarrierMass
import MinMax.FlatTorus.TorusRectifiablePolyhedralCompatibility

/-! # Flat costs with rectifiable remainders and finite-perimeter fillings -/

namespace MinMax.FlatTorus

open MeasureTheory Set UniformSpace
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

@[simp] theorem torusIndicatorBoundaryInAmbientCompletion_polyhedralParity
    (u : torusPolyhedralDensities basis) :
    torusIndicatorBoundaryInAmbientCompletion basis (torusPolyhedralParity u) =
      (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis u) : TorusAmbientFlatChains basis) := by
  rw [← torusParityOfPolyhedralBoundary_boundaryModTwo, torusIndicatorBoundaryInAmbientCompletion_polyhedral]
  change (torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis u) : TorusAmbientFlatChains basis) = _
  rw [torusPolyhedralBoundaryInclusion_boundaryModTwo]

/-- An indicator boundary has flat norm at most the area of the indicator. -/
theorem norm_torusIndicatorBoundaryInAmbientCompletion_le_area (f : IndicatorFilling (latticeArea basis)) :
    ‖torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ f)‖ ≤ ‖f.val‖ := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  let u : torusPolyhedralDensities basis := 0
  let e := densityParityFilling u.val (ae_integer_of_mem_torusPolyhedralDensities u.property)
  have he : e.val = 0 := densityParity_zero
  have hZero : torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ e) = 0 := by
    change torusIndicatorBoundaryInAmbientCompletion basis (torusPolyhedralParity u) = 0
    simp only [torusIndicatorBoundaryInAmbientCompletion_polyhedralParity, u, map_zero, Completion.coe_zero]
  calc
    _ = dist (torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ f))
        (torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ e)) := by
      rw [hZero, dist_zero_right]
    _ = torusFillingFlatCost f e := isometry_torusIndicatorBoundaryInAmbientCompletion.dist_eq _ _
    _ ≤ ‖f.val‖ := (torusFillingFlatCost_comparison f e).1.trans (by
      simpa only [torusFillingDistance, he, sub_zero] using
        min_le_left ‖f.val‖ ‖f.val - (IndicatorFilling.complement (latticeArea basis) e).val‖)

/-- Costs of decomposing an ambient flat chain into a rectifiable remainder
and the boundary of a finite-perimeter indicator. -/
noncomputable def torusRectifiableFlatCosts (x : TorusAmbientFlatChains basis) : Set ℝ :=
  {r | ∃ (S : Set (Torus basis)) (y : TorusAmbientFlatChains basis) (f : IndicatorFilling (latticeArea basis)),
    MeasurableSet S ∧ (μH[1] : Measure (Torus basis)) S < ∞ ∧ HasTorusRectifiableCarrierClass S y ∧
    torusAreaDensityPerimeter f.val < ∞ ∧
    x = y + torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ f) ∧
    r = (μH[1] : Measure (Torus basis)).real S + ‖f.val‖}

/-- Any rectifiable remainder and finite-perimeter filling give an upper
bound on the ambient flat norm with their length and area as costs. -/
theorem norm_le_of_mem_torusRectifiableFlatCosts {x : TorusAmbientFlatChains basis} {r : ℝ}
    (hr : r ∈ torusRectifiableFlatCosts x) : ‖x‖ ≤ r := by
  obtain ⟨S, y, f, hS, hL, hC, _, rfl, rfl⟩ := hr
  exact (norm_add_le _ _).trans (add_le_add (norm_le_of_hasTorusAmbientMassBound _ (hC.hasAmbientMassBound hS hL))
    (norm_torusIndicatorBoundaryInAmbientCompletion_le_area f))

private theorem exists_torusRectifiableFlatCost_le_polyhedral
    (U : torusPolyhedralOneChains basis) (v : torusPolyhedralDensities basis) :
    ∃ r ∈ torusRectifiableFlatCosts
        (torusPolyhedralOneChainModTwo basis (U + torusPolyhedralBoundary basis v) : TorusAmbientFlatChains basis),
      r ≤ U.val.variation.real univ + ‖v.val‖ := by
  let μ := (μH[1] : Measure (Torus basis))
  let y := torusPolyhedralOneChainModTwo basis U
  let f := densityParityFilling v.val (ae_integer_of_mem_torusPolyhedralDensities v.property)
  obtain ⟨S, hS, hL, hC, hVar⟩ := exists_rectifiableCarrierClass_of_torusPolyhedralModTwo y
  let w : torusPolyhedralDensities basis := ⟨f.val, densityParity_mem_torusPolyhedralDensities v⟩
  have hFin : torusAreaDensityPerimeter f.val < ∞ := by
    change torusAreaDensityPerimeter w.val < ∞
    rw [torusAreaDensityPerimeter_eq_variation_univ _ _ (torusPolyhedralBoundary_apply w)]
    exact measure_lt_top _ _
  refine ⟨μ.real S + ‖f.val‖, ⟨S, y, f, hS, hL, hC, hFin, ?_, rfl⟩, ?_⟩
  · change _ = (y : TorusAmbientFlatChains basis) +
      torusIndicatorBoundaryInAmbientCompletion basis (torusPolyhedralParity v)
    rw [torusIndicatorBoundaryInAmbientCompletion_polyhedralParity, map_add, Completion.coe_add]
  · refine add_le_add ?_ (norm_densityParity_le v.val)
    change (μ S).toReal ≤ (U.val.variation univ).toReal
    rw [← Measure.restrict_apply_univ, ← hVar]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff.mp
      (torusPolyhedralModTwoVariation_le y U rfl) univ MeasurableSet.univ)

/-- On a polyhedral chain, allowing arbitrary rectifiable remainders and
finite-perimeter fillings leaves the infimum equal to the ambient flat norm. -/
theorem sInf_torusRectifiableFlatCosts_polyhedral (x : TorusPolyhedralOneChainsModTwo basis) :
    sInf (torusRectifiableFlatCosts (x : TorusAmbientFlatChains basis)) = ‖x‖ := by
  let C := torusRectifiableFlatCosts (x : TorusAmbientFlatChains basis)
  have hC (r : ℝ) (hr : r ∈ torusPolyhedralOneChainFlatCosts x) : ∃ s ∈ C, s ≤ r := by
    obtain ⟨U, v, h, rfl⟩ := hr
    change ∃ s ∈ torusRectifiableFlatCosts (x : TorusAmbientFlatChains basis), s ≤ _
    rw [h]
    exact exists_torusRectifiableFlatCost_le_polyhedral U v
  have hLower (r : ℝ) (hr : r ∈ C) : ‖x‖ ≤ r := by
    rw [← Completion.norm_coe]
    exact norm_le_of_mem_torusRectifiableFlatCosts hr
  have hBound : BddBelow C := ⟨‖x‖, hLower⟩
  obtain ⟨U, hU⟩ := QuotientAddGroup.mk_surjective x
  change torusPolyhedralOneChainModTwo basis U = x at hU
  have hZeroCost : U.val.variation.real univ + ‖(0 : torusPolyhedralDensities basis).val‖ ∈
      torusPolyhedralOneChainFlatCosts x := by
    refine ⟨U, 0, ?_, rfl⟩
    simpa only [map_zero, add_zero] using hU.symm
  have hNonempty : C.Nonempty := by
    obtain ⟨s, hs, _⟩ := hC _ hZeroCost
    exact ⟨s, hs⟩
  refine le_antisymm ?_ (le_csInf hNonempty hLower)
  change sInf C ≤ sInf (torusPolyhedralOneChainFlatCosts x)
  apply le_csInf
  · exact ⟨_, hZeroCost⟩
  · intro r hr
    obtain ⟨s, hs, hsr⟩ := hC r hr
    exact (csInf_le hBound hs).trans hsr

end MinMax.FlatTorus
