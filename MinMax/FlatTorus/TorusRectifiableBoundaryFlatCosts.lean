import MinMax.FlatTorus.TorusAmbientIndicatorAddition
import MinMax.FlatTorus.TorusFinitePerimeterPaths
import MinMax.FlatTorus.TorusIndicatorCarrierCompatibility

/-! # Rectifiable flat costs for finite-perimeter torus boundaries -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A finite-perimeter indicator boundary has ambient flat norm equal to
the infimum of rectifiable remainder length plus finite-perimeter filling area. -/
theorem sInf_torusRectifiableFlatCosts_indicatorBoundary (f : FinitePerimeterFilling basis) :
    let x := torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ f.val)
    sInf (torusRectifiableFlatCosts x) = ‖x‖ := by
  intro x
  let _ := torusIndicatorFlatMetric (basis := basis)
  let μ := (μH[1] : Measure (Torus basis))
  let p := IndicatorFilling.project (latticeArea basis)
  let J := torusIndicatorBoundaryInAmbientCompletion basis
  let B := J ∘ p
  let z := (emptyFinitePerimeterFilling basis).val
  have hz : z.val = 0 := rfl
  have hZ : B z = 0 := by
    have hBound := norm_torusIndicatorBoundaryInAmbientCompletion_le_area z
    rw [hz, norm_zero] at hBound
    exact norm_eq_zero.mp (le_antisymm hBound (norm_nonneg _))
  let D : Set ℝ := {r | ∃ g : IndicatorFilling (latticeArea basis), p g = p z ∧
    ∃ e v : IndicatorFilling (latticeArea basis), torusAreaDensityPerimeter e.val ≠ ∞ ∧
      densityParity (e.val + v.val) = densityParity (f.val.val - g.val) ∧
      r = (torusAreaDensityPerimeter e.val).toReal + ‖v.val‖}
  have hInf : ‖x‖ = sInf D := by
    calc
      ‖x‖ = dist (B f.val) (B z) := by rw [hZ, dist_zero_right]; rfl
      _ = torusFillingFlatCost f.val z := isometry_torusIndicatorBoundaryInAmbientCompletion.dist_eq _ _
      _ = sInf D := torusFillingFlatCost_eq_inf_indicator f.val z
  have hD : D.Nonempty := by
    refine ⟨_, z, rfl, f.val, z, f.property, ?_, rfl⟩
    rw [hz, add_zero, sub_zero]
  have hSub : D ⊆ torusRectifiableFlatCosts x := by
    rintro r ⟨g, hg, e, v, hE, hParity, rfl⟩
    have hG : B g = 0 := (congrArg J hg).trans hZ
    have hSame : torusFillingSymmetricDifference e v = torusFillingSymmetricDifference f.val g := by
      apply Subtype.ext
      exact (torusFillingSymmetricDifference_val_eq_densityParity_add e v).trans hParity
    have hSum : x = B e + B v := by
      have hEAdd : B (torusFillingSymmetricDifference e v) = B e + B v :=
        torusIndicatorBoundaryInAmbientCompletion_symmDiff e v
      have hFAdd : B (torusFillingSymmetricDifference f.val g) = B f.val + B g :=
        torusIndicatorBoundaryInAmbientCompletion_symmDiff f.val g
      change B f.val = _
      rw [← hEAdd, hSame, hFAdd, hG, add_zero]
    let w := torusFillingSymmetricDifference f.val e
    have hV : p v = p w := by
      apply isometry_torusIndicatorBoundaryInAmbientCompletion.injective
      change B v = B w
      have hAdd : B w = x + B e := torusIndicatorBoundaryInAmbientCompletion_symmDiff f.val e
      rw [hAdd, add_comm x, hSum, ← add_assoc, torusAmbientFlatChains_add_self, zero_add]
    have hW : torusAreaDensityPerimeter w.val ≠ ∞ := torusFillingMassCost_ne_top f.val e f.property hE
    have hVFin : torusAreaDensityPerimeter v.val < ∞ := by
      apply lt_top_iff_ne_top.mpr
      have hProjV : IndicatorFilling.project (latticeArea basis) v = IndicatorFilling.project (latticeArea basis) w := hV
      rw [← torusIndicatorClassPerimeter_project, hProjV, torusIndicatorClassPerimeter_project]
      exact hW
    obtain ⟨U, hUfin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff e.val).mp hE
    let _ := hUfin
    obtain ⟨S, hS, hL, hVar, hC⟩ := exists_rectifiableCarrierClass_of_areaIndicatorBoundary e U hU
    have hMass : (torusAreaDensityPerimeter e.val).toReal = μ.real S := by
      rw [torusAreaDensityPerimeter_eq_variation_univ _ _ hU, hVar, Measure.restrict_apply_univ, measureReal_def]
    exact ⟨S, B e, v, hS, hL, hC, hVFin, hSum, by rw [hMass]⟩
  have hNonempty : (torusRectifiableFlatCosts x).Nonempty := hD.mono hSub
  have hLower (r : ℝ) (hr : r ∈ torusRectifiableFlatCosts x) : ‖x‖ ≤ r :=
    norm_le_of_mem_torusRectifiableFlatCosts hr
  refine le_antisymm ?_ (le_csInf hNonempty hLower)
  rw [hInf]
  exact le_csInf hD fun _ hr => csInf_le ⟨_, hLower⟩ (hSub hr)

end MinMax.FlatTorus
