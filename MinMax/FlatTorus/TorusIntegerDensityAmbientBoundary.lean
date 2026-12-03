import MinMax.FlatTorus.TorusAmbientIndicatorAddition
import MinMax.FlatTorus.TorusIntegerBoundaryCarrierCompatibility
import MinMax.FlatTorus.TorusIntegerRectifiableOne

/-! # Ambient mod-two boundaries of integer area densities -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Integer-valued integrable area densities on a flat torus. -/
def torusIntegerAreaDensities (basis : LatticeBasis) : AddSubgroup (Lp ℝ 1 (latticeArea basis)) where
  carrier := {u | ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℝ 1 (latticeArea basis)] with q hq
    exact ⟨0, by simpa only [Int.cast_zero, Pi.zero_apply] using hq⟩
  add_mem' hu hv := ae_integerDensity_add hu hv
  neg_mem' hu := ae_integerDensity_neg hu

/-- The mod-two boundary depends additively on the binary reduction of an
integer area density, including densities whose boundary has infinite mass. -/
noncomputable def torusIntegerDensityAmbientBoundary (basis : LatticeBasis) :
    torusIntegerAreaDensities basis →+ TorusAmbientFlatChains basis where
  toFun u := torusIndicatorBoundaryInAmbientCompletion basis
    (IndicatorFilling.project _ (densityParityFilling u.val u.property))
  map_zero' := by
    let f := densityParityFilling (0 : torusIntegerAreaDensities basis).val (0 : torusIntegerAreaDensities basis).property
    have hf : f.val = 0 := densityParity_zero
    have hBound := norm_torusIndicatorBoundaryInAmbientCompletion_le_area f
    rw [hf, norm_zero] at hBound
    exact norm_eq_zero.mp (le_antisymm hBound (norm_nonneg _))
  map_add' u v := by
    let f := densityParityFilling u.val u.property
    let g := densityParityFilling v.val v.property
    let h := densityParityFilling (u + v).val (u + v).property
    have hEq : h = torusFillingSymmetricDifference f g := by
      apply Subtype.ext
      rw [torusFillingSymmetricDifference_val_eq_densityParity_add]
      exact (densityParity_add_parities u.val v.val u.property v.property).symm
    change torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ h) = _
    rw [hEq, torusIndicatorBoundaryInAmbientCompletion_symmDiff]

theorem norm_torusIntegerDensityAmbientBoundary_le (u : torusIntegerAreaDensities basis) :
    ‖torusIntegerDensityAmbientBoundary basis u‖ ≤ ‖u.val‖ :=
  (norm_torusIndicatorBoundaryInAmbientCompletion_le_area (densityParityFilling u.val u.property)).trans
    (norm_densityParity_le u.val)

/-- The mod-two class of a rectifiable measure which is a distributional
boundary agrees with the ambient boundary of the binary filling. -/
theorem TorusIntegerRectifiableOne.modTwoClass_eq_integerDensityAmbientBoundary
    (R : TorusIntegerRectifiableOne basis) (u : torusIntegerAreaDensities basis)
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval R.toVectorMeasure ω.val) :
    R.modTwoClass = torusIntegerDensityAmbientBoundary basis u := by
  have h := hasTorusRectifiableCarrierClass_oddMultiplicity_of_areaIntegerDensityBoundary
    u.val u.property R.toVectorMeasure hU R.measurableSet_carrier R.measurable_multiplicity
    R.variation_toVectorMeasure
  exact R.modTwoClass_spec.unique R.length_oddCarrier_lt_top h

end MinMax.FlatTorus
