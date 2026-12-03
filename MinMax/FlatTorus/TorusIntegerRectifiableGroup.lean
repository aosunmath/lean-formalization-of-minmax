import MinMax.FlatTorus.TorusIntegerRectifiableOne
import MinMax.FlatTorus.TorusEmbeddedGraphCover

/-! # Integer rectifiable torus measures and reduction modulo two -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem TorusIntegerRectifiableOne.exists_zero :
    ∃ R : TorusIntegerRectifiableOne basis, R.toVectorMeasure = 0 ∧ R.modTwoClass = 0 := by
  obtain ⟨γ⟩ := nonempty_embeddedTorusArc basis
  let S : Set (Torus basis) := ∅
  have hRect : TorusArcRectifiableCarrier S := ⟨fun _ => γ, by simp [S]⟩
  obtain ⟨v, hv⟩ := hRect.exists_rectifiableOrientation MeasurableSet.empty
  let R : TorusIntegerRectifiableOne basis :=
    ⟨S, MeasurableSet.empty, by simp [S], hRect, fun _ => 0, measurable_const, v, hv, by simp⟩
  have hOdd : R.oddCarrier = ∅ := by simp [R, S, TorusIntegerRectifiableOne.oddCarrier, oddMultiplicityCarrier]
  refine ⟨R, ?_, R.modTwoClass_spec.unique R.length_oddCarrier_lt_top (hOdd.symm ▸ γ.emptyCarrierClass)⟩
  simp only [R, TorusIntegerRectifiableOne.toVectorMeasure, Int.cast_zero, zero_smul]
  exact withDensityᵥ_zero

private theorem TorusIntegerRectifiableOne.exists_neg (R : TorusIntegerRectifiableOne basis) :
    ∃ Q : TorusIntegerRectifiableOne basis, Q.toVectorMeasure = -R.toVectorMeasure ∧ Q.modTwoClass = -R.modTwoClass := by
  let Q : TorusIntegerRectifiableOne basis :=
    { R with
      multiplicity := fun q => -R.multiplicity q
      measurable_multiplicity := R.measurable_multiplicity.neg
      integrable := by simpa only [Int.cast_neg, neg_smul, Pi.neg_def] using R.integrable.neg }
  have hOdd : Q.oddCarrier = R.oddCarrier := oddMultiplicityCarrier_neg _ _
  refine ⟨Q, ?_, ?_⟩
  · simp only [Q, TorusIntegerRectifiableOne.toVectorMeasure, Int.cast_neg, neg_smul]
    exact withDensityᵥ_neg
  · have hNeg : -R.modTwoClass = R.modTwoClass :=
      neg_eq_iff_add_eq_zero.mpr (torusAmbientFlatChains_add_self _)
    rw [hNeg]
    exact Q.modTwoClass_spec.unique Q.length_oddCarrier_lt_top (hOdd.symm ▸ R.modTwoClass_spec)

/-- The subgroup of vector measures represented by integrable integer
multiplicities along rectifiable torus carriers. -/
def torusIntegerRectifiableOneMeasures (basis : LatticeBasis) : AddSubgroup (VectorMeasure (Torus basis) Plane) where
  carrier := range TorusIntegerRectifiableOne.toVectorMeasure
  zero_mem' := by
    obtain ⟨R, h, _⟩ := TorusIntegerRectifiableOne.exists_zero (basis := basis)
    exact ⟨R, h⟩
  add_mem' := by
    rintro _ _ ⟨R, rfl⟩ ⟨Q, rfl⟩
    obtain ⟨U, h, _, _⟩ := R.exists_add Q
    exact ⟨U, h⟩
  neg_mem' := by
    rintro _ ⟨R, rfl⟩
    obtain ⟨Q, h, _⟩ := R.exists_neg
    exact ⟨Q, h⟩

/-- The vector measure of a presentation belongs to the rectifiable subgroup. -/
noncomputable def TorusIntegerRectifiableOne.toRectifiableMeasure (R : TorusIntegerRectifiableOne basis) :
    torusIntegerRectifiableOneMeasures basis :=
  ⟨R.toVectorMeasure, ⟨R, rfl⟩⟩

instance (U : torusIntegerRectifiableOneMeasures basis) : IsFiniteMeasure U.val.variation := by
  obtain ⟨R, hR⟩ := U.property
  rw [← hR]
  infer_instance

private noncomputable def torusIntegerRectifiablePresentation (U : torusIntegerRectifiableOneMeasures basis) :
    TorusIntegerRectifiableOne basis := U.property.choose

private theorem toVectorMeasure_torusIntegerRectifiablePresentation (U : torusIntegerRectifiableOneMeasures basis) :
    (torusIntegerRectifiablePresentation U).toVectorMeasure = U.val := U.property.choose_spec

/-- The mod-two ambient reduction of a rectifiable measure is independent
of its presentation and commutes with addition. -/
noncomputable def torusIntegerRectifiableOneReduction (basis : LatticeBasis) :
    torusIntegerRectifiableOneMeasures basis →+ TorusAmbientFlatChains basis where
  toFun U := (torusIntegerRectifiablePresentation U).modTwoClass
  map_zero' := by
    obtain ⟨R, hR, hZ⟩ := TorusIntegerRectifiableOne.exists_zero (basis := basis)
    rw [← hZ]
    apply TorusIntegerRectifiableOne.modTwoClass_eq_of_toVectorMeasure_eq
    exact (toVectorMeasure_torusIntegerRectifiablePresentation 0).trans hR.symm
  map_add' U V := by
    let R := torusIntegerRectifiablePresentation U
    let Q := torusIntegerRectifiablePresentation V
    obtain ⟨W, hW, _, hA⟩ := R.exists_add Q
    change (torusIntegerRectifiablePresentation (U + V)).modTwoClass = R.modTwoClass + Q.modTwoClass
    rw [← hA]
    apply TorusIntegerRectifiableOne.modTwoClass_eq_of_toVectorMeasure_eq
    rw [toVectorMeasure_torusIntegerRectifiablePresentation, hW]
    exact congrArg₂ (· + ·) (toVectorMeasure_torusIntegerRectifiablePresentation U).symm
      (toVectorMeasure_torusIntegerRectifiablePresentation V).symm

@[simp] theorem torusIntegerRectifiableOneReduction_of_presentation (R : TorusIntegerRectifiableOne basis) :
    torusIntegerRectifiableOneReduction basis R.toRectifiableMeasure = R.modTwoClass :=
  (torusIntegerRectifiablePresentation R.toRectifiableMeasure).modTwoClass_eq_of_toVectorMeasure_eq R
    (toVectorMeasure_torusIntegerRectifiablePresentation R.toRectifiableMeasure)

theorem norm_torusIntegerRectifiableOneReduction_le_mass (U : torusIntegerRectifiableOneMeasures basis) :
    ‖torusIntegerRectifiableOneReduction basis U‖ ≤ U.val.variation.real univ := by
  rw [← toVectorMeasure_torusIntegerRectifiablePresentation U]
  exact (torusIntegerRectifiablePresentation U).norm_modTwoClass_le_mass

end MinMax.FlatTorus
