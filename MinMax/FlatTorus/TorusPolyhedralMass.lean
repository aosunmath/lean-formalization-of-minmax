import MinMax.FlatTorus.TorusPolyhedralModTwo
import MinMax.FlatTorus.TorusParityMass

/-! # Least variation in a mod-two polyhedral boundary class -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

theorem densityParity_mem_torusPolyhedralDensities (u : torusPolyhedralDensities basis) :
    densityParity u.val ∈ torusPolyhedralDensities basis := by
  obtain ⟨w, hw⟩ := exists_torusPolyhedralDensity_int_map u (fun k => k % 2)
  have he : densityParity u.val = w.val := by
    apply Lp.ext
    filter_upwards [hw, coeFn_densityParity u.val, ae_integer_of_mem_torusPolyhedralDensities u.property]
      with q hW hP hQ
    obtain ⟨k, hk⟩ := hQ
    rw [hW, hP, hk, Int.floor_intCast, densityParityValue_intCast]
  rw [he]
  exact w.property

/-- The parity indicator itself admits a projected polyhedral representation. -/
noncomputable def torusPolyhedralParityDensity (u : torusPolyhedralDensities basis) :
    torusPolyhedralDensities basis :=
  ⟨densityParity u.val, densityParity_mem_torusPolyhedralDensities u⟩

theorem torusPolyhedralParity_parityDensity (u : torusPolyhedralDensities basis) :
    torusPolyhedralParity (torusPolyhedralParityDensity u) = torusPolyhedralParity u := by
  unfold torusPolyhedralParity
  congr 1
  apply Subtype.ext
  exact densityParity_eq_of_indicator (densityParityFilling u.val
    (ae_integer_of_mem_torusPolyhedralDensities u.property))

theorem variation_torusPolyhedralParityBoundary_eq_of_parity_eq (u v : torusPolyhedralDensities basis)
    (h : torusPolyhedralParity u = torusPolyhedralParity v) :
    (torusPolyhedralBoundary basis (torusPolyhedralParityDensity u)).val.variation =
      (torusPolyhedralBoundary basis (torusPolyhedralParityDensity v)).val.variation := by
  let f := densityParityFilling u.val (ae_integer_of_mem_torusPolyhedralDensities u.property)
  let g := densityParityFilling v.val (ae_integer_of_mem_torusPolyhedralDensities v.property)
  let U := torusPolyhedralBoundary basis (torusPolyhedralParityDensity u)
  let V := torusPolyhedralBoundary basis (torusPolyhedralParityDensity v)
  have hU (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property f.val = vectorMeasureOneFormEval U.val ω.val :=
    torusPolyhedralBoundary_apply (torusPolyhedralParityDensity u) ω
  have hV (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property g.val = vectorMeasureOneFormEval V.val ω.val :=
    torusPolyhedralBoundary_apply (torusPolyhedralParityDensity v) ω
  change U.val.variation = V.val.variation
  rcases (IndicatorFilling.project_eq_iff (latticeArea basis)).mp h with hEq | hEq
  · change f = g at hEq
    have hMeasure : U.val = V.val := by
      apply torusVectorMeasure_ext_of_smooth_tests
      intro ω hω
      rw [← hU ⟨ω, hω⟩, ← hV ⟨ω, hω⟩, hEq]
    rw [hMeasure]
  · change f = IndicatorFilling.complement (latticeArea basis) g at hEq
    have hMeasure : U.val = -V.val := by
      apply torusVectorMeasure_ext_of_smooth_tests
      intro ω hω
      rw [← hU ⟨ω, hω⟩, hEq, areaDensityBoundary_complement g ⟨ω, hω⟩, hV ⟨ω, hω⟩,
        vectorMeasureOneFormEval_neg]
    rw [hMeasure, VectorMeasure.variation_neg]

/-- Every mod-two polyhedral boundary class has an oriented representative
whose variation measure is least among all its oriented polyhedral lifts.
The total mass of this representative is the parity filling perimeter. -/
theorem exists_leastVariation_torusPolyhedralBoundary (Z : TorusPolyhedralBoundariesModTwo basis) :
    ∃ U : TorusPolyhedralBoundaries basis,
      QuotientAddGroup.mk U = Z ∧
      U.val.val.variation univ = torusIndicatorClassPerimeter (torusParityOfPolyhedralBoundary Z) ∧
      ∀ V : TorusPolyhedralBoundaries basis, QuotientAddGroup.mk V = Z → U.val.val.variation ≤ V.val.val.variation := by
  obtain ⟨R, rfl⟩ := QuotientAddGroup.mk_surjective Z
  let u := R.property.choose
  let w := torusPolyhedralParityDensity u
  let U : TorusPolyhedralBoundaries basis := ⟨torusPolyhedralBoundary basis w, ⟨w, rfl⟩⟩
  have hR : torusParityOfPolyhedralBoundary (QuotientAddGroup.mk R) = torusPolyhedralParity u := rfl
  have hMk : (QuotientAddGroup.mk U : TorusPolyhedralBoundariesModTwo basis) = QuotientAddGroup.mk R := by
    apply torusParityOfPolyhedralBoundary_injective
    rw [hR]
    exact (torusParityOfPolyhedralBoundary_mk_boundary w).trans (torusPolyhedralParity_parityDensity u)
  refine ⟨U, hMk, ?_, ?_⟩
  · rw [hR]
    change U.val.val.variation univ = torusAreaDensityPerimeter (densityParity u.val)
    exact (torusAreaDensityPerimeter_eq_variation_univ _ _ (torusPolyhedralBoundary_apply w)).symm
  · intro V hV
    let v := V.property.choose
    have hp : torusPolyhedralParity u = torusPolyhedralParity v :=
      congrArg torusParityOfPolyhedralBoundary hV.symm
    change (torusPolyhedralBoundary basis w).val.variation ≤ V.val.val.variation
    rw [variation_torusPolyhedralParityBoundary_eq_of_parity_eq u v hp, ← V.property.choose_spec]
    exact torusAreaDensityParityBoundary_variation_le v.val (torusPolyhedralBoundary basis v).val
      (torusPolyhedralBoundary basis (torusPolyhedralParityDensity v)).val
      (torusPolyhedralBoundary_apply v) (torusPolyhedralBoundary_apply (torusPolyhedralParityDensity v))

end MinMax.FlatTorus
