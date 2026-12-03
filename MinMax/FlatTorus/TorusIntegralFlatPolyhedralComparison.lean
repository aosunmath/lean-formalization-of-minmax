import MinMax.FlatTorus.TorusIntegerFlatPresentations
import MinMax.FlatTorus.TorusShortSegmentCoefficients

/-! # Equality of the flat costs on polyhedral torus chains -/

namespace MinMax.FlatTorus

open MeasureTheory Set UniformSpace

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem exists_rectifiablePresentation_shortSegment (P : ShortTorusSegment basis) :
    ∃ R : TorusIntegerRectifiableOne basis, R.toVectorMeasure = P.vectorMeasure ∧
      R.modTwoClass = (torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩ :
        TorusAmbientFlatChains basis) := by
  let γ : EmbeddedTorusArc basis := ⟨_, _, torusSegmentPath basis P.start P.finish, P.start, rfl, _,
    lipschitzWith_torusSegmentPath P.start P.finish,
    injective_torusSegmentPath_of_length_lt_systole P.start P.finish P.start_ne_finish P.short⟩
  let U : torusPolyhedralOneChains basis := ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩
  let W : torusArcGeneratedOneChains basis := ⟨U.val, arcGeneratedMeasure_of_torusPolyhedralOneChain U⟩
  obtain ⟨R, hMeasure, hClass⟩ := TorusIntegerRectifiableOne.exists_of_embeddedArc γ W rfl
  rw [torusArcGeneratedInAmbientCompletion_polyhedral] at hClass
  exact ⟨R, hMeasure, hClass⟩

theorem torusPolyhedralOneChains_le_integerRectifiable :
    torusPolyhedralOneChains basis ≤ torusIntegerRectifiableOneMeasures basis := by
  rw [← closure_range_shortTorusSegment_eq]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨P, rfl⟩
  obtain ⟨R, hR, _⟩ := exists_rectifiablePresentation_shortSegment P
  exact ⟨R, hR⟩

private noncomputable def polyhedralOneRectifiableInclusion (basis : LatticeBasis) :
    torusPolyhedralOneChains basis →+ torusIntegerRectifiableOneMeasures basis :=
  AddSubgroup.inclusion torusPolyhedralOneChains_le_integerRectifiable

private theorem reduction_polyhedralOneRectifiableInclusion (U : torusPolyhedralOneChains basis) :
    torusIntegerRectifiableOneReduction basis (polyhedralOneRectifiableInclusion basis U) =
      (torusPolyhedralOneChainModTwo basis U : TorusAmbientFlatChains basis) := by
  let A := (torusIntegerRectifiableOneReduction basis).comp (polyhedralOneRectifiableInclusion basis)
  let B : torusPolyhedralOneChains basis →+ TorusAmbientFlatChains basis :=
    { toFun := fun U => (torusPolyhedralOneChainModTwo basis U : TorusAmbientFlatChains basis)
      map_zero' := by simp only [map_zero, Completion.coe_zero]
      map_add' := fun U V => by rw [map_add, Completion.coe_add] }
  let P (S : ShortTorusSegment basis) : torusPolyhedralOneChains basis := ⟨S.vectorMeasure, S.vectorMeasure_mem_polyhedral⟩
  have hP (S : ShortTorusSegment basis) : A (P S) = B (P S) := by
    obtain ⟨R, hMeasure, hClass⟩ := exists_rectifiablePresentation_shortSegment S
    have h := show polyhedralOneRectifiableInclusion basis (P S) = R.toRectifiableMeasure from
      Subtype.ext hMeasure.symm
    change torusIntegerRectifiableOneReduction basis (polyhedralOneRectifiableInclusion basis (P S)) = _
    rw [h, torusIntegerRectifiableOneReduction_of_presentation]
    exact hClass
  obtain ⟨c, hc⟩ := exists_shortTorusSegment_coefficients U
  have hU : U = ∑ S ∈ c.support, c S • P S := by
    apply Subtype.ext
    change U.val = (torusPolyhedralOneChains basis).subtype (∑ S ∈ c.support, c S • P S)
    rw [map_sum (torusPolyhedralOneChains basis).subtype]
    simp only [map_zsmul]
    exact hc
  change A U = B U
  rw [hU, map_sum, map_sum]
  exact Finset.sum_congr rfl fun S _ => by rw [map_zsmul, map_zsmul, hP]

/-- View an oriented polyhedral chain as a rectifiable remainder with zero filling. -/
noncomputable def torusPolyhedralFlatPresentation :
    torusPolyhedralOneChains basis →+ TorusIntegerFlatPresentation basis where
  toFun U := (polyhedralOneRectifiableInclusion basis U, 0)
  map_zero' := Prod.ext (map_zero (polyhedralOneRectifiableInclusion basis)) rfl
  map_add' U V := Prod.ext (map_add (polyhedralOneRectifiableInclusion basis) U V) (zero_add _).symm

set_option maxHeartbeats 800000 in
private theorem mk_torusPolyhedralFlatPresentation_even {U : torusPolyhedralOneChains basis}
    (hU : U ∈ evenTorusPolyhedralOneChains basis) :
    (QuotientAddGroup.mk (torusPolyhedralFlatPresentation U) : TorusIntegralFlatOneModTwo basis) = 0 := by
  obtain ⟨V, hV⟩ := hU
  apply (QuotientAddGroup.eq_zero_iff (torusPolyhedralFlatPresentation U)).mpr
  apply (mem_torusEvenFlatPresentationRelations _).mpr
  refine ⟨torusPolyhedralFlatPresentation V, ?_⟩
  change (2 : ℕ) • V = U at hV
  rw [← map_nsmul torusPolyhedralFlatPresentation, hV]

/-- A mod-two polyhedral chain defines a class of integral-flat presentations. -/
noncomputable def torusPolyhedralToIntegralFlatOne (basis : LatticeBasis) :
    TorusPolyhedralOneChainsModTwo basis →+ TorusIntegralFlatOneModTwo basis :=
  QuotientAddGroup.lift _
    ((QuotientAddGroup.mk' _).comp torusPolyhedralFlatPresentation)
    (fun _ hU => mk_torusPolyhedralFlatPresentation_even hU)

@[simp] theorem torusPolyhedralToIntegralFlatOne_mk (U : torusPolyhedralOneChains basis) :
    torusPolyhedralToIntegralFlatOne basis (torusPolyhedralOneChainModTwo basis U) =
      QuotientAddGroup.mk (torusPolyhedralFlatPresentation U) := rfl

theorem torusIntegralFlatOneAmbientComparison_polyhedral (x : TorusPolyhedralOneChainsModTwo basis) :
    torusIntegralFlatOneAmbientComparison basis (torusPolyhedralToIntegralFlatOne basis x) =
      (x : TorusAmbientFlatChains basis) := by
  obtain ⟨U, hU⟩ := QuotientAddGroup.mk_surjective x
  change torusPolyhedralOneChainModTwo basis U = x at hU
  rw [← hU, torusPolyhedralToIntegralFlatOne_mk, torusIntegralFlatOneAmbientComparison_mk]
  change torusIntegerRectifiableOneReduction basis (polyhedralOneRectifiableInclusion basis U) +
      torusIntegerDensityAmbientBoundary basis 0 = _
  rw [map_zero, add_zero, reduction_polyhedralOneRectifiableInclusion]

private theorem mk_torusPolyhedralFlatPresentation_add_boundary
    (U : torusPolyhedralOneChains basis) (v : torusPolyhedralDensities basis) :
    let f : torusIntegerAreaDensities basis := ⟨v.val, ae_integer_of_mem_torusPolyhedralDensities v.property⟩
    (QuotientAddGroup.mk (torusPolyhedralFlatPresentation (U + torusPolyhedralBoundary basis v)) :
      TorusIntegralFlatOneModTwo basis) = QuotientAddGroup.mk (polyhedralOneRectifiableInclusion basis U, f) := by
  intro f
  apply torusIntegralFlatOne_mk_eq_of_eval_eq
  funext ω
  change vectorMeasureOneFormEval (U.val + (torusPolyhedralBoundary basis v).val) ω.val +
      areaDensityBoundary ω.val ω.property 0 =
    vectorMeasureOneFormEval U.val ω.val + areaDensityBoundary ω.val ω.property v.val
  rw [map_zero, add_zero, vectorMeasureOneFormEval_add _ _ ω.val.continuous.measurable ω.val.norm_coe_le_norm,
    torusPolyhedralBoundary_apply]

/-- All costs of presenting a given integral-flat mod-two chain as a
rectifiable remainder and an integer filling. -/
noncomputable def torusIntegralFlatOneCosts (x : TorusIntegralFlatOneModTwo basis) : Set ℝ :=
  {r | ∃ P : TorusIntegerFlatPresentation basis, QuotientAddGroup.mk P = x ∧
    r = P.1.val.variation.real univ + ‖P.2.val‖}

/-- The flat infimum computed with integer rectifiable remainders and
integer area densities equals the polyhedral flat norm on polyhedral chains. -/
theorem sInf_torusIntegralFlatOneCosts_polyhedral (x : TorusPolyhedralOneChainsModTwo basis) :
    sInf (torusIntegralFlatOneCosts (torusPolyhedralToIntegralFlatOne basis x)) = ‖x‖ := by
  let C := torusIntegralFlatOneCosts (torusPolyhedralToIntegralFlatOne basis x)
  let D := torusPolyhedralOneChainFlatCosts x
  have hLower (r : ℝ) (hr : r ∈ C) : ‖x‖ ≤ r := by
    obtain ⟨P, hP, rfl⟩ := hr
    rw [← Completion.norm_coe, ← torusIntegralFlatOneAmbientComparison_polyhedral, ← hP]
    exact norm_torusIntegralFlatOneAmbientComparison_mk_le P
  have hSub : D ⊆ C := by
    rintro r ⟨U, v, hEq, rfl⟩
    let f : torusIntegerAreaDensities basis := ⟨v.val, ae_integer_of_mem_torusPolyhedralDensities v.property⟩
    refine ⟨(polyhedralOneRectifiableInclusion basis U, f), ?_, rfl⟩
    rw [hEq]
    change _ = QuotientAddGroup.mk (torusPolyhedralFlatPresentation (U + torusPolyhedralBoundary basis v))
    exact (mk_torusPolyhedralFlatPresentation_add_boundary U v).symm
  have hD : D.Nonempty := by
    obtain ⟨U, hU⟩ := QuotientAddGroup.mk_surjective x
    change torusPolyhedralOneChainModTwo basis U = x at hU
    exact ⟨_, U, 0, by simpa only [map_zero, add_zero] using hU.symm, rfl⟩
  refine le_antisymm ?_ (le_csInf (hD.mono hSub) hLower)
  change sInf C ≤ sInf D
  exact le_csInf hD fun _ hr => csInf_le ⟨_, hLower⟩ (hSub hr)

end MinMax.FlatTorus
