import MinMax.FlatTorus.TorusIntegerDensityRectifiableBoundary
import MinMax.FlatTorus.TorusIntegerFlatPresentations

/-! # Parity agreement of rectifiable representatives of an integral-flat class -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped symmDiff

variable {basis : LatticeBasis}

private noncomputable def rectifiableOneEval (basis : LatticeBasis) :
    torusIntegerRectifiableOneMeasures basis →+ (SmoothTorusOneForm basis → ℝ) :=
  (torusIntegerFlatPresentationEval basis).comp
    (AddMonoidHom.inl (torusIntegerRectifiableOneMeasures basis) (torusIntegerAreaDensities basis))

private theorem rectifiableOneEval_apply (R : torusIntegerRectifiableOneMeasures basis) (ω : SmoothTorusOneForm basis) :
    rectifiableOneEval basis R ω = vectorMeasureOneFormEval R.val ω.val := by
  change vectorMeasureOneFormEval R.val ω.val + areaDensityBoundary ω.val ω.property 0 = _
  rw [map_zero, add_zero]

/-- If two rectifiable measures represent the same mod-two integral-flat
class, their oriented difference is twice an integer rectifiable measure. -/
theorem exists_half_rectifiable_sub_of_integralFlatOne_eq (R Q : torusIntegerRectifiableOneMeasures basis)
    (hEq : ((QuotientAddGroup.mk (R, 0)) : TorusIntegralFlatOneModTwo basis) = QuotientAddGroup.mk (Q, 0)) :
    ∃ W : torusIntegerRectifiableOneMeasures basis, R - Q = (2 : ℕ) • W := by
  obtain ⟨H, hH⟩ := (mem_torusEvenFlatPresentationRelations ((R, 0) - (Q, 0))).mp
    (QuotientAddGroup.eq_iff_sub_mem.mp hEq)
  let S : torusIntegerRectifiableOneMeasures basis := R - Q - (2 : ℕ) • H.1
  let U : VectorMeasure (Torus basis) Plane := ((1 / 2 : ℝ)) • S.val
  have hU (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property H.2.val = vectorMeasureOneFormEval U ω.val := by
    have h := congrFun hH ω
    rw [map_nsmul (torusIntegerFlatPresentationEval basis), map_sub (torusIntegerFlatPresentationEval basis),
      two_nsmul, Pi.add_apply, Pi.sub_apply] at h
    change (vectorMeasureOneFormEval H.1.val ω.val + areaDensityBoundary ω.val ω.property H.2.val) +
      (vectorMeasureOneFormEval H.1.val ω.val + areaDensityBoundary ω.val ω.property H.2.val) =
      rectifiableOneEval basis R ω - rectifiableOneEval basis Q ω at h
    have hEval := congrFun (show rectifiableOneEval basis S =
        rectifiableOneEval basis R - rectifiableOneEval basis Q - (2 : ℕ) • rectifiableOneEval basis H.1 from by
      rw [show S = R - Q - (2 : ℕ) • H.1 from rfl, map_sub, map_sub, map_nsmul]) ω
    rw [two_nsmul, Pi.sub_apply, Pi.sub_apply, Pi.add_apply] at hEval
    simp only [rectifiableOneEval_apply] at hEval h
    change _ = vectorMeasureOneFormEval ((1 / 2 : ℝ) • S.val) ω.val
    rw [vectorMeasureOneFormEval_smul]
    linarith only [h, hEval]
  obtain ⟨B, hB⟩ := exists_integerRectifiableOne_of_areaIntegerDensityBoundary H.2.val H.2.property U hU
  refine ⟨H.1 + B.toRectifiableMeasure, ?_⟩
  apply Subtype.ext
  change R.val - Q.val = (2 : ℕ) • (H.1.val + B.toVectorMeasure)
  rw [hB, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_add, smul_smul]
  have hTwo : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have hScale : (2 : ℝ) • H.1.val = (2 : ℕ) • H.1.val := by
    simpa only [Nat.cast_ofNat] using Nat.cast_smul_eq_nsmul ℝ 2 H.1.val
  rw [hTwo, one_smul, hScale]
  change R.val - Q.val = (2 : ℕ) • H.1.val + (R.val - Q.val - (2 : ℕ) • H.1.val)
  abel

/-- The odd carriers of two rectifiable representatives of the same mod-two
integral-flat class agree up to one-dimensional Hausdorff measure zero. -/
theorem oddCarrier_ae_eq_of_integralFlatOne_eq (R Q : TorusIntegerRectifiableOne basis)
    (hEq : ((QuotientAddGroup.mk (R.toRectifiableMeasure, 0)) : TorusIntegralFlatOneModTwo basis) =
      QuotientAddGroup.mk (Q.toRectifiableMeasure, 0)) :
    R.oddCarrier =ᵐ[(μH[1] : Measure (Torus basis))] Q.oddCarrier := by
  obtain ⟨U, hU⟩ := exists_half_rectifiable_sub_of_integralFlatOne_eq R.toRectifiableMeasure Q.toRectifiableMeasure hEq
  obtain ⟨W, hW⟩ := U.property
  obtain ⟨E, hE, hEOdd, _⟩ := W.exists_add W
  have hE0 : E.oddCarrier = ∅ := hEOdd.trans (symmDiff_self W.oddCarrier)
  obtain ⟨P, hP, hPOdd, _⟩ := Q.exists_add E
  have hOdd : P.oddCarrier = Q.oddCarrier := by simp [hPOdd, hE0]
  have hU' := congrArg Subtype.val hU
  change R.toVectorMeasure - Q.toVectorMeasure = (2 : ℕ) • U.val at hU'
  have hR : R.toVectorMeasure = P.toVectorMeasure := by
    rw [hP, hE, hW]
    rw [two_nsmul] at hU'
    exact sub_eq_iff_eq_add'.mp hU'
  rw [← hOdd]
  exact R.oddCarrier_ae_eq_of_variation_eq P (congrArg VectorMeasure.variation hR)

end MinMax.FlatTorus
