import MinMax.FlatTorus.TorusIntegerDensityAmbientBoundary
import MinMax.FlatTorus.TorusIntegerRectifiableGroup

/-! # Integer flat presentations and their mod-two classes -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A one-dimensional flat presentation is a rectifiable remainder plus
the distributional boundary of an integrable integer density. -/
abbrev TorusIntegerFlatPresentation (basis : LatticeBasis) :=
  torusIntegerRectifiableOneMeasures basis × torusIntegerAreaDensities basis

/-- Test a flat presentation against a smooth torus one-form. -/
noncomputable def torusIntegerFlatPresentationEval (basis : LatticeBasis) :
    TorusIntegerFlatPresentation basis →+ (SmoothTorusOneForm basis → ℝ) where
  toFun P ω := vectorMeasureOneFormEval P.1.val ω.val + areaDensityBoundary ω.val ω.property P.2.val
  map_zero' := by
    funext ω
    change vectorMeasureOneFormEval 0 ω.val + areaDensityBoundary ω.val ω.property 0 = 0
    rw [vectorMeasureOneFormEval_zero, map_zero, add_zero]
  map_add' P Q := by
    funext ω
    change vectorMeasureOneFormEval (P.1.val + Q.1.val) ω.val + areaDensityBoundary ω.val ω.property
        (P.2.val + Q.2.val) =
      (vectorMeasureOneFormEval P.1.val ω.val + areaDensityBoundary ω.val ω.property P.2.val) +
      (vectorMeasureOneFormEval Q.1.val ω.val + areaDensityBoundary ω.val ω.property Q.2.val)
    rw [vectorMeasureOneFormEval_add _ _ ω.val.continuous.measurable ω.val.norm_coe_le_norm, map_add]
    abel

/-- Reduce the remainder and the filling boundary of a flat presentation
in the mod-two ambient completion. -/
noncomputable def torusIntegerFlatPresentationReduction (basis : LatticeBasis) :
    TorusIntegerFlatPresentation basis →+ TorusAmbientFlatChains basis :=
  (torusIntegerRectifiableOneReduction basis).comp (AddMonoidHom.fst _ _) +
    (torusIntegerDensityAmbientBoundary basis).comp (AddMonoidHom.snd _ _)

theorem torusIntegerFlatPresentationReduction_eq_zero_of_eval_eq_zero
    {P : TorusIntegerFlatPresentation basis} (hP : torusIntegerFlatPresentationEval basis P = 0) :
    torusIntegerFlatPresentationReduction basis P = 0 := by
  obtain ⟨R, hR⟩ := P.1.property
  have hMeasure : R.toRectifiableMeasure = P.1 := Subtype.ext hR
  have hBoundary (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property (-P.2).val =
      vectorMeasureOneFormEval R.toVectorMeasure ω.val := by
    have h := congrFun hP ω
    change vectorMeasureOneFormEval P.1.val ω.val + areaDensityBoundary ω.val ω.property P.2.val = 0 at h
    change areaDensityBoundary ω.val ω.property (-P.2.val) = _
    rw [map_neg, hR]
    linarith only [h]
  have hEq : torusIntegerRectifiableOneReduction basis P.1 = torusIntegerDensityAmbientBoundary basis (-P.2) := by
    rw [← hMeasure, torusIntegerRectifiableOneReduction_of_presentation]
    exact R.modTwoClass_eq_integerDensityAmbientBoundary _ hBoundary
  change torusIntegerRectifiableOneReduction basis P.1 + torusIntegerDensityAmbientBoundary basis P.2 = 0
  rw [hEq, map_neg, neg_add_cancel]

/-- Two presentations that differ by an even flat current have the same
ambient reduction. The relation is tested directly on smooth forms. -/
theorem torusIntegerFlatPresentationReduction_eq_of_even_difference
    (P Q H : TorusIntegerFlatPresentation basis)
    (h : torusIntegerFlatPresentationEval basis (P - Q) = torusIntegerFlatPresentationEval basis (2 • H)) :
    torusIntegerFlatPresentationReduction basis P = torusIntegerFlatPresentationReduction basis Q := by
  have hZero : torusIntegerFlatPresentationEval basis (P - Q - 2 • H) = 0 := by rw [map_sub, h, sub_self]
  have hM := torusIntegerFlatPresentationReduction_eq_zero_of_eval_eq_zero hZero
  rw [map_sub, map_sub, map_nsmul, two_nsmul, torusAmbientFlatChains_add_self, sub_zero] at hM
  exact sub_eq_zero.mp hM

/-- Flat presentations whose evaluations are twice those of an integer
flat presentation. This relation also identifies presentations of zero. -/
noncomputable def torusEvenFlatPresentationRelations (basis : LatticeBasis) : AddSubgroup (TorusIntegerFlatPresentation basis) :=
  ((torusIntegerFlatPresentationEval basis).comp
      (nsmulAddMonoidHom (2 : ℕ))).range.comap (torusIntegerFlatPresentationEval basis)

theorem mem_torusEvenFlatPresentationRelations (P : TorusIntegerFlatPresentation basis) :
    P ∈ torusEvenFlatPresentationRelations basis ↔ ∃ H : TorusIntegerFlatPresentation basis,
      torusIntegerFlatPresentationEval basis ((2 : ℕ) • H) = torusIntegerFlatPresentationEval basis P := by
  simp only [torusEvenFlatPresentationRelations, AddSubgroup.mem_comap, AddMonoidHom.mem_range,
    AddMonoidHom.comp_apply, nsmulAddMonoidHom_apply]

/-- Mod-two integral-flat one-chains presented on the torus by a rectifiable
remainder and an integer area density. -/
abbrev TorusIntegralFlatOneModTwo (basis : LatticeBasis) :=
  TorusIntegerFlatPresentation basis ⧸ torusEvenFlatPresentationRelations basis

/-- Equal evaluations on smooth forms give equal classes of flat presentations. -/
theorem torusIntegralFlatOne_mk_eq_of_eval_eq (P Q : TorusIntegerFlatPresentation basis)
    (h : torusIntegerFlatPresentationEval basis P = torusIntegerFlatPresentationEval basis Q) :
    (QuotientAddGroup.mk P : TorusIntegralFlatOneModTwo basis) = QuotientAddGroup.mk Q := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact (mem_torusEvenFlatPresentationRelations (P - Q)).mpr
    ⟨0, by rw [nsmul_zero, map_zero, map_sub, h, sub_self]⟩

set_option maxHeartbeats 1200000 in
/-- The comparison from the quotient of flat presentations to the ambient
polyhedral completion. -/
noncomputable def torusIntegralFlatOneAmbientComparison (basis : LatticeBasis) :
    TorusIntegralFlatOneModTwo basis →+ TorusAmbientFlatChains basis := by
  refine QuotientAddGroup.lift (torusEvenFlatPresentationRelations basis) (torusIntegerFlatPresentationReduction basis) ?_
  intro P hP
  obtain ⟨H, hH⟩ := (mem_torusEvenFlatPresentationRelations P).mp hP
  change torusIntegerFlatPresentationReduction basis P = 0
  have h := torusIntegerFlatPresentationReduction_eq_of_even_difference P 0 H (by simpa only [sub_zero] using hH.symm)
  simpa only [map_zero] using h

@[simp] theorem torusIntegralFlatOneAmbientComparison_mk (P : TorusIntegerFlatPresentation basis) :
    torusIntegralFlatOneAmbientComparison basis (QuotientAddGroup.mk P) = torusIntegerFlatPresentationReduction basis P :=
  rfl

/-- Every rectifiable remainder and integer filling bound the ambient flat
norm by their total mass. -/
theorem norm_torusIntegralFlatOneAmbientComparison_mk_le (P : TorusIntegerFlatPresentation basis) :
    ‖torusIntegralFlatOneAmbientComparison basis (QuotientAddGroup.mk P)‖ ≤
      P.1.val.variation.real univ + ‖P.2.val‖ := by
  change ‖torusIntegerRectifiableOneReduction basis P.1 + torusIntegerDensityAmbientBoundary basis P.2‖ ≤ _
  exact (norm_add_le _ _).trans (add_le_add (norm_torusIntegerRectifiableOneReduction_le_mass P.1)
    (norm_torusIntegerDensityAmbientBoundary_le P.2))

end MinMax.FlatTorus
