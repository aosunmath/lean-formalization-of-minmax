import MinMax.FlatTorus.FlatOrbifoldCenteredRealization
import MinMax.FlatTorus.FlatOrbifoldNormalFormRealization
import MinMax.FlatTorus.FlatOrbifoldSquareQuarterTurnRealization
import MinMax.FlatTorus.FlatOrbifoldTriangularRealization
import MinMax.FlatTorus.FlatOrbifoldTypeInvariant
import Mathlib.Analysis.Complex.OperatorNorm

/-! # Realizations of the flat orbifold types by finite affine torus actions -/

namespace MinMax.FlatTorus

open Function Set AffineTorusAction

/-- A concrete realization with no nontrivial translations in the acting group. -/
structure FlatOrbifoldRealization (kind : FlatOrbifoldType) where
  GroupType : Type
  [group : Group GroupType]
  [finite : Finite GroupType]
  basis : LatticeBasis
  action : AffineTorusAction GroupType basis
  linear_injective : Injective action.linear
  normalForm : action.HasFlatOrbifoldNormalForm kind

/-- A finite reduced torus realization yields a discrete cocompact plane group
of exactly the same type. -/
theorem FlatOrbifoldRealization.exists_crystallographicGroup {kind : FlatOrbifoldType}
    (R : FlatOrbifoldRealization kind) :
    ∃ Γ : Subgroup EuclideanPlaneIsometry,
      IsDiscrete (range fun g : Γ => euclideanPlaneFrameImages g.val) ∧
      (letI := euclideanPlaneMulAction Γ; CompactSpace (MulAction.orbitRel.Quotient Γ Plane)) ∧
      EuclideanPlaneGroupHasNormalForm Γ kind := by
  let _ := R.group
  let _ := R.finite
  let A := R.action
  let _ := A.torusMulAction
  let Γ := @torusPlaneLiftGroup R.GroupType _ R.basis A.torusMulAction
  let C := A.planeLiftTorusConjugacy R.linear_injective
  have hType := C.symm.hasFlatOrbifoldNormalForm R.linear_injective Subtype.val_injective R.normalForm
  let _ := euclideanPlaneMulAction Γ
  let U := torusPlaneLiftGroupOrbitHomeomorph A.isometry_smul
  refine ⟨Γ, isDiscrete_torusPlaneLiftGroup_frameImages, ?_, R.basis,
    A.planeLift_translationVectors R.linear_injective, hType⟩
  exact ⟨by simpa only [image_univ, U.symm.surjective.range_eq] using isCompact_univ.image U.symm.continuous⟩

private theorem det_negation_plane_pos :
    0 < LinearMap.det (LinearIsometryEquiv.neg ℝ : Plane ≃ₗᵢ[ℝ] Plane).toLinearMap := by
  have h : (LinearIsometryEquiv.neg ℝ : Plane ≃ₗᵢ[ℝ] Plane).toLinearMap = (-1 : ℝ) • LinearMap.id := by
    ext x
    simp
  rw [h, LinearMap.det_smul, show Module.finrank ℝ Plane = 2 by simp [finrank_euclideanSpace]]
  simp

private theorem det_coordinate_reflection_neg :
    LinearMap.det (planeComplex.trans (Complex.conjLIE.trans planeComplex.symm)).toLinearMap < 0 := by
  have h := LinearMap.det_conj (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) planeComplex.symm.toLinearEquiv
  change LinearMap.det (planeComplex.trans (Complex.conjLIE.trans planeComplex.symm)).toLinearMap = _ at h
  rw [h, Complex.det_conjLIE]
  norm_num

private theorem det_identity_pos {G : Type*} [Group G] {b : LatticeBasis} (A : AffineTorusAction G b) :
    0 < LinearMap.det (A.linear 1).toLinearMap := by
  rw [map_one]
  change 0 < LinearMap.det (1 : Plane →ₗ[ℝ] Plane)
  rw [map_one]
  exact zero_lt_one

private theorem squareHalfTurn_linear_injective : Injective squareHalfTurnAction.linear :=
  (injective_iff_map_eq_one _).mpr fun g h => AffineTorusAction.squareHalfTurnAction_effective g h (by
    cases g with | mk g => cases g <;> rfl)

private theorem squareMirror_linear_injective : Injective squareMirrorAction.linear :=
  (injective_iff_map_eq_one _).mpr fun g h => AffineTorusAction.squareMirrorAction_effective g h (by
    cases g with | mk g => cases g <;> rfl)

private theorem squareKlein_linear_injective : Injective squareDoubleMirrorAction.linear :=
  (injective_iff_map_eq_one _).mpr fun g h => AffineTorusAction.squareDoubleMirrorAction_effective g h rfl

private theorem squareInvolution_card : Nat.card SquareInvolutionGroup = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem squareKlein_card : Nat.card SquareKleinGroup = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem squareKlein_rotationOrder : orderOf squareKleinHalfTurn = 2 :=
  orderOf_eq_prime (by decide) (by decide)

private theorem square_p1_exists : Nonempty (FlatOrbifoldRealization .p1) := by
  refine ⟨⟨TrivialGroup, squareLatticeBasis, trivialAction squareLatticeBasis,
    fun _ _ _ => Subsingleton.elim _ _, Or.inl ⟨?_, 1, AffineTorusAction.square_p1_realization⟩⟩⟩
  intro g
  rw [Subsingleton.elim g 1]
  exact det_identity_pos _

private theorem square_p2_exists : Nonempty (FlatOrbifoldRealization .p2) :=
  ⟨⟨SquareInvolutionGroup, squareLatticeBasis, squareHalfTurnAction, squareHalfTurn_linear_injective,
    squareHalfTurnAction.hasNormalForm_of_rotationGenerator det_negation_plane_pos
      AffineTorusAction.square_p2_realization.2.1 AffineTorusAction.square_p2_realization⟩⟩

private theorem square_p4_exists : Nonempty (FlatOrbifoldRealization .p4) := by
  let _ := squareQuarterTurnGroup_finite
  refine ⟨⟨SquareQuarterTurnGroup, squareLatticeBasis, squareQuarterTurnAction,
    squareQuarterTurnAction_effective, squareQuarterTurnAction.hasNormalForm_of_rotationGenerator
      ?_ square_p4_realization.2.1 square_p4_realization⟩⟩
  change 0 < LinearMap.det squareQuarterTurn.toLinearMap
  rcases det_isometry_eq_one_or_neg_one squareQuarterTurn with h | h
  · rw [h]
    exact zero_lt_one
  · have he := orderOf_isometry_of_det_neg squareQuarterTurn (show _ < 0 by rw [h]; norm_num)
    rw [squareQuarterTurn_order] at he
    omega

private theorem square_pm_exists : Nonempty (FlatOrbifoldRealization .pm) :=
  ⟨⟨SquareInvolutionGroup, squareLatticeBasis, squareMirrorAction, squareMirror_linear_injective,
    squareMirrorAction.hasNormalForm_of_reversingGenerator squareMirror_linear_injective
      (det_identity_pos _) det_coordinate_reflection_neg orderOf_one squareInvolution_card
      (Or.inr AffineTorusAction.square_pm_realization)⟩⟩

private theorem square_pg_exists : Nonempty (FlatOrbifoldRealization .pg) :=
  ⟨⟨SquareInvolutionGroup, squareLatticeBasis, squareGlideAction, squareMirror_linear_injective,
    squareGlideAction.hasNormalForm_of_reversingGenerator squareMirror_linear_injective
      (det_identity_pos _) det_coordinate_reflection_neg orderOf_one squareInvolution_card
      (Or.inr AffineTorusAction.square_pg_realization)⟩⟩

private theorem square_pmm_exists : Nonempty (FlatOrbifoldRealization .pmm) :=
  ⟨⟨SquareKleinGroup, squareLatticeBasis, squareDoubleMirrorAction, squareKlein_linear_injective,
    squareDoubleMirrorAction.hasNormalForm_of_reversingGenerator squareKlein_linear_injective
      det_negation_plane_pos det_coordinate_reflection_neg squareKlein_rotationOrder squareKlein_card
      (Or.inl AffineTorusAction.square_pmm_realization)⟩⟩

private theorem square_pmg_exists : Nonempty (FlatOrbifoldRealization .pmg) :=
  ⟨⟨SquareKleinGroup, squareLatticeBasis, squareReflectionGlideAction, squareKlein_linear_injective,
    squareReflectionGlideAction.hasNormalForm_of_reversingGenerator squareKlein_linear_injective
      det_negation_plane_pos det_coordinate_reflection_neg squareKlein_rotationOrder squareKlein_card
      (Or.inl AffineTorusAction.square_pmg_realization)⟩⟩

private theorem square_pgg_exists : Nonempty (FlatOrbifoldRealization .pgg) :=
  ⟨⟨SquareKleinGroup, squareLatticeBasis, squareDoubleGlideAction, squareKlein_linear_injective,
    squareDoubleGlideAction.hasNormalForm_of_reversingGenerator squareKlein_linear_injective
      det_negation_plane_pos det_coordinate_reflection_neg squareKlein_rotationOrder squareKlein_card
      (Or.inl AffineTorusAction.square_pgg_realization)⟩⟩

private theorem triangular_p3_exists : Nonempty (FlatOrbifoldRealization .p3) := by
  let _ := triangularThirdTurnGroup_finite
  refine ⟨⟨TriangularThirdTurnGroup, triangularLatticeBasis, triangularThirdTurnAction,
    triangularThirdTurnAction_effective, triangularThirdTurnAction.hasNormalForm_of_rotationGenerator
      ?_ triangular_p3_realization.2.1 triangular_p3_realization⟩⟩
  change 0 < LinearMap.det triangularThirdTurn.toLinearMap
  rw [triangularThirdTurn_det]
  exact zero_lt_one

private theorem triangular_p6_exists : Nonempty (FlatOrbifoldRealization .p6) := by
  let _ := triangularSixthTurnGroup_finite
  refine ⟨⟨TriangularSixthTurnGroup, triangularLatticeBasis, triangularSixthTurnAction,
    triangularSixthTurnAction_effective, triangularSixthTurnAction.hasNormalForm_of_rotationGenerator
      ?_ triangular_p6_realization.2.1 triangular_p6_realization⟩⟩
  change 0 < LinearMap.det triangularSixthTurn.toLinearMap
  rw [triangularSixthTurn, Orientation.det_rotation]
  exact zero_lt_one

end MinMax.FlatTorus
