import MinMax.FlatTorus.FlatOrbifoldCenteredRealization
import MinMax.FlatTorus.FlatOrbifoldNormalFormRealization
import MinMax.FlatTorus.FlatOrbifoldSquareQuarterTurnRealization
import MinMax.FlatTorus.FlatOrbifoldTriangularDihedralRealization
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

private theorem det_pos_of_order_ne_two (R : Plane ≃ₗᵢ[ℝ] Plane) (hOrder : orderOf R ≠ 2) :
    0 < LinearMap.det R.toLinearMap := by
  rcases det_isometry_eq_one_or_neg_one R with h | h
  · rw [h]
    exact zero_lt_one
  · exact (hOrder (orderOf_isometry_of_det_neg R (by rw [h]; norm_num))).elim

private theorem det_neg_of_not_commute_with_rotation (R S : Plane ≃ₗᵢ[ℝ] Plane)
    (hR : 0 < LinearMap.det R.toLinearMap) (hNoncommuting : R * S ≠ S * R) :
    LinearMap.det S.toLinearMap < 0 := by
  rcases det_isometry_eq_one_or_neg_one S with h | h
  · let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
    obtain ⟨r, rfl⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos hR
    obtain ⟨s, rfl⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos (show 0 < LinearMap.det S.toLinearMap by rw [h]; exact zero_lt_one)
    apply False.elim
    apply hNoncommuting
    apply LinearIsometryEquiv.ext
    intro x
    change o.rotation r (o.rotation s x) = o.rotation s (o.rotation r x)
    rw [o.rotation_rotation, o.rotation_rotation, add_comm]
  · rw [h]
    norm_num

private theorem square_p4_exists : Nonempty (FlatOrbifoldRealization .p4) := by
  let _ := squareQuarterTurnGroup_finite
  refine ⟨⟨SquareQuarterTurnGroup, squareLatticeBasis, squareQuarterTurnAction,
    squareQuarterTurnAction_effective, squareQuarterTurnAction.hasNormalForm_of_rotationGenerator
      (r := squareQuarterTurnGenerator)
      (det_pos_of_order_ne_two squareQuarterTurn (by rw [squareQuarterTurn_order]; decide))
      square_p4_realization.2.1 square_p4_realization⟩⟩

private theorem hasNormalForm_of_squareDihedralModel
    (A : AffineTorusAction (DihedralGroup 4) squareLatticeBasis) (hLin : Injective A.linear)
    {kind : FlatOrbifoldType} (hOrder : kind.rotationOrder = 4)
    (h : A.IsOtherReversingAffineNormalForm
      (squareQuarterTurnIndexEquiv (1, false)) (squareQuarterTurnIndexEquiv (0, true)) kind) :
    A.HasFlatOrbifoldNormalForm kind := by
  let r := squareQuarterTurnIndexEquiv (1, false)
  let s := squareQuarterTurnIndexEquiv (0, true)
  have hrOrder : orderOf r = 4 := DihedralGroup.orderOf_r_one
  have hr : 0 < LinearMap.det (A.linear r).toLinearMap :=
    det_pos_of_order_ne_two _ (by rw [orderOf_injective A.linear hLin, hrOrder]; decide)
  have hs : LinearMap.det (A.linear s).toLinearMap < 0 := by
    apply det_neg_of_not_commute_with_rotation (A.linear r) _ hr
    intro hCommute
    have he := hLin (show A.linear (r * s) = A.linear (s * r) by
      rw [map_mul, map_mul, hCommute])
    exact (by decide : r * s ≠ s * r) he
  exact A.hasNormalForm_of_reversingGenerator hLin hr hs (hrOrder.trans hOrder.symm)
    (by rw [hOrder]; exact DihedralGroup.nat_card) (Or.inr h)

private theorem square_p4m_exists : Nonempty (FlatOrbifoldRealization .p4m) :=
  ⟨⟨DihedralGroup 4, squareLatticeBasis, squareQuarterTurnMirrorAction,
    squareQuarterTurnMirrorAction_effective, hasNormalForm_of_squareDihedralModel
      squareQuarterTurnMirrorAction squareQuarterTurnMirrorAction_effective rfl square_p4m_realization⟩⟩

private theorem square_p4g_exists : Nonempty (FlatOrbifoldRealization .p4g) :=
  ⟨⟨DihedralGroup 4, squareLatticeBasis, squareQuarterTurnGlideAction,
    squareQuarterTurnGlideAction_effective, hasNormalForm_of_squareDihedralModel
      squareQuarterTurnGlideAction squareQuarterTurnGlideAction_effective rfl square_p4g_realization⟩⟩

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

/-- Among the reduced actions of order twelve with a reversing element, the
hexagonal mirror type is the only possibility. -/
theorem AffineTorusAction.hasNormalForm_p6m_of_card [Group G] [Finite G] {b : LatticeBasis}
    (A : AffineTorusAction G b) (hLin : Injective A.linear) (hSize : Nat.card G = 12)
    {s : G} (hs : LinearMap.det (A.linear s).toLinearMap < 0) :
    A.HasFlatOrbifoldNormalForm .p6m := by
  obtain ⟨kind, hKind, _⟩ := A.exists_unique_flatOrbifoldNormalForm_of_linear_injective hLin
  rcases hKind with ⟨hPos, _, _⟩ | ⟨r, s', hr, hs', hOrder, hCard, h⟩
  · exact ((not_lt_of_ge (hPos s).le) hs).elim
  · have hSize' := A.card_eq_two_mul_card_orientationPreserving hLin hs
    have hSix : kind.rotationOrder = 6 := by omega
    have hKind : kind = .p6m := by
      cases kind <;> first
      | rfl
      | exact False.elim (h.elim id id)
      | norm_num [FlatOrbifoldType.rotationOrder] at hSix
    subst kind
    exact Or.inr ⟨r, s', hr, hs', hOrder, hCard, h⟩

private theorem hasNormalForm_of_triangularDihedralModel
    (A : AffineTorusAction TriangularDihedralGroup triangularLatticeBasis) (hLin : Injective A.linear)
    {kind : FlatOrbifoldType} (hOrder : kind.rotationOrder = 3)
    (h : A.IsOtherReversingAffineNormalForm triangularDihedralRotation triangularDihedralReflection kind) :
    A.HasFlatOrbifoldNormalForm kind := by
  let r := triangularDihedralRotation
  let s := triangularDihedralReflection
  have hrOrder : orderOf r = 3 := orderOf_eq_prime (by decide) (by decide)
  have hr : 0 < LinearMap.det (A.linear r).toLinearMap :=
    det_pos_of_order_ne_two _ (by rw [orderOf_injective A.linear hLin, hrOrder]; decide)
  have hs : LinearMap.det (A.linear s).toLinearMap < 0 := by
    apply det_neg_of_not_commute_with_rotation (A.linear r) _ hr
    intro hCommute
    have he := hLin (show A.linear (r * s) = A.linear (s * r) by rw [map_mul, map_mul, hCommute])
    exact (by decide : r * s ≠ s * r) he
  have hCard : Nat.card TriangularDihedralGroup = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide
  exact A.hasNormalForm_of_reversingGenerator hLin hr hs (hrOrder.trans hOrder.symm)
    (by rw [hOrder, hCard]) (Or.inr h)

private theorem triangular_p3m1_exists : Nonempty (FlatOrbifoldRealization .p3m1) :=
  ⟨⟨TriangularDihedralGroup, triangularLatticeBasis, triangularNegativeSwapAction,
    triangularNegativeSwapAction_effective, hasNormalForm_of_triangularDihedralModel
      triangularNegativeSwapAction triangularNegativeSwapAction_effective rfl triangular_p3m1_realization⟩⟩

private theorem triangular_p31m_exists : Nonempty (FlatOrbifoldRealization .p31m) :=
  ⟨⟨TriangularDihedralGroup, triangularLatticeBasis, triangularSwapAction,
    triangularSwapAction_effective, hasNormalForm_of_triangularDihedralModel
      triangularSwapAction triangularSwapAction_effective rfl triangular_p31m_realization⟩⟩

private theorem triangular_p6m_exists : Nonempty (FlatOrbifoldRealization .p6m) := by
  let A := hexagonalDihedralAction
  let r : HexagonalDihedralGroup := (triangularDihedralRotation, 1)
  let s := hexagonalDihedralReflection
  have hrOrder : orderOf r = 3 := orderOf_eq_prime (by decide) (by decide)
  have hr : 0 < LinearMap.det (A.linear r).toLinearMap :=
    det_pos_of_order_ne_two _ (by rw [orderOf_injective A.linear hexagonalDihedralAction_effective, hrOrder]; decide)
  have hs : LinearMap.det (A.linear s).toLinearMap < 0 := by
    apply det_neg_of_not_commute_with_rotation (A.linear r) _ hr
    intro hCommute
    have he := hexagonalDihedralAction_effective (show A.linear (r * s) = A.linear (s * r) by
      rw [map_mul, map_mul, hCommute])
    exact (by decide : r * s ≠ s * r) he
  have hCard : Nat.card HexagonalDihedralGroup = 12 := by
    rw [Nat.card_eq_fintype_card]
    decide
  exact ⟨⟨HexagonalDihedralGroup, triangularLatticeBasis, A, hexagonalDihedralAction_effective,
    A.hasNormalForm_p6m_of_card hexagonalDihedralAction_effective hCard hs⟩⟩

/-- Each of the seventeen types is realized by a concrete finite reduced
affine action on a flat torus. -/
theorem exists_flatOrbifoldRealization (kind : FlatOrbifoldType) : Nonempty (FlatOrbifoldRealization kind) := by
  cases kind with
  | p1 => exact square_p1_exists
  | p2 => exact square_p2_exists
  | p3 => exact triangular_p3_exists
  | p4 => exact square_p4_exists
  | p6 => exact triangular_p6_exists
  | pm => exact square_pm_exists
  | cm => exact ⟨⟨Multiplicative (ZMod 2), _, centeredReflectionExample,
      centeredReflectionExample_linear_injective, centeredReflectionExample_normalForm⟩⟩
  | pg => exact square_pg_exists
  | pmm => exact square_pmm_exists
  | cmm => exact ⟨⟨RectangularReflectionGroup, _, centeredDoubleReflectionExample,
      centeredDoubleReflectionExample_linear_injective, centeredDoubleReflectionExample_normalForm⟩⟩
  | pmg => exact square_pmg_exists
  | pgg => exact square_pgg_exists
  | p3m1 => exact triangular_p3m1_exists
  | p31m => exact triangular_p31m_exists
  | p4m => exact square_p4m_exists
  | p4g => exact square_p4g_exists
  | p6m => exact triangular_p6m_exists

/-- Every named type is realized by a discrete cocompact group of Euclidean
plane isometries. -/
theorem exists_crystallographicGroup_of_flatOrbifoldType (kind : FlatOrbifoldType) :
    ∃ Γ : Subgroup EuclideanPlaneIsometry,
      IsDiscrete (range fun g : Γ => euclideanPlaneFrameImages g.val) ∧
      (letI := euclideanPlaneMulAction Γ; CompactSpace (MulAction.orbitRel.Quotient Γ Plane)) ∧
      EuclideanPlaneGroupHasNormalForm Γ kind := by
  obtain ⟨R⟩ := exists_flatOrbifoldRealization kind
  exact R.exists_crystallographicGroup

end MinMax.FlatTorus
