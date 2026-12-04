import MinMax.FlatTorus.FlatOrbifoldRotationNormalForms
import MinMax.FlatTorus.TriangularRotationLattice

/-!
# Concrete triangular-lattice affine normal forms

This module constructs the `A₂` period lattice from a genuine Euclidean
third turn.  Its finite cyclic point groups act effectively by linear
isometries and realize the rotation-only orbifold types `p3` and `p6`.
-/

namespace MinMax.FlatTorus

open Function Module

noncomputable section

private instance : Fact (finrank ℝ Plane = 2) :=
  ⟨by simp [Plane, finrank_euclideanSpace]⟩

private def triangularOrientation : Orientation ℝ Plane (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- The positive Euclidean rotation through one third of a full turn. -/
noncomputable def triangularThirdTurn : Plane ≃ₗᵢ[ℝ] Plane :=
  triangularOrientation.rotation ((2 * Real.pi / 3 : ℝ) : Real.Angle)

private theorem pow_rotation (o : Orientation ℝ Plane (Fin 2))
    (θ : Real.Angle) (n : ℕ) : o.rotation θ ^ n = o.rotation (n • θ) := by
  induction n with
  | zero => simp [LinearIsometryEquiv.one_def]
  | succ n ih =>
      rw [pow_succ, ih, succ_nsmul]
      apply LinearIsometryEquiv.ext
      intro x
      exact o.rotation_rotation _ _ x

private theorem orderOf_rotation_eq_addOrderOf
    (o : Orientation ℝ Plane (Fin 2)) (θ : Real.Angle) :
    orderOf (o.rotation θ) = addOrderOf θ := by
  change orderOf (o.rotation θ) = orderOf (Multiplicative.ofAdd θ)
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  rw [pow_rotation]
  change o.rotation (n • θ) = 1 ↔ n • θ = 0
  refine ⟨fun h => ?_, fun h => by rw [h, o.rotation_zero, LinearIsometryEquiv.one_def]⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : Plane)
  apply (o.rotation_eq_self_iff_angle_eq_zero hx _).mp
  exact congrArg (fun L : Plane ≃ₗᵢ[ℝ] Plane => L x) h

theorem triangularThirdTurn_order : orderOf triangularThirdTurn = 3 := by
  rw [triangularThirdTurn, orderOf_rotation_eq_addOrderOf]
  let _ : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  exact AddCircle.addOrderOf_period_div (by decide)

theorem triangularThirdTurn_det :
    LinearMap.det triangularThirdTurn.toLinearMap = 1 := by
  exact triangularOrientation.det_rotation _

private def triangularFirstVector : Plane :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0

private theorem triangularFirstVector_ne_zero : triangularFirstVector ≠ 0 := by
  intro h
  have := congrArg (fun p : Plane => p 0) h
  norm_num [triangularFirstVector, EuclideanSpace.basisFun_apply] at this

private theorem triangularPair_linearIndependent :
    LinearIndependent ℝ ![triangularFirstVector, triangularThirdTurn triangularFirstVector] := by
  apply linearIndependent_fin2.mpr
  refine ⟨fun h => triangularFirstVector_ne_zero (triangularThirdTurn.injective
    (h.trans triangularThirdTurn.map_zero.symm)), ?_⟩
  intro t ht
  change t • triangularThirdTurn triangularFirstVector = triangularFirstVector at ht
  have hzero : (-1 : ℝ) • triangularFirstVector +
      t • triangularThirdTurn triangularFirstVector = 0 := by
    rw [neg_one_smul, ht, neg_add_cancel]
  have hnorm := thirdTurn_pair_norm_sq triangularThirdTurn
    (by rw [triangularThirdTurn_det]; norm_num) triangularThirdTurn_order
    triangularFirstVector (-1) t
  rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0), neg_one_sq,
    neg_one_mul, sub_neg_eq_add] at hnorm
  have hpos : 0 < ‖triangularFirstVector‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr triangularFirstVector_ne_zero)
  nlinarith [sq_nonneg (t + 1 / 2)]

/-- An explicit `A₂` period basis: a unit vector and its positive third turn. -/
noncomputable def triangularLatticeBasis : LatticeBasis :=
  basisOfLinearIndependentOfCardEqFinrank triangularPair_linearIndependent
    (by simp [finrank_euclideanSpace])

@[simp] theorem triangularLatticeBasis_zero :
    triangularLatticeBasis 0 = triangularFirstVector := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) 0

@[simp] theorem triangularLatticeBasis_one :
    triangularLatticeBasis 1 = triangularThirdTurn triangularFirstVector := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) 1

theorem triangularThirdTurn_basis_zero :
    triangularThirdTurn (triangularLatticeBasis 0) = triangularLatticeBasis 1 := by
  simp

theorem triangularThirdTurn_basis_one :
    triangularThirdTurn (triangularLatticeBasis 1) =
      -(triangularLatticeBasis 0 + triangularLatticeBasis 1) := by
  rw [triangularLatticeBasis_zero, triangularLatticeBasis_one]
  exact eq_neg_of_add_eq_zero_right
    (thirdTurn_cyclotomic triangularThirdTurn
      (by rw [triangularThirdTurn_det]; norm_num) triangularThirdTurn_order triangularFirstVector)

private theorem isometry_lattice_mem_of_basis_mem
    (J : Plane ≃ₗᵢ[ℝ] Plane)
    (hJ : ∀ i, J (triangularLatticeBasis i) ∈ lattice triangularLatticeBasis)
    (z : lattice triangularLatticeBasis) :
    J (z : Plane) ∈ lattice triangularLatticeBasis := by
  refine Submodule.span_induction (p := fun x _ => J x ∈ lattice triangularLatticeBasis)
    (fun _ hx => ?_) (by simp) (fun _ _ _ _ hx hy => by simpa using add_mem hx hy)
    (fun n _ _ hx => by simpa using (lattice triangularLatticeBasis).smul_mem n hx) z.property
  obtain ⟨i, rfl⟩ := hx
  exact hJ i

theorem triangularThirdTurn_lattice_mem (z : lattice triangularLatticeBasis) :
    triangularThirdTurn (z : Plane) ∈ lattice triangularLatticeBasis := by
  apply isometry_lattice_mem_of_basis_mem triangularThirdTurn
  intro i
  fin_cases i
  · change triangularThirdTurn (triangularLatticeBasis 0) ∈ lattice triangularLatticeBasis
    rw [triangularThirdTurn_basis_zero]
    exact (latticeBasisVector triangularLatticeBasis 1).property
  · change triangularThirdTurn (triangularLatticeBasis 1) ∈ lattice triangularLatticeBasis
    rw [triangularThirdTurn_basis_one]
    exact (lattice triangularLatticeBasis).neg_mem
      ((lattice triangularLatticeBasis).add_mem
        (latticeBasisVector triangularLatticeBasis 0).property
        (latticeBasisVector triangularLatticeBasis 1).property)

/-- The finite cyclic point group generated by the third turn. -/
abbrev TriangularThirdTurnGroup := Subgroup.zpowers triangularThirdTurn

/-- The distinguished third-turn generator. -/
def triangularThirdTurnGenerator : TriangularThirdTurnGroup :=
  ⟨triangularThirdTurn, Subgroup.mem_zpowers triangularThirdTurn⟩

noncomputable instance : Finite TriangularThirdTurnGroup :=
  finite_zpowers.mpr (orderOf_pos_iff.mp (by rw [triangularThirdTurn_order]; decide))

theorem triangularThirdTurnGroup_finite : Finite TriangularThirdTurnGroup :=
  inferInstance

private theorem thirdTurnGroup_lattice_mem (g : TriangularThirdTurnGroup)
    (z : lattice triangularLatticeBasis) :
    g.val (z : Plane) ∈ lattice triangularLatticeBasis := by
  classical
  have hPow (n : ℕ) (w : lattice triangularLatticeBasis) :
      (triangularThirdTurn ^ n) (w : Plane) ∈ lattice triangularLatticeBasis := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
        exact triangularThirdTurn_lattice_mem ⟨_, ih⟩
  obtain ⟨n, -, hn⟩ := Finset.mem_image.mp
    ((orderOf_pos_iff.mp (by rw [triangularThirdTurn_order]; decide) :
      IsOfFinOrder triangularThirdTurn).mem_zpowers_iff_mem_range_orderOf.mp g.property)
  rw [← hn]
  exact hPow n z

/-- The effective linear action of the order-three point group on the `A₂` torus. -/
noncomputable def triangularThirdTurnAction :
    AffineTorusAction TriangularThirdTurnGroup triangularLatticeBasis where
  linear := Subgroup.subtype _
  lattice_mem := thirdTurnGroup_lattice_mem
  translation _ := 0
  translation_mul _ _ := by simp

theorem triangularThirdTurnAction_effective :
    Function.Injective triangularThirdTurnAction.linear :=
  Subtype.val_injective

/-- The positive Euclidean rotation through one sixth of a full turn. -/
noncomputable def triangularSixthTurn : Plane ≃ₗᵢ[ℝ] Plane :=
  triangularOrientation.rotation ((2 * Real.pi / 6 : ℝ) : Real.Angle)

theorem triangularSixthTurn_order : orderOf triangularSixthTurn = 6 := by
  rw [triangularSixthTurn, orderOf_rotation_eq_addOrderOf]
  let _ : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  exact AddCircle.addOrderOf_period_div (by decide)

theorem triangularSixthTurn_sq (p : Plane) :
    triangularSixthTurn (triangularSixthTurn p) = triangularThirdTurn p := by
  rw [triangularSixthTurn, triangularThirdTurn, triangularOrientation.rotation_rotation]
  congr 2
  rw [← Real.Angle.coe_add]
  congr 1
  ring

theorem triangularSixthTurn_cube (p : Plane) :
    triangularSixthTurn (triangularSixthTurn (triangularSixthTurn p)) = -p := by
  rw [triangularSixthTurn, triangularOrientation.rotation_rotation,
    triangularOrientation.rotation_rotation]
  rw [← triangularOrientation.rotation_pi_apply]
  congr 2
  rw [← Real.Angle.coe_add, ← Real.Angle.coe_add]
  congr 1
  ring

theorem triangularSixthTurn_basis_zero :
    triangularSixthTurn (triangularLatticeBasis 0) =
      triangularLatticeBasis 0 + triangularLatticeBasis 1 := by
  rw [triangularLatticeBasis_zero, triangularLatticeBasis_one]
  have h := thirdTurn_cyclotomic triangularThirdTurn
    (by rw [triangularThirdTurn_det]; norm_num) triangularThirdTurn_order triangularFirstVector
  have hFourth : triangularThirdTurn (triangularThirdTurn triangularFirstVector) =
      -triangularSixthTurn triangularFirstVector := by
    calc
      triangularThirdTurn (triangularThirdTurn triangularFirstVector) =
          triangularSixthTurn (triangularSixthTurn
            (triangularThirdTurn triangularFirstVector)) :=
        (triangularSixthTurn_sq _).symm
      _ = triangularSixthTurn (triangularSixthTurn
            (triangularSixthTurn (triangularSixthTurn triangularFirstVector))) := by
        congr 2
        exact (triangularSixthTurn_sq _).symm
      _ = -triangularSixthTurn triangularFirstVector :=
        triangularSixthTurn_cube _
  rw [hFourth] at h
  calc
    triangularSixthTurn triangularFirstVector =
        triangularSixthTurn triangularFirstVector + 0 := (add_zero _).symm
    _ = triangularSixthTurn triangularFirstVector +
        (triangularFirstVector + triangularThirdTurn triangularFirstVector +
          -triangularSixthTurn triangularFirstVector) := by rw [h]
    _ = triangularFirstVector + triangularThirdTurn triangularFirstVector := by abel

theorem triangularSixthTurn_basis_one :
    triangularSixthTurn (triangularLatticeBasis 1) = -triangularLatticeBasis 0 := by
  rw [triangularLatticeBasis_zero, triangularLatticeBasis_one]
  rw [← triangularSixthTurn_sq, triangularSixthTurn_cube]

theorem triangularSixthTurn_lattice_mem (z : lattice triangularLatticeBasis) :
    triangularSixthTurn (z : Plane) ∈ lattice triangularLatticeBasis := by
  apply isometry_lattice_mem_of_basis_mem triangularSixthTurn
  intro i
  fin_cases i
  · change triangularSixthTurn (triangularLatticeBasis 0) ∈ lattice triangularLatticeBasis
    rw [triangularSixthTurn_basis_zero]
    exact (lattice triangularLatticeBasis).add_mem
      (latticeBasisVector triangularLatticeBasis 0).property
      (latticeBasisVector triangularLatticeBasis 1).property
  · change triangularSixthTurn (triangularLatticeBasis 1) ∈ lattice triangularLatticeBasis
    rw [triangularSixthTurn_basis_one]
    exact (lattice triangularLatticeBasis).neg_mem
      (latticeBasisVector triangularLatticeBasis 0).property

/-- The finite cyclic point group generated by the sixth turn. -/
abbrev TriangularSixthTurnGroup := Subgroup.zpowers triangularSixthTurn

/-- The distinguished sixth-turn generator. -/
def triangularSixthTurnGenerator : TriangularSixthTurnGroup :=
  ⟨triangularSixthTurn, Subgroup.mem_zpowers triangularSixthTurn⟩

noncomputable instance : Finite TriangularSixthTurnGroup :=
  finite_zpowers.mpr (orderOf_pos_iff.mp (by rw [triangularSixthTurn_order]; decide))

theorem triangularSixthTurnGroup_finite : Finite TriangularSixthTurnGroup :=
  inferInstance

private theorem sixthTurnGroup_lattice_mem (g : TriangularSixthTurnGroup)
    (z : lattice triangularLatticeBasis) :
    g.val (z : Plane) ∈ lattice triangularLatticeBasis := by
  classical
  have hPow (n : ℕ) (w : lattice triangularLatticeBasis) :
      (triangularSixthTurn ^ n) (w : Plane) ∈ lattice triangularLatticeBasis := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
        exact triangularSixthTurn_lattice_mem ⟨_, ih⟩
  obtain ⟨n, -, hn⟩ := Finset.mem_image.mp
    ((orderOf_pos_iff.mp (by rw [triangularSixthTurn_order]; decide) :
      IsOfFinOrder triangularSixthTurn).mem_zpowers_iff_mem_range_orderOf.mp g.property)
  rw [← hn]
  exact hPow n z

/-- The effective linear action of the order-six point group on the `A₂` torus. -/
noncomputable def triangularSixthTurnAction :
    AffineTorusAction TriangularSixthTurnGroup triangularLatticeBasis where
  linear := Subgroup.subtype _
  lattice_mem := sixthTurnGroup_lattice_mem
  translation _ := 0
  translation_mul _ _ := by simp

theorem triangularSixthTurnAction_effective :
    Function.Injective triangularSixthTurnAction.linear :=
  Subtype.val_injective

namespace AffineTorusAction

/-- The concrete `A₂` third-turn action realizes `p3`. -/
theorem triangular_p3_realization :
    triangularThirdTurnAction.IsRotationAffineNormalForm triangularThirdTurnGenerator .p3 := by
  let _ := triangularThirdTurnAction.torusMulAction
  refine ⟨triangularThirdTurn_order, ?_,
    latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0, ?_⟩
  · intro g
    obtain ⟨n, hn⟩ := g.property
    exact ⟨n, Subtype.ext hn⟩
  · rintro ⟨a, b⟩
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b =>
        change triangularThirdTurnGenerator •
            (latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0)
              ((a : UnitAddCircle), (b : UnitAddCircle)) =
          (latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0)
            ((-b : UnitAddCircle), ((a - b : ℝ) : UnitAddCircle))
        rw [show (-b : UnitAddCircle) = ((-b : ℝ) : UnitAddCircle) by
          rw [AddCircle.coe_neg]]
        rw [latticeCoordinateHomeomorphAt_coe, latticeCoordinateHomeomorphAt_coe]
        rw [zero_add, zero_add]
        change triangularThirdTurnAction.linearTorus triangularThirdTurnGenerator
            ((a • triangularLatticeBasis 0 + b • triangularLatticeBasis 1 : Plane) :
              Torus triangularLatticeBasis) +
            triangularThirdTurnAction.translation triangularThirdTurnGenerator =
          ((-b • triangularLatticeBasis 0 + (a - b) • triangularLatticeBasis 1 : Plane) :
            Torus triangularLatticeBasis)
        rw [show triangularThirdTurnAction.translation triangularThirdTurnGenerator = 0 from rfl,
          add_zero]
        change ((triangularThirdTurn
            (a • triangularLatticeBasis 0 + b • triangularLatticeBasis 1) : Plane) :
              Torus triangularLatticeBasis) =
          ((-b • triangularLatticeBasis 0 + (a - b) • triangularLatticeBasis 1 : Plane) :
            Torus triangularLatticeBasis)
        congr 1
        rw [map_add, map_smul, map_smul, triangularThirdTurn_basis_zero,
          triangularThirdTurn_basis_one]
        module

/-- The concrete `A₂` sixth-turn action realizes `p6`. -/
theorem triangular_p6_realization :
    triangularSixthTurnAction.IsRotationAffineNormalForm triangularSixthTurnGenerator .p6 := by
  let _ := triangularSixthTurnAction.torusMulAction
  refine ⟨triangularSixthTurn_order, ?_,
    latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0, ?_⟩
  · intro g
    obtain ⟨n, hn⟩ := g.property
    exact ⟨n, Subtype.ext hn⟩
  · rintro ⟨a, b⟩
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b =>
        change triangularSixthTurnGenerator •
            (latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0)
              ((a : UnitAddCircle), (b : UnitAddCircle)) =
          (latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0)
            (((a - b : ℝ) : UnitAddCircle), (a : UnitAddCircle))
        rw [latticeCoordinateHomeomorphAt_coe, latticeCoordinateHomeomorphAt_coe,
          zero_add, zero_add]
        change triangularSixthTurnAction.linearTorus triangularSixthTurnGenerator
            ((a • triangularLatticeBasis 0 + b • triangularLatticeBasis 1 : Plane) :
              Torus triangularLatticeBasis) +
            triangularSixthTurnAction.translation triangularSixthTurnGenerator =
          (((a - b) • triangularLatticeBasis 0 + a • triangularLatticeBasis 1 : Plane) :
            Torus triangularLatticeBasis)
        rw [show triangularSixthTurnAction.translation triangularSixthTurnGenerator = 0 from rfl,
          add_zero]
        change ((triangularSixthTurn
            (a • triangularLatticeBasis 0 + b • triangularLatticeBasis 1) : Plane) :
              Torus triangularLatticeBasis) =
          (((a - b) • triangularLatticeBasis 0 + a • triangularLatticeBasis 1 : Plane) :
            Torus triangularLatticeBasis)
        congr 1
        rw [map_add, map_smul, map_smul, triangularSixthTurn_basis_zero,
          triangularSixthTurn_basis_one]
        module

end AffineTorusAction

end

end MinMax.FlatTorus
