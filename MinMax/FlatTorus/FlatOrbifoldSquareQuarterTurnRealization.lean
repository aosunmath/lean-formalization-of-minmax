import Mathlib.GroupTheory.SpecificGroups.Dihedral
import MinMax.FlatTorus.FlatOrbifoldNormalFormRealization
import MinMax.FlatTorus.FlatOrbifoldOtherNormalForms

/-!
# Concrete square quarter-turn affine normal forms

The genuine Euclidean quarter turn and coordinate reflection generate finite
effective actions on the standard square torus.  Adding the diagonal
half-period to the reflection gives the glide model.
-/

namespace MinMax.FlatTorus

open Function

noncomputable section

private noncomputable def complexQuarterTurn : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    (Units.mk0 Complex.I Complex.I_ne_zero).mulLeftLinearEquiv ℝ ℂ
  norm_map' z := by
    change ‖Complex.I * z‖ = ‖z‖
    rw [norm_mul, Complex.norm_I, one_mul]

/-- The positive Euclidean quarter turn `(x,y) ↦ (-y,x)`. -/
noncomputable def squareQuarterTurn : Plane ≃ₗᵢ[ℝ] Plane :=
  planeComplex.trans (complexQuarterTurn.trans planeComplex.symm)

/-- Reflection in the first coordinate axis `(x,y) ↦ (x,-y)`. -/
noncomputable def squarePlaneReflection : Plane ≃ₗᵢ[ℝ] Plane :=
  planeComplex.trans (Complex.conjLIE.trans planeComplex.symm)

@[simp] theorem squareQuarterTurn_apply_basis_zero :
    squareQuarterTurn (squareLatticeBasis 0) = squareLatticeBasis 1 := by
  apply planeComplex.injective
  simp [squareQuarterTurn, complexQuarterTurn, squareLatticeBasis, planeComplex,
    EuclideanSpace.basisFun_apply]

@[simp] theorem squareQuarterTurn_apply_basis_one :
    squareQuarterTurn (squareLatticeBasis 1) = -squareLatticeBasis 0 := by
  apply planeComplex.injective
  simp [squareQuarterTurn, complexQuarterTurn, squareLatticeBasis, planeComplex,
    EuclideanSpace.basisFun_apply]

@[simp] theorem squarePlaneReflection_apply_basis_zero :
    squarePlaneReflection (squareLatticeBasis 0) = squareLatticeBasis 0 := by
  apply planeComplex.injective
  simp [squarePlaneReflection, squareLatticeBasis, planeComplex,
    EuclideanSpace.basisFun_apply]

@[simp] theorem squarePlaneReflection_apply_basis_one :
    squarePlaneReflection (squareLatticeBasis 1) = -squareLatticeBasis 1 := by
  apply planeComplex.injective
  simp [squarePlaneReflection, squareLatticeBasis, planeComplex,
    EuclideanSpace.basisFun_apply]

private theorem square_isometry_lattice_mem_of_basis_mem
    (J : Plane ≃ₗᵢ[ℝ] Plane)
    (hJ : ∀ i, J (squareLatticeBasis i) ∈ lattice squareLatticeBasis)
    (z : lattice squareLatticeBasis) :
    J (z : Plane) ∈ lattice squareLatticeBasis := by
  refine Submodule.span_induction (p := fun x _ => J x ∈ lattice squareLatticeBasis)
    (fun _ hx => ?_) (by simp) (fun _ _ _ _ hx hy => by simpa using add_mem hx hy)
    (fun n _ _ hx => by simpa using (lattice squareLatticeBasis).smul_mem n hx) z.property
  obtain ⟨i, rfl⟩ := hx
  exact hJ i

theorem squareQuarterTurn_lattice_mem (z : lattice squareLatticeBasis) :
    squareQuarterTurn (z : Plane) ∈ lattice squareLatticeBasis := by
  apply square_isometry_lattice_mem_of_basis_mem squareQuarterTurn
  rintro ⟨i, hi⟩
  interval_cases i
  · have h : (⟨0, hi⟩ : Fin 2) = 0 := Fin.ext rfl
    rw [h, squareQuarterTurn_apply_basis_zero]
    exact (latticeBasisVector squareLatticeBasis 1).property
  · have h : (⟨1, hi⟩ : Fin 2) = 1 := Fin.ext rfl
    rw [h, squareQuarterTurn_apply_basis_one]
    exact (lattice squareLatticeBasis).neg_mem
      (latticeBasisVector squareLatticeBasis 0).property

theorem squarePlaneReflection_lattice_mem (z : lattice squareLatticeBasis) :
    squarePlaneReflection (z : Plane) ∈ lattice squareLatticeBasis := by
  apply square_isometry_lattice_mem_of_basis_mem squarePlaneReflection
  rintro ⟨i, hi⟩
  interval_cases i
  · have h : (⟨0, hi⟩ : Fin 2) = 0 := Fin.ext rfl
    rw [h, squarePlaneReflection_apply_basis_zero]
    exact (latticeBasisVector squareLatticeBasis 0).property
  · have h : (⟨1, hi⟩ : Fin 2) = 1 := Fin.ext rfl
    rw [h, squarePlaneReflection_apply_basis_one]
    exact (lattice squareLatticeBasis).neg_mem
      (latticeBasisVector squareLatticeBasis 1).property

@[simp] theorem squareQuarterTurn_four : squareQuarterTurn ^ 4 = 1 := by
  apply LinearIsometryEquiv.ext
  intro p
  change squareQuarterTurn
      (squareQuarterTurn (squareQuarterTurn (squareQuarterTurn p))) = p
  apply planeComplex.injective
  simp [squareQuarterTurn, complexQuarterTurn]
  rw [show Complex.I * (Complex.I * (Complex.I * (Complex.I * planeComplex p))) =
      (Complex.I * Complex.I) * (Complex.I * Complex.I) * planeComplex p by ring,
    Complex.I_mul_I]
  simp

@[simp] theorem squareQuarterTurn_inv : squareQuarterTurn⁻¹ = squareQuarterTurn ^ 3 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ']
  exact squareQuarterTurn_four

theorem squareQuarterTurn_order : orderOf squareQuarterTurn = 4 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨squareQuarterTurn_four, ?_⟩
  intro m hm hpos hpow
  interval_cases m
  ·
    have h := congrArg
      (fun L : Plane ≃ₗᵢ[ℝ] Plane => planeComplex (L (squareLatticeBasis 0))) hpow
    simp [squareQuarterTurn, complexQuarterTurn, squareLatticeBasis,
      planeComplex, EuclideanSpace.basisFun_apply, pow_succ] at h
    have hr := congrArg Complex.re h
    norm_num at hr
  ·
    have h := congrArg
      (fun L : Plane ≃ₗᵢ[ℝ] Plane => planeComplex (L (squareLatticeBasis 0))) hpow
    norm_num [squareQuarterTurn, complexQuarterTurn, squareLatticeBasis,
      planeComplex, EuclideanSpace.basisFun_apply, pow_succ] at h
  ·
    have h := congrArg
      (fun L : Plane ≃ₗᵢ[ℝ] Plane => planeComplex (L (squareLatticeBasis 0))) hpow
    simp [squareQuarterTurn, complexQuarterTurn, squareLatticeBasis,
      planeComplex, EuclideanSpace.basisFun_apply, pow_succ] at h
    have hr := congrArg Complex.re h
    norm_num at hr

@[simp] theorem squarePlaneReflection_sq :
    squarePlaneReflection * squarePlaneReflection = 1 := by
  apply LinearIsometryEquiv.ext
  intro p
  apply planeComplex.injective
  simp [squarePlaneReflection]

@[simp] theorem squarePlaneReflection_quarterTurn :
    squarePlaneReflection * squareQuarterTurn =
      squareQuarterTurn⁻¹ * squarePlaneReflection := by
  rw [squareQuarterTurn_inv]
  apply LinearIsometryEquiv.ext
  intro p
  change squarePlaneReflection (squareQuarterTurn p) =
    squareQuarterTurn
      (squareQuarterTurn (squareQuarterTurn (squarePlaneReflection p)))
  apply planeComplex.injective
  simp [squareQuarterTurn, squarePlaneReflection, complexQuarterTurn]
  rw [show Complex.I * (Complex.I * (Complex.I *
      (starRingEnd ℂ) (planeComplex p))) =
      -Complex.I * (starRingEnd ℂ) (planeComplex p) by
        rw [← mul_assoc, Complex.I_mul_I]
        ring]
  ring

/-- The finite cyclic point group generated by the square quarter turn. -/
abbrev SquareQuarterTurnGroup := Subgroup.zpowers squareQuarterTurn

/-- The distinguished positive quarter-turn generator. -/
def squareQuarterTurnGenerator : SquareQuarterTurnGroup :=
  ⟨squareQuarterTurn, Subgroup.mem_zpowers squareQuarterTurn⟩

noncomputable instance : Finite SquareQuarterTurnGroup :=
  finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨4, by decide, squareQuarterTurn_four⟩)

theorem squareQuarterTurnGroup_finite : Finite SquareQuarterTurnGroup := inferInstance

private theorem quarterTurnGroup_lattice_mem (g : SquareQuarterTurnGroup)
    (z : lattice squareLatticeBasis) :
    g.val (z : Plane) ∈ lattice squareLatticeBasis := by
  classical
  have hPow (n : ℕ) (w : lattice squareLatticeBasis) :
      (squareQuarterTurn ^ n) (w : Plane) ∈ lattice squareLatticeBasis := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
        exact squareQuarterTurn_lattice_mem ⟨_, ih⟩
  obtain ⟨n, hn⟩ := g.property
  cases n with
  | ofNat k =>
      change squareQuarterTurn ^ (k : ℤ) = g.val at hn
      rw [zpow_natCast] at hn
      rw [← hn]
      exact hPow k z
  | negSucc k =>
      change squareQuarterTurn ^ (Int.negSucc k) = g.val at hn
      rw [zpow_negSucc, ← inv_pow, squareQuarterTurn_inv, ← pow_mul] at hn
      rw [← hn]
      exact hPow (3 * (k + 1)) z

/-- The effective linear action of the order-four cyclic point group. -/
noncomputable def squareQuarterTurnAction :
    AffineTorusAction SquareQuarterTurnGroup squareLatticeBasis where
  linear := Subgroup.subtype _
  lattice_mem := quarterTurnGroup_lattice_mem
  translation _ := 0
  translation_mul _ _ := by simp

theorem squareQuarterTurnAction_effective :
    Function.Injective squareQuarterTurnAction.linear :=
  Subtype.val_injective

namespace AffineTorusAction

/-- The genuine square quarter-turn action realizes `p4`. -/
theorem square_p4_realization :
    squareQuarterTurnAction.IsRotationAffineNormalForm
      squareQuarterTurnGenerator .p4 := by
  let _ := squareQuarterTurnAction.torusMulAction
  refine ⟨squareQuarterTurn_order, ?_, squareQuarterTurnGenerator, Or.inl rfl,
    latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0, ?_⟩
  · intro g
    obtain ⟨n, hn⟩ := g.property
    exact ⟨n, Subtype.ext hn⟩
  · rintro ⟨a, b⟩
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b =>
        change squareQuarterTurnGenerator •
            (latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0)
              ((a : UnitAddCircle), (b : UnitAddCircle)) =
          (latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0)
            (-(b : UnitAddCircle), (a : UnitAddCircle))
        rw [← AddCircle.coe_neg, latticeCoordinateHomeomorphAt_coe,
          latticeCoordinateHomeomorphAt_coe, zero_add, zero_add]
        change squareQuarterTurnAction.linearTorus squareQuarterTurnGenerator
            ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis) +
            squareQuarterTurnAction.translation squareQuarterTurnGenerator =
          ((-b • squareLatticeBasis 0 + a • squareLatticeBasis 1 : Plane) :
            Torus squareLatticeBasis)
        rw [show squareQuarterTurnAction.translation squareQuarterTurnGenerator = 0 from rfl,
          add_zero]
        change ((squareQuarterTurn
            (a • squareLatticeBasis 0 + b • squareLatticeBasis 1) : Plane) :
              Torus squareLatticeBasis) =
          ((-b • squareLatticeBasis 0 + a • squareLatticeBasis 1 : Plane) :
            Torus squareLatticeBasis)
        congr 1
        rw [map_add, map_smul, map_smul, squareQuarterTurn_apply_basis_zero,
          squareQuarterTurn_apply_basis_one]
        module

end AffineTorusAction

end


end MinMax.FlatTorus
