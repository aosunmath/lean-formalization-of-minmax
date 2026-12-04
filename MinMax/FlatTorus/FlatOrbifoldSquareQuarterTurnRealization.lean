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

/-- The cyclic representation of `ZMod 4` generated by the genuine square
quarter-turn. -/
private noncomputable def squareQuarterTurnRotationHom :
    Multiplicative (ZMod 4) →* (Plane ≃ₗᵢ[ℝ] Plane) :=
  (ZMod.lift 4
    ⟨{ toFun := fun k : ℤ => Additive.ofMul (squareQuarterTurn ^ k : Plane ≃ₗᵢ[ℝ] Plane)
       map_zero' := by simp
       map_add' := by
         intro a b
         exact add_zsmul (Additive.ofMul squareQuarterTurn) a b }, by
      change squareQuarterTurn ^ (4 : ℤ) = 1
      simp [squareQuarterTurn_four]⟩).toMultiplicativeLeft

private theorem squareQuarterTurnRotationHom_natCast (n : ℕ) :
    squareQuarterTurnRotationHom (Multiplicative.ofAdd (n : ZMod 4)) =
      squareQuarterTurn ^ n := by
  unfold squareQuarterTurnRotationHom
  simp only [AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply, toAdd_ofAdd]
  rw [show (n : ZMod 4) = ((n : ℤ) : ZMod 4) by norm_cast]
  rw [ZMod.lift_coe 4 _ (n : ℤ)]
  simp

private theorem squareQuarterTurnRotationHom_intCast (k : ℤ) :
    squareQuarterTurnRotationHom (Multiplicative.ofAdd (k : ZMod 4)) =
      squareQuarterTurn ^ k := by
  unfold squareQuarterTurnRotationHom
  simp only [AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply, toAdd_ofAdd]
  rw [ZMod.lift_coe 4 _ k]
  rfl

@[simp] private theorem squareQuarterTurnRotationHom_zero :
    squareQuarterTurnRotationHom (Multiplicative.ofAdd (0 : ZMod 4)) = 1 :=
  map_one squareQuarterTurnRotationHom

@[simp] private theorem squareQuarterTurnRotationHom_one :
    squareQuarterTurnRotationHom (Multiplicative.ofAdd (1 : ZMod 4)) =
      squareQuarterTurn := by
  simpa using squareQuarterTurnRotationHom_natCast 1

@[simp] private theorem squareQuarterTurnRotationHom_two :
    squareQuarterTurnRotationHom (Multiplicative.ofAdd (2 : ZMod 4)) =
      squareQuarterTurn ^ 2 := by
  simpa using squareQuarterTurnRotationHom_natCast 2

@[simp] private theorem squareQuarterTurnRotationHom_three :
    squareQuarterTurnRotationHom (Multiplicative.ofAdd (3 : ZMod 4)) =
      squareQuarterTurn ^ 3 := by
  simpa using squareQuarterTurnRotationHom_natCast 3

private theorem squarePlaneReflection_mul_rotation (i : ZMod 4) :
    squarePlaneReflection *
        squareQuarterTurnRotationHom (Multiplicative.ofAdd i) =
      squareQuarterTurnRotationHom (Multiplicative.ofAdd (-i)) *
        squarePlaneReflection := by
  have hinv : squarePlaneReflection * squareQuarterTurn⁻¹ =
      squareQuarterTurn * squarePlaneReflection := by
    apply mul_left_cancel (a := squarePlaneReflection)
    rw [← mul_assoc, squarePlaneReflection_sq, one_mul, ← mul_assoc,
      squarePlaneReflection_quarterTurn, mul_assoc, squarePlaneReflection_sq,
      mul_one]
  have hzpow (k : ℤ) :
      squarePlaneReflection * squareQuarterTurn ^ k =
        (squareQuarterTurn ^ k)⁻¹ * squarePlaneReflection := by
    induction k using Int.induction_on with
    | zero => simp
    | @succ n ih =>
        rw [zpow_add_one, ← mul_assoc, ih, mul_assoc,
          squarePlaneReflection_quarterTurn]
        group
    | @pred n ih =>
        rw [zpow_sub_one, ← mul_assoc, ih, mul_assoc, hinv]
        group
  rcases ZMod.intCast_surjective i with ⟨k, rfl⟩
  rw [squareQuarterTurnRotationHom_intCast]
  rw [show -((k : ZMod 4)) = ((-k : ℤ) : ZMod 4) by norm_cast]
  rw [squareQuarterTurnRotationHom_intCast, zpow_neg]
  exact hzpow k

private theorem rotation_mul_squarePlaneReflection (i : ZMod 4) :
    squareQuarterTurnRotationHom (Multiplicative.ofAdd i) *
        squarePlaneReflection =
      squarePlaneReflection *
        squareQuarterTurnRotationHom (Multiplicative.ofAdd (-i)) := by
  simpa using (squarePlaneReflection_mul_rotation (-i)).symm

/-- The signed coordinate permutation represented by an element of
`DihedralGroup 4`. -/
private noncomputable def squareQuarterTurnDihedralLinearEquiv :
    DihedralGroup 4 → Plane ≃ₗᵢ[ℝ] Plane
  | .r i => squareQuarterTurnRotationHom (Multiplicative.ofAdd i)
  | .sr i => squarePlaneReflection *
      squareQuarterTurnRotationHom (Multiplicative.ofAdd i)

/-- The faithful linear representation of the finite square dihedral group. -/
noncomputable def squareQuarterTurnDihedralLinear :
    DihedralGroup 4 →* (Plane ≃ₗᵢ[ℝ] Plane) where
  toFun := squareQuarterTurnDihedralLinearEquiv
  map_one' := by
    change squareQuarterTurnRotationHom (Multiplicative.ofAdd (0 : ZMod 4)) = 1
    exact map_one squareQuarterTurnRotationHom
  map_mul' := by
    rintro (i | i) (j | j)
    · rw [DihedralGroup.r_mul_r]
      change squareQuarterTurnRotationHom (Multiplicative.ofAdd (i + j)) =
        squareQuarterTurnRotationHom (Multiplicative.ofAdd i) *
          squareQuarterTurnRotationHom (Multiplicative.ofAdd j)
      exact map_mul squareQuarterTurnRotationHom _ _
    · rw [DihedralGroup.r_mul_sr]
      change squarePlaneReflection *
          squareQuarterTurnRotationHom (Multiplicative.ofAdd (j - i)) =
        squareQuarterTurnRotationHom (Multiplicative.ofAdd i) *
          (squarePlaneReflection *
            squareQuarterTurnRotationHom (Multiplicative.ofAdd j))
      symm
      calc
        squareQuarterTurnRotationHom (Multiplicative.ofAdd i) *
              (squarePlaneReflection *
                squareQuarterTurnRotationHom (Multiplicative.ofAdd j)) =
            (squareQuarterTurnRotationHom (Multiplicative.ofAdd i) *
              squarePlaneReflection) *
                squareQuarterTurnRotationHom (Multiplicative.ofAdd j) := by
                  rw [mul_assoc]
        _ = (squarePlaneReflection *
              squareQuarterTurnRotationHom (Multiplicative.ofAdd (-i))) *
                squareQuarterTurnRotationHom (Multiplicative.ofAdd j) := by
                  rw [rotation_mul_squarePlaneReflection]
        _ = squarePlaneReflection *
              squareQuarterTurnRotationHom (Multiplicative.ofAdd (j - i)) := by
                rw [mul_assoc, ← map_mul]
                congr 2
                apply Multiplicative.ext
                simp [sub_eq_add_neg, add_comm]
    · rw [DihedralGroup.sr_mul_r]
      change squarePlaneReflection *
          squareQuarterTurnRotationHom (Multiplicative.ofAdd (i + j)) =
        (squarePlaneReflection *
            squareQuarterTurnRotationHom (Multiplicative.ofAdd i)) *
          squareQuarterTurnRotationHom (Multiplicative.ofAdd j)
      rw [mul_assoc, ← map_mul]
      rfl
    · rw [DihedralGroup.sr_mul_sr]
      change squareQuarterTurnRotationHom (Multiplicative.ofAdd (j - i)) =
        (squarePlaneReflection *
            squareQuarterTurnRotationHom (Multiplicative.ofAdd i)) *
          (squarePlaneReflection *
            squareQuarterTurnRotationHom (Multiplicative.ofAdd j))
      symm
      calc
        (squarePlaneReflection *
              squareQuarterTurnRotationHom (Multiplicative.ofAdd i)) *
            (squarePlaneReflection *
              squareQuarterTurnRotationHom (Multiplicative.ofAdd j)) =
            squarePlaneReflection *
              (squareQuarterTurnRotationHom (Multiplicative.ofAdd i) *
                squarePlaneReflection) *
                  squareQuarterTurnRotationHom (Multiplicative.ofAdd j) := by
                    simp only [mul_assoc]
        _ = squarePlaneReflection *
              (squarePlaneReflection *
                squareQuarterTurnRotationHom (Multiplicative.ofAdd (-i))) *
                  squareQuarterTurnRotationHom (Multiplicative.ofAdd j) := by
                    rw [rotation_mul_squarePlaneReflection]
        _ = squareQuarterTurnRotationHom (Multiplicative.ofAdd (-i)) *
              squareQuarterTurnRotationHom (Multiplicative.ofAdd j) := by
                rw [← mul_assoc, squarePlaneReflection_sq, one_mul]
        _ = squareQuarterTurnRotationHom (Multiplicative.ofAdd (j - i)) := by
              rw [← map_mul]
              congr 1
              apply Multiplicative.ext
              simp [sub_eq_add_neg, add_comm]

private theorem squareQuarterTurn_pow_lattice_mem (n : ℕ)
    (z : lattice squareLatticeBasis) :
    (squareQuarterTurn ^ n) (z : Plane) ∈ lattice squareLatticeBasis := by
  induction n with
  | zero => simp [z.property]
  | succ n ih =>
      rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
      exact squareQuarterTurn_lattice_mem ⟨_, ih⟩

private theorem squareQuarterTurnDihedral_lattice_mem (g : DihedralGroup 4)
    (z : lattice squareLatticeBasis) :
    squareQuarterTurnDihedralLinear g (z : Plane) ∈ lattice squareLatticeBasis := by
  rcases g with i | i
  · have hrot :
        squareQuarterTurnRotationHom (Multiplicative.ofAdd i) =
          squareQuarterTurn ^ i.val := by
      rw [← squareQuarterTurnRotationHom_natCast i.val, ZMod.natCast_zmod_val]
    simpa [squareQuarterTurnDihedralLinear, squareQuarterTurnDihedralLinearEquiv,
      hrot] using squareQuarterTurn_pow_lattice_mem i.val z
  · have hrot :
        squareQuarterTurnRotationHom (Multiplicative.ofAdd i) =
          squareQuarterTurn ^ i.val := by
      rw [← squareQuarterTurnRotationHom_natCast i.val, ZMod.natCast_zmod_val]
    simpa [squareQuarterTurnDihedralLinear, squareQuarterTurnDihedralLinearEquiv,
      hrot] using
      squarePlaneReflection_lattice_mem
        ⟨(squareQuarterTurn ^ i.val) z, squareQuarterTurn_pow_lattice_mem i.val z⟩

/-- The linear square dihedral action, used for the `p4m` model. -/
noncomputable def squareQuarterTurnMirrorAction :
    AffineTorusAction (DihedralGroup 4) squareLatticeBasis where
  linear := squareQuarterTurnDihedralLinear
  lattice_mem := squareQuarterTurnDihedral_lattice_mem
  translation _ := 0
  translation_mul _ _ := by simp

/-- The normal-form index `R^i S^b`, identified with the convention
`sr j = S R^j` used by `DihedralGroup`. -/
def squareQuarterTurnIndexEquiv : SquareGlideIndex ≃ DihedralGroup 4 where
  toFun
    | (i, false) => DihedralGroup.r (ZMod.finEquiv 4 i)
    | (i, true) => DihedralGroup.sr (-(ZMod.finEquiv 4 i))
  invFun
    | DihedralGroup.r i => ((ZMod.finEquiv 4).symm i, false)
    | DihedralGroup.sr i => ((ZMod.finEquiv 4).symm (-i), true)
  left_inv := by rintro ⟨i, b⟩; cases b <;> simp
  right_inv := by rintro (i | i) <;> simp

@[simp] private theorem finEquiv_four_two :
    ZMod.finEquiv 4 (2 : Fin 4) = (2 : ZMod 4) := rfl

@[simp] private theorem finEquiv_four_three :
    ZMod.finEquiv 4 (3 : Fin 4) = (3 : ZMod 4) := rfl

private theorem squareQuarterTurnRotationHom_injective :
    Function.Injective
      (fun i : ZMod 4 => squareQuarterTurnRotationHom (Multiplicative.ofAdd i)) := by
  intro i j hij
  have hi :
      squareQuarterTurnRotationHom (Multiplicative.ofAdd i) =
        squareQuarterTurn ^ i.val := by
    rw [← squareQuarterTurnRotationHom_natCast i.val, ZMod.natCast_zmod_val]
  have hj :
      squareQuarterTurnRotationHom (Multiplicative.ofAdd j) =
        squareQuarterTurn ^ j.val := by
    rw [← squareQuarterTurnRotationHom_natCast j.val, ZMod.natCast_zmod_val]
  change squareQuarterTurnRotationHom (Multiplicative.ofAdd i) =
    squareQuarterTurnRotationHom (Multiplicative.ofAdd j) at hij
  rw [hi, hj] at hij
  have hmod := pow_inj_mod.mp hij
  rw [squareQuarterTurn_order, Nat.mod_eq_of_lt i.val_lt,
    Nat.mod_eq_of_lt j.val_lt] at hmod
  exact ZMod.val_injective 4 hmod

private theorem squarePlaneReflection_ne_rotation (i : ZMod 4) :
    squarePlaneReflection ≠
      squareQuarterTurnRotationHom (Multiplicative.ofAdd i) := by
  intro h
  have hi :
      squareQuarterTurnRotationHom (Multiplicative.ofAdd i) =
        squareQuarterTurn ^ i.val := by
    rw [← squareQuarterTurnRotationHom_natCast i.val, ZMod.natCast_zmod_val]
  rw [hi] at h
  have h0 := congrArg
    (fun L : Plane ≃ₗᵢ[ℝ] Plane => planeComplex (L (squareLatticeBasis 0))) h
  have h1 := congrArg
    (fun L : Plane ≃ₗᵢ[ℝ] Plane => planeComplex (L (squareLatticeBasis 1))) h
  have hlt : i.val < 4 := i.val_lt
  have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hv with hv | hv | hv | hv
  · norm_num [hv, squareQuarterTurn, squarePlaneReflection, complexQuarterTurn,
      squareLatticeBasis, planeComplex, EuclideanSpace.basisFun_apply, pow_succ] at h1
    have him := congrArg Complex.im h1
    norm_num at him
  · norm_num [hv, squareQuarterTurn, squarePlaneReflection, complexQuarterTurn,
      squareLatticeBasis, planeComplex, EuclideanSpace.basisFun_apply, pow_succ] at h0
    have him := congrArg Complex.im h0
    norm_num at him
  · norm_num [hv, squareQuarterTurn, squarePlaneReflection, complexQuarterTurn,
      squareLatticeBasis, planeComplex, EuclideanSpace.basisFun_apply, pow_succ] at h0
  · norm_num [hv, squareQuarterTurn, squarePlaneReflection, complexQuarterTurn,
      squareLatticeBasis, planeComplex, EuclideanSpace.basisFun_apply, pow_succ] at h0
    have him := congrArg Complex.im h0
    norm_num at him

/-- The square dihedral representation has injective linear part. -/
theorem squareQuarterTurnDihedralLinear_effective :
    Function.Injective squareQuarterTurnDihedralLinear := by
  intro g h heq
  rcases g with i | i <;> rcases h with j | j
  · apply congrArg DihedralGroup.r
    exact squareQuarterTurnRotationHom_injective heq
  · exfalso
    apply squarePlaneReflection_ne_rotation (i - j)
    change squareQuarterTurnRotationHom (Multiplicative.ofAdd i) =
      squarePlaneReflection * squareQuarterTurnRotationHom (Multiplicative.ofAdd j) at heq
    calc
      squarePlaneReflection =
          squareQuarterTurnRotationHom (Multiplicative.ofAdd i) *
            (squareQuarterTurnRotationHom (Multiplicative.ofAdd j))⁻¹ := by
              rw [heq]
              group
      _ = squareQuarterTurnRotationHom (Multiplicative.ofAdd (i - j)) := by
            rw [← map_inv, ← map_mul]
            congr 1
            apply Multiplicative.ext
            simp [sub_eq_add_neg]
  · exfalso
    apply squarePlaneReflection_ne_rotation (j - i)
    change squarePlaneReflection * squareQuarterTurnRotationHom (Multiplicative.ofAdd i) =
      squareQuarterTurnRotationHom (Multiplicative.ofAdd j) at heq
    calc
      squarePlaneReflection =
          squareQuarterTurnRotationHom (Multiplicative.ofAdd j) *
            (squareQuarterTurnRotationHom (Multiplicative.ofAdd i))⁻¹ := by
              rw [← heq]
              group
      _ = squareQuarterTurnRotationHom (Multiplicative.ofAdd (j - i)) := by
            rw [← map_inv, ← map_mul]
            congr 1
            apply Multiplicative.ext
            simp [sub_eq_add_neg]
  · apply congrArg DihedralGroup.sr
    apply squareQuarterTurnRotationHom_injective
    exact mul_left_cancel heq

theorem squareQuarterTurnMirrorAction_effective :
    Function.Injective squareQuarterTurnMirrorAction.linear :=
  squareQuarterTurnDihedralLinear_effective

namespace AffineTorusAction

private theorem squareDihedralMap_false_apply (i : SquareGlideIndex)
    (p : UnitAddCircle × UnitAddCircle) :
    squareDihedralMap false i p =
      squareQuarterTurnNormalForm i.1 (if i.2 then (p.1, -p.2) else p) := by
  rcases i with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    (simp [squareDihedralMap, squareQuarterTurnNormalForm, quarterTurnCirclePair]; rfl)

set_option maxHeartbeats 800000 in
private theorem squareQuarterTurnMirrorAction_eval
    (i : SquareGlideIndex) (p : UnitAddCircle × UnitAddCircle) :
    letI := squareQuarterTurnMirrorAction.torusMulAction
    squareQuarterTurnIndexEquiv i •
        (latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0) p =
      (latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0)
        (squareDihedralMap false i p) := by
  let _ := squareQuarterTurnMirrorAction.torusMulAction
  rcases i with ⟨i, b⟩
  rcases p with ⟨x, y⟩
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      rw [squareDihedralMap_false_apply]
      rw [latticeCoordinateHomeomorphAt_coe, zero_add]
      change squareQuarterTurnMirrorAction.linearTorus
            (squareQuarterTurnIndexEquiv (i, b))
            ((x • squareLatticeBasis 0 + y • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis) +
          squareQuarterTurnMirrorAction.translation
            (squareQuarterTurnIndexEquiv (i, b)) = _
      rw [show squareQuarterTurnMirrorAction.translation
          (squareQuarterTurnIndexEquiv (i, b)) = 0 from rfl, add_zero]
      change ((squareQuarterTurnDihedralLinear
            (squareQuarterTurnIndexEquiv (i, b))
            (x • squareLatticeBasis 0 + y • squareLatticeBasis 1) : Plane) :
          Torus squareLatticeBasis) = _
      fin_cases i <;> cases b <;>
        norm_num [ZMod.finEquiv] <;>
        simp [squareQuarterTurnIndexEquiv,
          latticeCoordinateHomeomorphAt_coe, squareQuarterTurnDihedralLinear,
          squareQuarterTurnDihedralLinearEquiv, squareQuarterTurnNormalForm,
          quarterTurnCirclePair,
          squareQuarterTurnRotationHom_one, squareQuarterTurnRotationHom_two,
          squareQuarterTurnRotationHom_three,
          -DihedralGroup.r_zero, squareQuarterTurn_inv, pow_succ] <;>
        repeat' rw [← AddCircle.coe_neg] <;>
        try rw [latticeCoordinateHomeomorphAt_coe, zero_add] <;>
        try simp <;>
        exact add_comm _ _
      all_goals exact add_comm _ _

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

/-- The mirror-generated square dihedral action realizes `p4m`. -/
theorem square_p4m_realization :
    squareQuarterTurnMirrorAction.IsOtherReversingAffineNormalForm
      (squareQuarterTurnIndexEquiv (1, false))
      (squareQuarterTurnIndexEquiv (0, true)) .p4m := by
  let _ := squareQuarterTurnMirrorAction.torusMulAction
  refine ⟨latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0,
    squareQuarterTurnIndexEquiv, ?_, ?_, ?_⟩
  · intro p
    simpa using squareQuarterTurnMirrorAction_eval (1, false) p
  · intro p
    simpa using squareQuarterTurnMirrorAction_eval (0, true) p
  · exact squareQuarterTurnMirrorAction_eval

private theorem squareDiagonalHalf_add_self_local :
    squareDiagonalHalf + squareDiagonalHalf = 0 := by
  rw [squareDiagonalHalf, squareHorizontalHalf, squareVerticalHalf]
  repeat' rw [← QuotientAddGroup.mk_add]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change ((1 / 2 : ℝ) • squareLatticeBasis 0 +
      (1 / 2 : ℝ) • squareLatticeBasis 1) +
      ((1 / 2 : ℝ) • squareLatticeBasis 0 +
        (1 / 2 : ℝ) • squareLatticeBasis 1) ∈ lattice squareLatticeBasis
  have hvec : ((1 / 2 : ℝ) • squareLatticeBasis 0 +
      (1 / 2 : ℝ) • squareLatticeBasis 1) +
      ((1 / 2 : ℝ) • squareLatticeBasis 0 +
        (1 / 2 : ℝ) • squareLatticeBasis 1) =
      squareLatticeBasis 0 + squareLatticeBasis 1 := by module
  rw [hvec]
  exact (lattice squareLatticeBasis).add_mem
    (Submodule.subset_span (Set.mem_range_self 0))
    (Submodule.subset_span (Set.mem_range_self 1))

private theorem latticeCoordinate_diagonalHalf :
    (latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0)
        (((1 / 2 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)) =
      squareDiagonalHalf := by
  rw [latticeCoordinateHomeomorphAt_coe, zero_add, squareDiagonalHalf,
    squareHorizontalHalf, squareVerticalHalf, ← QuotientAddGroup.mk_add]

private theorem squareDihedralMap_false_diagonalHalf (i : SquareGlideIndex) :
    squareDihedralMap false i
        (((1 / 2 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)) =
      (((1 / 2 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)) := by
  have hHalf : -((1 / 2 : ℝ) : UnitAddCircle) =
      ((1 / 2 : ℝ) : UnitAddCircle) :=
    neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half
  have hHalf' : -(((2 : ℝ)⁻¹ : ℝ) : UnitAddCircle) =
      (((2 : ℝ)⁻¹ : ℝ) : UnitAddCircle) := by
    simpa [one_div] using hHalf
  rw [squareDihedralMap_false_apply]
  rcases i with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp [squareQuarterTurnNormalForm, quarterTurnCirclePair, hHalf']

private theorem squareQuarterTurnDihedral_diagonalHalf
    (g : DihedralGroup 4) :
    squareQuarterTurnMirrorAction.linearTorus g squareDiagonalHalf =
      squareDiagonalHalf := by
  let _ := squareQuarterTurnMirrorAction.torusMulAction
  have h := squareQuarterTurnMirrorAction_eval (squareQuarterTurnIndexEquiv.symm g)
    (((1 / 2 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle))
  rw [Equiv.apply_symm_apply, latticeCoordinate_diagonalHalf,
    squareDihedralMap_false_diagonalHalf, latticeCoordinate_diagonalHalf] at h
  change squareQuarterTurnMirrorAction.linearTorus g squareDiagonalHalf +
      squareQuarterTurnMirrorAction.translation g = squareDiagonalHalf at h
  rw [show squareQuarterTurnMirrorAction.translation g = 0 from rfl, add_zero] at h
  exact h

/-- The same square dihedral linear action, with the diagonal half-period on
the reversing coset, used for the `p4g` model. -/
noncomputable def squareQuarterTurnGlideAction :
    AffineTorusAction (DihedralGroup 4) squareLatticeBasis where
  linear := squareQuarterTurnDihedralLinear
  lattice_mem := squareQuarterTurnDihedral_lattice_mem
  translation
    | .r _ => 0
    | .sr _ => squareDiagonalHalf
  translation_mul := by
    rintro (i | i) (j | j)
    · simp
    · rw [DihedralGroup.r_mul_sr]
      change squareDiagonalHalf =
        squareQuarterTurnMirrorAction.linearTorus (DihedralGroup.r i)
          squareDiagonalHalf + 0
      rw [squareQuarterTurnDihedral_diagonalHalf, add_zero]
    · simp
    · rw [DihedralGroup.sr_mul_sr]
      change 0 = squareQuarterTurnMirrorAction.linearTorus (DihedralGroup.sr i)
          squareDiagonalHalf + squareDiagonalHalf
      rw [squareQuarterTurnDihedral_diagonalHalf,
        squareDiagonalHalf_add_self_local]

theorem squareQuarterTurnGlideAction_effective :
    Function.Injective squareQuarterTurnGlideAction.linear :=
  squareQuarterTurnDihedralLinear_effective

private theorem squareDihedralMap_glide_eq_mirror_add_half
    (i : Fin 4) (p : UnitAddCircle × UnitAddCircle) :
    squareDihedralMap true (i, true) p =
      squareDihedralMap false (i, true) p +
        (((1 / 2 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)) := by
  have hHalf : -((1 / 2 : ℝ) : UnitAddCircle) =
      ((1 / 2 : ℝ) : UnitAddCircle) :=
    neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half
  have hHalf' : -(((2 : ℝ)⁻¹ : ℝ) : UnitAddCircle) =
      (((2 : ℝ)⁻¹ : ℝ) : UnitAddCircle) := by
    simpa [one_div] using hHalf
  rw [squareDihedralMap_false_apply]
  fin_cases i <;>
    simp [squareDihedralMap, squareGlideMap, doubleGlideCirclePair,
      squareQuarterTurnNormalForm, quarterTurnCirclePair, hHalf'] <;>
    try constructor <;> abel
  all_goals exact add_comm _ _

set_option maxHeartbeats 400000 in
private theorem latticeCoordinate_add_diagonalHalf
    (p : UnitAddCircle × UnitAddCircle) :
    (latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0) p +
        squareDiagonalHalf =
      (latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0)
        (p + (((1 / 2 : ℝ) : UnitAddCircle),
          ((1 / 2 : ℝ) : UnitAddCircle))) := by
  rcases p with ⟨x, y⟩
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      change (latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0)
            ((x : UnitAddCircle), (y : UnitAddCircle)) + squareDiagonalHalf =
        (latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0)
          (((x : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle)),
            ((y : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle)))
      rw [← AddCircle.coe_add, ← AddCircle.coe_add]
      rw [latticeCoordinateHomeomorphAt_coe,
        latticeCoordinateHomeomorphAt_coe, zero_add, zero_add,
        squareDiagonalHalf, squareHorizontalHalf, squareVerticalHalf]
      repeat' rw [← QuotientAddGroup.mk_add]
      congr 1
      module

private theorem squareQuarterTurnGlideAction_eval
    (i : SquareGlideIndex) (p : UnitAddCircle × UnitAddCircle) :
    letI := squareQuarterTurnGlideAction.torusMulAction
    squareQuarterTurnIndexEquiv i •
        (latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0) p =
      (latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0)
        (squareDihedralMap true i p) := by
  let _ := squareQuarterTurnGlideAction.torusMulAction
  have hm : squareQuarterTurnMirrorAction.linearTorus
        (squareQuarterTurnIndexEquiv i)
        ((latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0) p) =
      (latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0)
        (squareDihedralMap false i p) := by
    let _ := squareQuarterTurnMirrorAction.torusMulAction
    have h := squareQuarterTurnMirrorAction_eval i p
    change squareQuarterTurnMirrorAction.linearTorus
          (squareQuarterTurnIndexEquiv i)
          ((latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0) p) +
        squareQuarterTurnMirrorAction.translation (squareQuarterTurnIndexEquiv i) = _ at h
    rw [show squareQuarterTurnMirrorAction.translation
      (squareQuarterTurnIndexEquiv i) = 0 from rfl, add_zero] at h
    exact h
  rcases i with ⟨i, b⟩
  change squareQuarterTurnGlideAction.linearTorus
        (squareQuarterTurnIndexEquiv (i, b))
        ((latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0) p) +
      squareQuarterTurnGlideAction.translation
        (squareQuarterTurnIndexEquiv (i, b)) = _
  change squareQuarterTurnMirrorAction.linearTorus
        (squareQuarterTurnIndexEquiv (i, b))
        ((latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0) p) +
      squareQuarterTurnGlideAction.translation
        (squareQuarterTurnIndexEquiv (i, b)) = _
  cases b
  · have hmaps : squareDihedralMap true (i, false) p =
        squareDihedralMap false (i, false) p := by
      rw [squareDihedralMap_false_apply]
      simp [squareDihedralMap, squareGlideMap]
    rw [show squareQuarterTurnGlideAction.translation
        (squareQuarterTurnIndexEquiv (i, false)) = 0 by rfl,
      add_zero, hm, hmaps]
  · rw [show squareQuarterTurnGlideAction.translation
        (squareQuarterTurnIndexEquiv (i, true)) = squareDiagonalHalf by
          rfl, hm, latticeCoordinate_add_diagonalHalf,
        squareDihedralMap_glide_eq_mirror_add_half]

/-- The diagonal-half translated square dihedral action realizes `p4g`. -/
theorem square_p4g_realization :
    squareQuarterTurnGlideAction.IsOtherReversingAffineNormalForm
      (squareQuarterTurnIndexEquiv (1, false))
      (squareQuarterTurnIndexEquiv (0, true)) .p4g := by
  let _ := squareQuarterTurnGlideAction.torusMulAction
  refine ⟨latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0,
    squareQuarterTurnIndexEquiv, ?_, ?_, ?_⟩
  · intro p
    simpa using squareQuarterTurnGlideAction_eval (1, false) p
  · intro p
    simpa using squareQuarterTurnGlideAction_eval (0, true) p
  · exact squareQuarterTurnGlideAction_eval

end AffineTorusAction

end


end MinMax.FlatTorus
