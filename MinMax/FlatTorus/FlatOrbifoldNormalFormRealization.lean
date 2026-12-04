import MinMax.FlatTorus.FlatOrbifoldOtherNormalForms
import MinMax.FlatTorus.FlatOrbifoldRotationNormalForms
import MinMax.FlatTorus.TrivialAffineSpectrum

/-!
# Concrete realizations of flat-orbifold normal forms

This module constructs finite affine actions on explicit Euclidean period
lattices and verifies their exact crystallographic normal-form predicates.
-/

namespace MinMax.FlatTorus

noncomputable section

/-- The orthonormal coordinate basis, regarded as the standard square lattice. -/
def squareLatticeBasis : LatticeBasis :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The two-element group used for the elementary square involutions. -/
structure SquareInvolutionGroup where
  flip : Bool
  deriving DecidableEq, Fintype

@[reducible] def squareInvolutionGroup : Group SquareInvolutionGroup where
  mul g h := ⟨g.flip != h.flip⟩
  mul_assoc := by
    rintro ⟨g⟩ ⟨h⟩ ⟨k⟩
    cases g <;> cases h <;> cases k <;> rfl
  one := ⟨false⟩
  one_mul := by rintro ⟨g⟩; cases g <;> rfl
  mul_one := by rintro ⟨g⟩; cases g <;> rfl
  inv g := g
  inv_mul_cancel := by rintro ⟨g⟩; cases g <;> rfl

attribute [instance] squareInvolutionGroup

/-- The nonidentity element of the square involution group. -/
def squareInvolution : SquareInvolutionGroup := ⟨true⟩

/-- The four-element group of independent coordinate sign changes. -/
structure SquareKleinGroup where
  first : Bool
  second : Bool
  deriving DecidableEq, Fintype

@[reducible] def squareKleinGroup : CommGroup SquareKleinGroup where
  mul g h := ⟨g.first != h.first, g.second != h.second⟩
  mul_assoc := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  mul_comm := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  one := ⟨false, false⟩
  one_mul := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  mul_one := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  inv g := g
  inv_mul_cancel := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl

attribute [instance] squareKleinGroup

/-- Simultaneous inversion in the square Klein group. -/
def squareKleinHalfTurn : SquareKleinGroup := ⟨true, true⟩

/-- Reflection in the first coordinate axis in the square Klein group. -/
def squareKleinReflection : SquareKleinGroup := ⟨false, true⟩

private def involutionLinear (J : Plane ≃ₗᵢ[ℝ] Plane) (hJ : J * J = 1) :
    SquareInvolutionGroup →* (Plane ≃ₗᵢ[ℝ] Plane) where
  toFun g := if g.flip then J else 1
  map_one' := rfl
  map_mul' := by
    rintro ⟨g⟩ ⟨h⟩
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · change 1 = J * J
      exact hJ.symm

private theorem square_isometry_lattice_mem_of_basis_mem (J : Plane ≃ₗᵢ[ℝ] Plane)
    (hJ : ∀ i, J (squareLatticeBasis i) ∈ lattice squareLatticeBasis)
    (z : lattice squareLatticeBasis) :
    J (z : Plane) ∈ lattice squareLatticeBasis := by
  refine Submodule.span_induction (p := fun x _ => J x ∈ lattice squareLatticeBasis)
    (fun _ hx => ?_) (by simp) (fun _ _ _ _ hx hy => by simpa using add_mem hx hy)
    (fun n _ _ hx => by simpa using (lattice squareLatticeBasis).smul_mem n hx) z.property
  obtain ⟨i, rfl⟩ := hx
  exact hJ i

private theorem mapTorus_identity
    (h : ∀ z : lattice squareLatticeBasis,
      (1 : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) ∈ lattice squareLatticeBasis)
    (x : Torus squareLatticeBasis) :
    mapTorus squareLatticeBasis (1 : Plane ≃ₗᵢ[ℝ] Plane).toLinearEquiv.toLinearMap h x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H x => rfl

private def involutionAffineAction (J : Plane ≃ₗᵢ[ℝ] Plane) (hJ : J * J = 1)
    (hLat : ∀ z : lattice squareLatticeBasis,
      J (z : Plane) ∈ lattice squareLatticeBasis)
    (t : Torus squareLatticeBasis)
    (ht : mapTorus squareLatticeBasis J.toLinearEquiv.toLinearMap hLat t + t = 0) :
    AffineTorusAction SquareInvolutionGroup squareLatticeBasis where
  linear := involutionLinear J hJ
  lattice_mem g z := by
    rcases g with ⟨g⟩
    cases g
    · exact z.property
    · exact hLat z
  translation g := if g.flip then t else 0
  translation_mul g h := by
    rcases g with ⟨g⟩
    rcases h with ⟨h⟩
    cases g <;> cases h
    · change 0 = mapTorus squareLatticeBasis
          (1 : Plane ≃ₗᵢ[ℝ] Plane).toLinearEquiv.toLinearMap _ 0 + 0
      simp
    · change t = mapTorus squareLatticeBasis
          (1 : Plane ≃ₗᵢ[ℝ] Plane).toLinearEquiv.toLinearMap _ t + 0
      rw [add_zero]
      induction t using QuotientAddGroup.induction_on with
      | H x => rfl
    · change t = mapTorus squareLatticeBasis J.toLinearEquiv.toLinearMap hLat 0 + t
      simp
    · change 0 = mapTorus squareLatticeBasis J.toLinearEquiv.toLinearMap hLat t + t
      exact ht.symm

private def squareHalfTurn : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.neg ℝ

private def squareReflection : Plane ≃ₗᵢ[ℝ] Plane :=
  planeComplex.trans (Complex.conjLIE.trans planeComplex.symm)

private def squareOtherReflection : Plane ≃ₗᵢ[ℝ] Plane :=
  squareHalfTurn * squareReflection

private theorem squareReflection_apply_basis_zero :
    squareReflection (squareLatticeBasis 0) = squareLatticeBasis 0 := by
  apply planeComplex.injective
  simp [squareReflection, squareLatticeBasis, planeComplex, EuclideanSpace.basisFun_apply]

private theorem squareReflection_apply_basis_one :
    squareReflection (squareLatticeBasis 1) = -squareLatticeBasis 1 := by
  apply planeComplex.injective
  simp [squareReflection, squareLatticeBasis, planeComplex, EuclideanSpace.basisFun_apply]

private theorem squareReflection_sq : squareReflection * squareReflection = 1 := by
  apply LinearIsometryEquiv.ext
  intro p
  apply planeComplex.injective
  simp [squareReflection]

private theorem squareReflection_lattice_mem (z : lattice squareLatticeBasis) :
    squareReflection (z : Plane) ∈ lattice squareLatticeBasis := by
  apply square_isometry_lattice_mem_of_basis_mem squareReflection
  rintro ⟨i, hi⟩
  interval_cases i
  · have h : (⟨0, hi⟩ : Fin 2) = 0 := Fin.ext rfl
    rw [h, squareReflection_apply_basis_zero]
    exact Submodule.subset_span (Set.mem_range_self 0)
  · have h : (⟨1, hi⟩ : Fin 2) = 1 := Fin.ext rfl
    rw [h, squareReflection_apply_basis_one]
    exact (lattice squareLatticeBasis).neg_mem
      (Submodule.subset_span (Set.mem_range_self 1))

private theorem squareHalfTurn_sq : squareHalfTurn * squareHalfTurn = 1 := by
  ext p i
  simp [squareHalfTurn]

private theorem squareHalfTurn_lattice_mem (z : lattice squareLatticeBasis) :
    squareHalfTurn (z : Plane) ∈ lattice squareLatticeBasis := by
  exact (lattice squareLatticeBasis).neg_mem z.property

private theorem squareOtherReflection_lattice_mem (z : lattice squareLatticeBasis) :
    squareOtherReflection (z : Plane) ∈ lattice squareLatticeBasis := by
  exact squareHalfTurn_lattice_mem
    ⟨squareReflection z, squareReflection_lattice_mem z⟩

private def squareKleinLinear : SquareKleinGroup →* (Plane ≃ₗᵢ[ℝ] Plane) where
  toFun g := match g.first, g.second with
    | false, false => 1
    | true, false => squareOtherReflection
    | false, true => squareReflection
    | true, true => squareHalfTurn
  map_one' := rfl
  map_mul' := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    change (match a != c, b != d with
      | false, false => 1
      | true, false => squareOtherReflection
      | false, true => squareReflection
      | true, true => squareHalfTurn) =
      (match a, b with
        | false, false => 1
        | true, false => squareOtherReflection
        | false, true => squareReflection
        | true, true => squareHalfTurn) *
      (match c, d with
        | false, false => 1
        | true, false => squareOtherReflection
        | false, true => squareReflection
        | true, true => squareHalfTurn)
    cases a <;> cases b <;> cases c <;> cases d <;>
      apply LinearIsometryEquiv.ext <;> intro p <;>
      apply planeComplex.injective <;>
      simp [squareOtherReflection, squareReflection, squareHalfTurn]

private theorem squareKlein_lattice_mem (g : SquareKleinGroup)
    (z : lattice squareLatticeBasis) :
    squareKleinLinear g (z : Plane) ∈ lattice squareLatticeBasis := by
  rcases g with ⟨a, b⟩
  cases a <;> cases b
  · exact z.property
  · exact squareReflection_lattice_mem z
  · exact squareOtherReflection_lattice_mem z
  · exact squareHalfTurn_lattice_mem z

/-- The linear half-turn action on the standard square torus. -/
def squareHalfTurnAction :
    AffineTorusAction SquareInvolutionGroup squareLatticeBasis :=
  involutionAffineAction squareHalfTurn squareHalfTurn_sq squareHalfTurn_lattice_mem 0 (by simp)

/-- The reflection in the first coordinate axis on the standard square torus. -/
def squareMirrorAction :
    AffineTorusAction SquareInvolutionGroup squareLatticeBasis :=
  involutionAffineAction squareReflection squareReflection_sq squareReflection_lattice_mem 0 (by simp)

/-- The horizontal half-period on the standard square torus. -/
def squareHorizontalHalf : Torus squareLatticeBasis :=
  (((1 / 2 : ℝ) • squareLatticeBasis 0 : Plane) : Torus squareLatticeBasis)

/-- The vertical half-period on the standard square torus. -/
def squareVerticalHalf : Torus squareLatticeBasis :=
  (((1 / 2 : ℝ) • squareLatticeBasis 1 : Plane) : Torus squareLatticeBasis)

/-- The diagonal half-period on the standard square torus. -/
def squareDiagonalHalf : Torus squareLatticeBasis :=
  squareHorizontalHalf + squareVerticalHalf

private theorem squareHorizontalHalf_add_self :
    squareHorizontalHalf + squareHorizontalHalf = 0 := by
  rw [squareHorizontalHalf, ← QuotientAddGroup.mk_add]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change (1 / 2 : ℝ) • squareLatticeBasis 0 +
      (1 / 2 : ℝ) • squareLatticeBasis 0 ∈ lattice squareLatticeBasis
  have hvec : (1 / 2 : ℝ) • squareLatticeBasis 0 +
      (1 / 2 : ℝ) • squareLatticeBasis 0 = squareLatticeBasis 0 := by module
  rw [hvec]
  exact Submodule.subset_span (Set.mem_range_self 0)

private theorem squareVerticalHalf_add_self :
    squareVerticalHalf + squareVerticalHalf = 0 := by
  rw [squareVerticalHalf, ← QuotientAddGroup.mk_add]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change (1 / 2 : ℝ) • squareLatticeBasis 1 +
      (1 / 2 : ℝ) • squareLatticeBasis 1 ∈ lattice squareLatticeBasis
  have hvec : (1 / 2 : ℝ) • squareLatticeBasis 1 +
      (1 / 2 : ℝ) • squareLatticeBasis 1 = squareLatticeBasis 1 := by module
  rw [hvec]
  exact Submodule.subset_span (Set.mem_range_self 1)

private theorem squareDiagonalHalf_add_self :
    squareDiagonalHalf + squareDiagonalHalf = 0 := by
  rw [squareDiagonalHalf]
  calc
    (squareHorizontalHalf + squareVerticalHalf) +
        (squareHorizontalHalf + squareVerticalHalf) =
        (squareHorizontalHalf + squareHorizontalHalf) +
          (squareVerticalHalf + squareVerticalHalf) := by abel
    _ = 0 := by rw [squareHorizontalHalf_add_self, squareVerticalHalf_add_self, add_zero]

private theorem squareReflection_horizontalHalf :
    mapTorus squareLatticeBasis squareReflection.toLinearEquiv.toLinearMap
      squareReflection_lattice_mem squareHorizontalHalf = squareHorizontalHalf := by
  rw [squareHorizontalHalf, mapTorus_coe]
  congr 1
  change squareReflection ((1 / 2 : ℝ) • squareLatticeBasis 0) =
    (1 / 2 : ℝ) • squareLatticeBasis 0
  rw [map_smul, squareReflection_apply_basis_zero]

private theorem squareOtherReflection_apply_basis_zero :
    squareOtherReflection (squareLatticeBasis 0) = -squareLatticeBasis 0 := by
  simp [squareOtherReflection, squareHalfTurn, squareReflection_apply_basis_zero]

private theorem squareHalfTurn_apply_basis_zero :
    squareHalfTurn (squareLatticeBasis 0) = -squareLatticeBasis 0 := rfl

private theorem squareHalfTurn_ne_one : squareHalfTurn ≠ 1 := by
  intro h
  have he := congrArg (fun J : Plane ≃ₗᵢ[ℝ] Plane => J (squareLatticeBasis 0)) h
  change -(squareLatticeBasis 0) = squareLatticeBasis 0 at he
  have hn := congrArg (fun p : Plane => p 0) he
  norm_num [squareLatticeBasis, EuclideanSpace.basisFun_apply] at hn

private theorem squareReflection_ne_one : squareReflection ≠ 1 := by
  intro h
  have he := congrArg (fun J : Plane ≃ₗᵢ[ℝ] Plane => J (squareLatticeBasis 1)) h
  rw [squareReflection_apply_basis_one] at he
  change -squareLatticeBasis 1 = squareLatticeBasis 1 at he
  have hn := congrArg (fun p : Plane => p 1) he
  norm_num [squareLatticeBasis, EuclideanSpace.basisFun_apply] at hn

private theorem squareOtherReflection_ne_one : squareOtherReflection ≠ 1 := by
  intro h
  have he := congrArg (fun J : Plane ≃ₗᵢ[ℝ] Plane => J (squareLatticeBasis 0)) h
  rw [squareOtherReflection_apply_basis_zero] at he
  change -squareLatticeBasis 0 = squareLatticeBasis 0 at he
  have hn := congrArg (fun p : Plane => p 0) he
  norm_num [squareLatticeBasis, EuclideanSpace.basisFun_apply] at hn

private theorem squareHorizontalHalf_neg : -squareHorizontalHalf = squareHorizontalHalf :=
  neg_eq_iff_add_eq_zero.mpr squareHorizontalHalf_add_self

private theorem squareOtherReflection_apply_basis_one :
    squareOtherReflection (squareLatticeBasis 1) = squareLatticeBasis 1 := by
  simp [squareOtherReflection, squareHalfTurn, squareReflection_apply_basis_one]

private theorem squareHalfTurn_apply_basis_one :
    squareHalfTurn (squareLatticeBasis 1) = -squareLatticeBasis 1 := rfl

private theorem squareVerticalHalf_neg : -squareVerticalHalf = squareVerticalHalf :=
  neg_eq_iff_add_eq_zero.mpr squareVerticalHalf_add_self

private theorem squareKleinLinear_horizontalHalf (g : SquareKleinGroup) :
    mapTorus squareLatticeBasis (squareKleinLinear g).toLinearEquiv.toLinearMap
      (squareKlein_lattice_mem g) squareHorizontalHalf =
      squareHorizontalHalf := by
  rcases g with ⟨a, b⟩
  cases a <;> cases b
  · apply mapTorus_identity
  · exact squareReflection_horizontalHalf
  · rw [squareHorizontalHalf, mapTorus_coe]
    change (((squareOtherReflection ((1 / 2 : ℝ) • squareLatticeBasis 0) : Plane) :
      Torus squareLatticeBasis)) = squareHorizontalHalf
    rw [map_smul, squareOtherReflection_apply_basis_zero]
    rw [smul_neg, QuotientAddGroup.mk_neg]
    change (-squareHorizontalHalf) = squareHorizontalHalf
    exact squareHorizontalHalf_neg
  · rw [squareHorizontalHalf, mapTorus_coe]
    change (((squareHalfTurn ((1 / 2 : ℝ) • squareLatticeBasis 0) : Plane) :
      Torus squareLatticeBasis)) = squareHorizontalHalf
    rw [map_smul, squareHalfTurn_apply_basis_zero]
    rw [smul_neg, QuotientAddGroup.mk_neg]
    change (-squareHorizontalHalf) = squareHorizontalHalf
    exact squareHorizontalHalf_neg

private theorem squareKleinLinear_verticalHalf (g : SquareKleinGroup) :
    mapTorus squareLatticeBasis (squareKleinLinear g).toLinearEquiv.toLinearMap
      (squareKlein_lattice_mem g) squareVerticalHalf = squareVerticalHalf := by
  rcases g with ⟨a, b⟩
  cases a <;> cases b
  · apply mapTorus_identity
  · rw [squareVerticalHalf, mapTorus_coe]
    change (((squareReflection ((1 / 2 : ℝ) • squareLatticeBasis 1) : Plane) :
      Torus squareLatticeBasis)) = squareVerticalHalf
    rw [map_smul, squareReflection_apply_basis_one, smul_neg, QuotientAddGroup.mk_neg]
    change (-squareVerticalHalf) = squareVerticalHalf
    exact squareVerticalHalf_neg
  · rw [squareVerticalHalf, mapTorus_coe]
    change (((squareOtherReflection ((1 / 2 : ℝ) • squareLatticeBasis 1) : Plane) :
      Torus squareLatticeBasis)) = squareVerticalHalf
    rw [map_smul, squareOtherReflection_apply_basis_one]
    rfl
  · rw [squareVerticalHalf, mapTorus_coe]
    change (((squareHalfTurn ((1 / 2 : ℝ) • squareLatticeBasis 1) : Plane) :
      Torus squareLatticeBasis)) = squareVerticalHalf
    rw [map_smul, squareHalfTurn_apply_basis_one, smul_neg, QuotientAddGroup.mk_neg]
    change (-squareVerticalHalf) = squareVerticalHalf
    exact squareVerticalHalf_neg

private theorem squareKleinLinear_diagonalHalf (g : SquareKleinGroup) :
    mapTorus squareLatticeBasis (squareKleinLinear g).toLinearEquiv.toLinearMap
      (squareKlein_lattice_mem g) squareDiagonalHalf = squareDiagonalHalf := by
  rw [squareDiagonalHalf, map_add, squareKleinLinear_horizontalHalf,
    squareKleinLinear_verticalHalf]

/-- The reflection followed by a horizontal half-period translation. -/
def squareGlideAction :
    AffineTorusAction SquareInvolutionGroup squareLatticeBasis :=
  involutionAffineAction squareReflection squareReflection_sq squareReflection_lattice_mem
    squareHorizontalHalf (by
      rw [squareReflection_horizontalHalf, squareHorizontalHalf_add_self])

/-- The linear Klein four action by the two coordinate reflections. -/
def squareDoubleMirrorAction :
    AffineTorusAction SquareKleinGroup squareLatticeBasis where
  linear := squareKleinLinear
  lattice_mem := squareKlein_lattice_mem
  translation _ := 0
  translation_mul _ _ := by simp

/-- The Klein four action in which the second sign bit carries a horizontal
half-period translation. -/
def squareReflectionGlideAction :
    AffineTorusAction SquareKleinGroup squareLatticeBasis where
  linear := squareKleinLinear
  lattice_mem := squareKlein_lattice_mem
  translation g := if g.second then squareHorizontalHalf else 0
  translation_mul g h := by
    rcases g with ⟨a, b⟩
    rcases h with ⟨c, d⟩
    change (if b != d then squareHorizontalHalf else 0) =
      mapTorus squareLatticeBasis (squareKleinLinear ⟨a, b⟩).toLinearEquiv.toLinearMap
        (squareKlein_lattice_mem ⟨a, b⟩)
        (if d then squareHorizontalHalf else 0) +
      if b then squareHorizontalHalf else 0
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [squareKleinLinear_horizontalHalf, squareHorizontalHalf_add_self]

/-- The Klein four action in which the two reversing sign changes carry the
diagonal half-period translation. -/
def squareDoubleGlideAction :
    AffineTorusAction SquareKleinGroup squareLatticeBasis where
  linear := squareKleinLinear
  lattice_mem := squareKlein_lattice_mem
  translation g := if g.first != g.second then squareDiagonalHalf else 0
  translation_mul g h := by
    rcases g with ⟨a, b⟩
    rcases h with ⟨c, d⟩
    change (if (a != c) != (b != d) then squareDiagonalHalf else 0) =
      mapTorus squareLatticeBasis (squareKleinLinear ⟨a, b⟩).toLinearEquiv.toLinearMap
        (squareKlein_lattice_mem ⟨a, b⟩)
        (if c != d then squareDiagonalHalf else 0) +
      if a != b then squareDiagonalHalf else 0
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [squareKleinLinear_diagonalHalf, squareDiagonalHalf_add_self]

namespace AffineTorusAction

/-- The standard square torus with the trivial action realizes `p1`. -/
theorem square_p1_realization :
    (trivialAction squareLatticeBasis).IsRotationAffineNormalForm 1 .p1 := by
  let _ := (trivialAction squareLatticeBasis).torusMulAction
  refine ⟨fun k => Subsingleton.elim k 1, latticeCoordinateHomeomorph squareLatticeBasis, ?_⟩
  intro p
  rw [Subsingleton.elim (1 : TrivialGroup) 1, one_smul]

private theorem involutionAffineAction_effective
    (J : Plane ≃ₗᵢ[ℝ] Plane) (hJ : J * J = 1)
    (hLat : ∀ z : lattice squareLatticeBasis,
      J (z : Plane) ∈ lattice squareLatticeBasis)
    (t : Torus squareLatticeBasis)
    (ht : mapTorus squareLatticeBasis J.toLinearEquiv.toLinearMap hLat t + t = 0)
    (hne : J ≠ 1) :
    ∀ g : SquareInvolutionGroup,
      (involutionAffineAction J hJ hLat t ht).linear g = 1 →
      (involutionAffineAction J hJ hLat t ht).translation g = 0 → g = 1 := by
  rintro ⟨g⟩ h _
  cases g
  · rfl
  · exact False.elim (hne h)

/-- The square half-turn action is effective. -/
theorem squareHalfTurnAction_effective :
    ∀ g : SquareInvolutionGroup,
      squareHalfTurnAction.linear g = 1 → squareHalfTurnAction.translation g = 0 → g = 1 :=
  involutionAffineAction_effective squareHalfTurn squareHalfTurn_sq
    squareHalfTurn_lattice_mem 0 (by simp) squareHalfTurn_ne_one

/-- The square mirror action is effective. -/
theorem squareMirrorAction_effective :
    ∀ g : SquareInvolutionGroup,
      squareMirrorAction.linear g = 1 → squareMirrorAction.translation g = 0 → g = 1 :=
  involutionAffineAction_effective squareReflection squareReflection_sq
    squareReflection_lattice_mem 0 (by simp) squareReflection_ne_one

/-- The square glide action is effective. -/
theorem squareGlideAction_effective :
    ∀ g : SquareInvolutionGroup,
      squareGlideAction.linear g = 1 → squareGlideAction.translation g = 0 → g = 1 :=
  involutionAffineAction_effective squareReflection squareReflection_sq
    squareReflection_lattice_mem squareHorizontalHalf (by
      rw [squareReflection_horizontalHalf, squareHorizontalHalf_add_self]) squareReflection_ne_one

/-- The standard simultaneous inversion realizes `p2`. -/
theorem square_p2_realization :
    squareHalfTurnAction.IsRotationAffineNormalForm squareInvolution .p2 := by
  let _ := squareHalfTurnAction.torusMulAction
  have hne : squareHalfTurn ≠ 1 := by
    intro h
    have he := congrArg (fun J : Plane ≃ₗᵢ[ℝ] Plane => J (squareLatticeBasis 0)) h
    change -(squareLatticeBasis 0) = squareLatticeBasis 0 at he
    have hn := congrArg (fun p : Plane => p 0) he
    norm_num [squareLatticeBasis, EuclideanSpace.basisFun_apply] at hn
  have hsq : squareHalfTurn ^ 2 = 1 := by simpa [pow_two] using squareHalfTurn_sq
  have hOrder : orderOf squareHalfTurn = 2 := by
    have hdvd : orderOf squareHalfTurn ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hsq
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exact False.elim (hne (orderOf_eq_one_iff.mp h))
    · exact h
  refine ⟨hOrder, ?_, latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0, ?_⟩
  · rintro ⟨g⟩
    cases g
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers squareInvolution
  · rintro ⟨a, b⟩
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b =>
        rw [latticeCoordinateHomeomorphAt_coe]
        change squareHalfTurnAction.linearTorus squareInvolution
            (0 + ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis)) + squareHalfTurnAction.translation squareInvolution = _
        rw [zero_add]
        change mapTorus squareLatticeBasis
            (squareHalfTurnAction.linear squareInvolution).toLinearEquiv.toLinearMap
              (squareHalfTurnAction.lattice_mem squareInvolution)
              ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
                Torus squareLatticeBasis) + squareHalfTurnAction.translation squareInvolution = _
        rw [mapTorus_coe]
        change ((squareHalfTurn (a • squareLatticeBasis 0 + b • squareLatticeBasis 1) : Plane) :
            Torus squareLatticeBasis) + 0 = _
        rw [add_zero]
        change ((squareHalfTurn (a • squareLatticeBasis 0 + b • squareLatticeBasis 1) : Plane) :
            Torus squareLatticeBasis) =
          latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0
            (-(a : UnitAddCircle), -(b : UnitAddCircle))
        rw [← AddCircle.coe_neg, ← AddCircle.coe_neg]
        rw [latticeCoordinateHomeomorphAt_coe]
        rw [zero_add]
        change ((squareHalfTurn (a • squareLatticeBasis 0 + b • squareLatticeBasis 1) : Plane) :
            Torus squareLatticeBasis) =
          ((-a • squareLatticeBasis 0 + -b • squareLatticeBasis 1 : Plane) :
            Torus squareLatticeBasis)
        congr 1
        simp [squareHalfTurn]
        abel

/-- The standard coordinate reflection realizes `pm`. -/
theorem square_pm_realization :
    squareMirrorAction.IsOtherReversingAffineNormalForm 1 squareInvolution .pm := by
  let _ := squareMirrorAction.torusMulAction
  refine ⟨latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0, ?_⟩
  rintro ⟨a, b⟩
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    induction b using QuotientAddGroup.induction_on with
    | H b =>
      rw [latticeCoordinateHomeomorphAt_coe]
      change squareMirrorAction.linearTorus squareInvolution
          (0 + ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
            Torus squareLatticeBasis)) + squareMirrorAction.translation squareInvolution = _
      rw [zero_add]
      change mapTorus squareLatticeBasis
          (squareMirrorAction.linear squareInvolution).toLinearEquiv.toLinearMap
            (squareMirrorAction.lattice_mem squareInvolution)
            ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis) + squareMirrorAction.translation squareInvolution = _
      rw [mapTorus_coe]
      change ((squareReflection (a • squareLatticeBasis 0 + b • squareLatticeBasis 1) : Plane) :
          Torus squareLatticeBasis) + 0 = _
      rw [add_zero]
      rw [show circleReflectionWithShift 0
          ((a : UnitAddCircle), (b : UnitAddCircle)) =
          ((a : UnitAddCircle), -(b : UnitAddCircle)) by
        simp [circleReflectionWithShift]]
      change ((squareReflection (a • squareLatticeBasis 0 + b • squareLatticeBasis 1) : Plane) :
          Torus squareLatticeBasis) =
        latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0
          ((a : UnitAddCircle), -(b : UnitAddCircle))
      rw [← AddCircle.coe_neg, latticeCoordinateHomeomorphAt_coe, zero_add]
      congr 1
      rw [map_add, map_smul, map_smul]
      change a • squareReflection (squareLatticeBasis 0) +
          b • squareReflection (squareLatticeBasis 1) = _
      rw [squareReflection_apply_basis_zero, squareReflection_apply_basis_one]
      module

/-- The standard horizontal half-period glide realizes `pg`. -/
theorem square_pg_realization :
    squareGlideAction.IsOtherReversingAffineNormalForm 1 squareInvolution .pg := by
  let _ := squareGlideAction.torusMulAction
  refine ⟨latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0, ?_⟩
  rintro ⟨a, b⟩
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    induction b using QuotientAddGroup.induction_on with
    | H b =>
      rw [latticeCoordinateHomeomorphAt_coe]
      change squareGlideAction.linearTorus squareInvolution
          (0 + ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
            Torus squareLatticeBasis)) + squareGlideAction.translation squareInvolution = _
      rw [zero_add]
      change mapTorus squareLatticeBasis
          (squareGlideAction.linear squareInvolution).toLinearEquiv.toLinearMap
            (squareGlideAction.lattice_mem squareInvolution)
            ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis) + squareHorizontalHalf = _
      rw [mapTorus_coe, squareHorizontalHalf, ← QuotientAddGroup.mk_add]
      rw [show circleReflectionWithShift unitCircleHalf
          ((a : UnitAddCircle), (b : UnitAddCircle)) =
          (((a + 1 / 2 : ℝ) : UnitAddCircle), -(b : UnitAddCircle)) by
        apply Prod.ext
        · change (a : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) = _
          rw [← AddCircle.coe_add]
        · rfl]
      rw [← AddCircle.coe_neg, latticeCoordinateHomeomorphAt_coe, zero_add]
      congr 1
      rw [map_add, map_smul, map_smul]
      change a • squareReflection (squareLatticeBasis 0) +
          b • squareReflection (squareLatticeBasis 1) +
          (1 / 2 : ℝ) • squareLatticeBasis 0 = _
      rw [squareReflection_apply_basis_zero, squareReflection_apply_basis_one]
      module

/-- The two coordinate reflections and their half turn realize `pmm`. -/
theorem square_pmm_realization :
    squareDoubleMirrorAction.IsRotationTwoAffineNormalForm
      squareKleinHalfTurn squareKleinReflection .pmm := by
  let _ := squareDoubleMirrorAction.torusMulAction
  let E := latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0
  refine ⟨E, ?_, ?_⟩
  · rintro ⟨a, b⟩
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b =>
        rw [latticeCoordinateHomeomorphAt_coe]
        change squareDoubleMirrorAction.linearTorus squareKleinHalfTurn
            (0 + ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis)) + 0 = _
        rw [zero_add, add_zero]
        change mapTorus squareLatticeBasis squareHalfTurn.toLinearEquiv.toLinearMap
            squareHalfTurn_lattice_mem
            ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis) = _
        rw [mapTorus_coe]
        change ((squareHalfTurn (a • squareLatticeBasis 0 + b • squareLatticeBasis 1) : Plane) :
            Torus squareLatticeBasis) = E (-(a : UnitAddCircle), -(b : UnitAddCircle))
        rw [← AddCircle.coe_neg, ← AddCircle.coe_neg, latticeCoordinateHomeomorphAt_coe,
          zero_add]
        congr 1
        simp [squareHalfTurn]
        abel
  · rintro ⟨a, b⟩
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b =>
        rw [latticeCoordinateHomeomorphAt_coe]
        change squareDoubleMirrorAction.linearTorus squareKleinReflection
            (0 + ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis)) + 0 = _
        rw [zero_add, add_zero]
        change mapTorus squareLatticeBasis squareReflection.toLinearEquiv.toLinearMap
            squareReflection_lattice_mem
            ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis) = _
        rw [mapTorus_coe]
        change ((squareReflection (a • squareLatticeBasis 0 + b • squareLatticeBasis 1) : Plane) :
            Torus squareLatticeBasis) = E ((a : UnitAddCircle), -(b : UnitAddCircle))
        rw [← AddCircle.coe_neg, latticeCoordinateHomeomorphAt_coe, zero_add]
        congr 1
        rw [map_add, map_smul, map_smul, squareReflection_apply_basis_zero,
          squareReflection_apply_basis_one]
        module

/-- The reflection--glide Klein action realizes `pmg`. -/
theorem square_pmg_realization :
    squareReflectionGlideAction.IsRotationTwoAffineNormalForm
      squareKleinHalfTurn squareKleinReflection .pmg := by
  let _ := squareReflectionGlideAction.torusMulAction
  let E := latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0
  refine ⟨squareKleinReflection, Or.inl rfl, E, ?_, ?_⟩
  · rintro ⟨a, b⟩
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b =>
        rw [latticeCoordinateHomeomorphAt_coe]
        change squareReflectionGlideAction.linearTorus squareKleinHalfTurn
            (0 + ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis)) + squareHorizontalHalf = _
        rw [zero_add]
        change mapTorus squareLatticeBasis squareHalfTurn.toLinearEquiv.toLinearMap
            squareHalfTurn_lattice_mem
            ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis) + squareHorizontalHalf = _
        rw [mapTorus_coe, squareHorizontalHalf, ← QuotientAddGroup.mk_add]
        change _ = E ((-(a : UnitAddCircle) + unitCircleHalf), -(b : UnitAddCircle))
        change _ = E (((-a + 1 / 2 : ℝ) : UnitAddCircle), -(b : UnitAddCircle))
        rw [← AddCircle.coe_neg, latticeCoordinateHomeomorphAt_coe, zero_add]
        congr 1
        simp [squareHalfTurn]
        module
  · rintro ⟨a, b⟩
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b =>
        rw [latticeCoordinateHomeomorphAt_coe]
        change squareReflectionGlideAction.linearTorus squareKleinReflection
            (0 + ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis)) + squareHorizontalHalf = _
        rw [zero_add]
        change mapTorus squareLatticeBasis squareReflection.toLinearEquiv.toLinearMap
            squareReflection_lattice_mem
            ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis) + squareHorizontalHalf = _
        rw [mapTorus_coe, squareHorizontalHalf, ← QuotientAddGroup.mk_add]
        change _ = E (((a + 1 / 2 : ℝ) : UnitAddCircle), -(b : UnitAddCircle))
        rw [← AddCircle.coe_neg, latticeCoordinateHomeomorphAt_coe, zero_add]
        congr 1
        rw [map_add, map_smul, map_smul]
        change a • squareReflection (squareLatticeBasis 0) +
            b • squareReflection (squareLatticeBasis 1) +
            (1 / 2 : ℝ) • squareLatticeBasis 0 = _
        rw [squareReflection_apply_basis_zero, squareReflection_apply_basis_one]
        module

/-- The two diagonal glides and their linear half turn realize `pgg`. -/
theorem square_pgg_realization :
    squareDoubleGlideAction.IsRotationTwoAffineNormalForm
      squareKleinHalfTurn squareKleinReflection .pgg := by
  let _ := squareDoubleGlideAction.torusMulAction
  let E := latticeCoordinateHomeomorphAt (b := squareLatticeBasis) rfl 0
  refine ⟨E, ?_, ?_⟩
  · rintro ⟨a, b⟩
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b =>
        rw [latticeCoordinateHomeomorphAt_coe]
        change squareDoubleGlideAction.linearTorus squareKleinHalfTurn
            (0 + ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis)) + 0 = _
        rw [zero_add, add_zero]
        change mapTorus squareLatticeBasis squareHalfTurn.toLinearEquiv.toLinearMap
            squareHalfTurn_lattice_mem
            ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis) = _
        rw [mapTorus_coe]
        change ((squareHalfTurn (a • squareLatticeBasis 0 + b • squareLatticeBasis 1) : Plane) :
            Torus squareLatticeBasis) = E (-(a : UnitAddCircle), -(b : UnitAddCircle))
        rw [← AddCircle.coe_neg, ← AddCircle.coe_neg, latticeCoordinateHomeomorphAt_coe,
          zero_add]
        congr 1
        simp [squareHalfTurn]
        abel
  · rintro ⟨a, b⟩
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b =>
        rw [latticeCoordinateHomeomorphAt_coe]
        change squareDoubleGlideAction.linearTorus squareKleinReflection
            (0 + ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis)) + squareDiagonalHalf = _
        rw [zero_add]
        change mapTorus squareLatticeBasis squareReflection.toLinearEquiv.toLinearMap
            squareReflection_lattice_mem
            ((a • squareLatticeBasis 0 + b • squareLatticeBasis 1 : Plane) :
              Torus squareLatticeBasis) + squareDiagonalHalf = _
        rw [mapTorus_coe, squareDiagonalHalf, squareHorizontalHalf, squareVerticalHalf,
          ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
        change _ = E
          (((a + 1 / 2 : ℝ) : UnitAddCircle), ((-b + 1 / 2 : ℝ) : UnitAddCircle))
        rw [latticeCoordinateHomeomorphAt_coe, zero_add]
        congr 1
        rw [map_add, map_smul, map_smul]
        change a • squareReflection (squareLatticeBasis 0) +
            b • squareReflection (squareLatticeBasis 1) +
            ((1 / 2 : ℝ) • squareLatticeBasis 0 +
              (1 / 2 : ℝ) • squareLatticeBasis 1) = _
        rw [squareReflection_apply_basis_zero, squareReflection_apply_basis_one]
        module

private theorem squareKleinLinear_eq_one {g : SquareKleinGroup}
    (h : squareKleinLinear g = 1) : g = 1 := by
  rcases g with ⟨a, b⟩
  cases a <;> cases b
  · rfl
  · exact False.elim (squareReflection_ne_one h)
  · exact False.elim (squareOtherReflection_ne_one h)
  · exact False.elim (squareHalfTurn_ne_one h)

/-- The square double-mirror action is effective. -/
theorem squareDoubleMirrorAction_effective :
    ∀ g : SquareKleinGroup,
      squareDoubleMirrorAction.linear g = 1 →
      squareDoubleMirrorAction.translation g = 0 → g = 1 := by
  intro g h _
  exact squareKleinLinear_eq_one h

/-- The square reflection--glide action is effective. -/
theorem squareReflectionGlideAction_effective :
    ∀ g : SquareKleinGroup,
      squareReflectionGlideAction.linear g = 1 →
      squareReflectionGlideAction.translation g = 0 → g = 1 := by
  intro g h _
  exact squareKleinLinear_eq_one h

/-- The square double-glide action is effective. -/
theorem squareDoubleGlideAction_effective :
    ∀ g : SquareKleinGroup,
      squareDoubleGlideAction.linear g = 1 →
      squareDoubleGlideAction.translation g = 0 → g = 1 := by
  intro g h _
  exact squareKleinLinear_eq_one h

end AffineTorusAction

end

end MinMax.FlatTorus
