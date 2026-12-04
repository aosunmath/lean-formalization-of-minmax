import MinMax.FlatTorus.FlatOrbifoldOtherNormalForms
import MinMax.FlatTorus.FlatOrbifoldTriangularRealization

/-!
# Concrete triangular and hexagonal dihedral affine normal forms

This module realizes the three dihedral point groups of the `A₂` lattice.
The reflection is the genuine Euclidean isometry interchanging the two public
period vectors from `FlatOrbifoldTriangularRealization`.
-/

namespace MinMax.FlatTorus

open Function Module

noncomputable section

/-- The linear involution interchanging the two vectors of the triangular basis. -/
noncomputable def triangularSwapLinear : Plane →ₗ[ℝ] Plane :=
  (triangularLatticeBasis.constr ℝ) ![triangularLatticeBasis 1,
    triangularLatticeBasis 0]

@[simp] theorem triangularSwapLinear_basis_zero :
    triangularSwapLinear (triangularLatticeBasis 0) = triangularLatticeBasis 1 := by
  exact Module.Basis.constr_basis triangularLatticeBasis ℝ
    ![triangularLatticeBasis 1, triangularLatticeBasis 0] 0

@[simp] theorem triangularSwapLinear_basis_one :
    triangularSwapLinear (triangularLatticeBasis 1) = triangularLatticeBasis 0 := by
  exact Module.Basis.constr_basis triangularLatticeBasis ℝ
    ![triangularLatticeBasis 1, triangularLatticeBasis 0] 1

private theorem triangularSwapLinear_sq :
    triangularSwapLinear ∘ₗ triangularSwapLinear = LinearMap.id := by
  apply triangularLatticeBasis.ext
  intro i
  fin_cases i
  · change triangularSwapLinear (triangularSwapLinear (triangularLatticeBasis 0)) =
      triangularLatticeBasis 0
    rw [triangularSwapLinear_basis_zero, triangularSwapLinear_basis_one]
  · change triangularSwapLinear (triangularSwapLinear (triangularLatticeBasis 1)) =
      triangularLatticeBasis 1
    rw [triangularSwapLinear_basis_one, triangularSwapLinear_basis_zero]

/-- The linear equivalence interchanging the two triangular period vectors. -/
noncomputable def triangularSwapLinearEquiv : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofLinearMap triangularSwapLinear triangularSwapLinear
    triangularSwapLinear_sq triangularSwapLinear_sq

@[simp] theorem triangularSwapLinearEquiv_apply (p : Plane) :
    triangularSwapLinearEquiv p = triangularSwapLinear p := rfl

private theorem triangularSwapLinear_norm (p : Plane) :
    ‖triangularSwapLinear p‖ = ‖p‖ := by
  let a := triangularLatticeBasis.repr p 0
  let b := triangularLatticeBasis.repr p 1
  have hp : p = a • triangularLatticeBasis 0 + b • triangularLatticeBasis 1 := by
    simpa only [Fin.sum_univ_two] using (triangularLatticeBasis.sum_repr p).symm
  have hab := thirdTurn_pair_norm_sq triangularThirdTurn
    (by rw [triangularThirdTurn_det]; norm_num) triangularThirdTurn_order
    (triangularLatticeBasis 0) a b
  have hba := thirdTurn_pair_norm_sq triangularThirdTurn
    (by rw [triangularThirdTurn_det]; norm_num) triangularThirdTurn_order
    (triangularLatticeBasis 0) b a
  rw [triangularThirdTurn_basis_zero] at hab hba
  rw [hp, map_add, map_smul, map_smul, triangularSwapLinear_basis_zero,
    triangularSwapLinear_basis_one, add_comm]
  have hs : ‖b • triangularLatticeBasis 0 + a • triangularLatticeBasis 1‖ ^ 2 =
      ‖a • triangularLatticeBasis 0 + b • triangularLatticeBasis 1‖ ^ 2 := by
    rw [hba, hab]
    ring
  nlinarith [norm_nonneg (b • triangularLatticeBasis 0 + a • triangularLatticeBasis 1),
    norm_nonneg (a • triangularLatticeBasis 0 + b • triangularLatticeBasis 1)]

/-- The Euclidean reflection interchanging the two triangular period vectors. -/
noncomputable def triangularSwapIsometry : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.ofBounds triangularSwapLinearEquiv
    (fun p => le_of_eq (triangularSwapLinear_norm p))
    (fun p => le_of_eq (triangularSwapLinear_norm p))

@[simp] theorem triangularSwapIsometry_apply (p : Plane) :
    triangularSwapIsometry p = triangularSwapLinear p := rfl

@[simp] theorem triangularSwapIsometry_basis_zero :
    triangularSwapIsometry (triangularLatticeBasis 0) = triangularLatticeBasis 1 := by
  exact triangularSwapLinear_basis_zero

@[simp] theorem triangularSwapIsometry_basis_one :
    triangularSwapIsometry (triangularLatticeBasis 1) = triangularLatticeBasis 0 := by
  exact triangularSwapLinear_basis_one

theorem triangularSwapIsometry_sq : triangularSwapIsometry * triangularSwapIsometry = 1 := by
  apply LinearIsometryEquiv.ext
  intro p
  change triangularSwapLinear (triangularSwapLinear p) = p
  exact LinearMap.congr_fun triangularSwapLinear_sq p

/-- The second triangular reflection, acting as negative coordinate swap. -/
noncomputable def triangularNegativeSwapIsometry : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.neg ℝ * triangularSwapIsometry

@[simp] theorem triangularNegativeSwapIsometry_apply (p : Plane) :
    triangularNegativeSwapIsometry p = -triangularSwapIsometry p := rfl

@[simp] theorem triangularNegativeSwapIsometry_basis_zero :
    triangularNegativeSwapIsometry (triangularLatticeBasis 0) =
      -triangularLatticeBasis 1 := by
  rw [triangularNegativeSwapIsometry_apply, triangularSwapIsometry_basis_zero]

@[simp] theorem triangularNegativeSwapIsometry_basis_one :
    triangularNegativeSwapIsometry (triangularLatticeBasis 1) =
      -triangularLatticeBasis 0 := by
  rw [triangularNegativeSwapIsometry_apply, triangularSwapIsometry_basis_one]

theorem triangularNegativeSwapIsometry_sq :
    triangularNegativeSwapIsometry * triangularNegativeSwapIsometry = 1 := by
  apply LinearIsometryEquiv.ext
  intro p
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply,
    triangularNegativeSwapIsometry_apply, triangularSwapIsometry_apply,
    map_neg]
  change - -triangularSwapLinear (triangularSwapLinear p) = p
  rw [neg_neg]
  exact LinearMap.congr_fun triangularSwapLinear_sq p

private theorem isometry_lattice_mem_of_triangular_basis
    (J : Plane ≃ₗᵢ[ℝ] Plane)
    (hJ : ∀ i, J (triangularLatticeBasis i) ∈ lattice triangularLatticeBasis)
    (z : lattice triangularLatticeBasis) :
    J (z : Plane) ∈ lattice triangularLatticeBasis := by
  refine Submodule.span_induction (p := fun x _ => J x ∈ lattice triangularLatticeBasis)
    (fun _ hx => ?_) (by simp) (fun _ _ _ _ hx hy => by simpa using add_mem hx hy)
    (fun n _ _ hx => by simpa using (lattice triangularLatticeBasis).smul_mem n hx) z.property
  obtain ⟨i, rfl⟩ := hx
  exact hJ i

theorem triangularSwapIsometry_lattice_mem (z : lattice triangularLatticeBasis) :
    triangularSwapIsometry (z : Plane) ∈ lattice triangularLatticeBasis := by
  apply isometry_lattice_mem_of_triangular_basis triangularSwapIsometry
  intro i
  fin_cases i
  · change triangularSwapIsometry (triangularLatticeBasis 0) ∈
      lattice triangularLatticeBasis
    rw [triangularSwapIsometry_basis_zero]
    exact (latticeBasisVector triangularLatticeBasis 1).property
  · change triangularSwapIsometry (triangularLatticeBasis 1) ∈
      lattice triangularLatticeBasis
    rw [triangularSwapIsometry_basis_one]
    exact (latticeBasisVector triangularLatticeBasis 0).property

theorem triangularNegativeSwapIsometry_lattice_mem
    (z : lattice triangularLatticeBasis) :
    triangularNegativeSwapIsometry (z : Plane) ∈ lattice triangularLatticeBasis := by
  simpa using (lattice triangularLatticeBasis).neg_mem
    (triangularSwapIsometry_lattice_mem z)

/-- The six-element dihedral group in the exact normal-form indexing `r^i s^k`. -/
structure TriangularDihedralGroup where
  turn : Fin 3
  flip : Bool
  deriving DecidableEq, Fintype

@[reducible] noncomputable instance : Group TriangularDihedralGroup where
  mul g h := ⟨g.turn + if g.flip then -h.turn else h.turn, g.flip != h.flip⟩
  mul_assoc := by
    rintro ⟨a, i⟩ ⟨b, j⟩ ⟨c, k⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> cases i <;> cases j <;> cases k <;> rfl
  one := ⟨0, false⟩
  one_mul := by
    rintro ⟨a, i⟩
    fin_cases a <;> cases i <;> rfl
  mul_one := by
    rintro ⟨a, i⟩
    fin_cases a <;> cases i <;> rfl
  inv g := if g.flip then g else ⟨-g.turn, false⟩
  inv_mul_cancel := by
    rintro ⟨a, i⟩
    fin_cases a <;> cases i <;> rfl

@[simp] theorem triangularDihedralGroup_one :
    (1 : TriangularDihedralGroup) = ⟨0, false⟩ := rfl

@[simp] theorem triangularDihedralGroup_mul (g h : TriangularDihedralGroup) :
    g * h = ⟨g.turn + if g.flip then -h.turn else h.turn,
      g.flip != h.flip⟩ := rfl

private def dihedralThreeRepresentation {H : Type*} [Group H] (R S : H)
    (hR3 : R ^ 3 = 1) (hS2 : S * S = 1)
    (hSR : S * R = R ^ 2 * S) : TriangularDihedralGroup →* H where
  toFun g := R ^ g.turn.val * if g.flip then S else 1
  map_one' := by change R ^ 0 * 1 = 1; simp
  map_mul' := by
    have hSR' : S * R = R * (R * S) := by
      simpa [pow_two, mul_assoc] using hSR
    have hRRR : R * (R * R) = 1 := by
      simpa [pow_succ, mul_assoc] using hR3
    have hA : S * (R * S) = R * R := by
      rw [← mul_assoc, hSR', mul_assoc, mul_assoc, hS2, mul_one]
    have hB : S * (R * R) = R * S := by
      calc
        S * (R * R) = (S * R) * R := by rw [mul_assoc]
        _ = (R * (R * S)) * R := by rw [hSR']
        _ = R * (R * (S * R)) := by simp [mul_assoc]
        _ = R * (R * (R * (R * S))) := by rw [hSR']
        _ = (R * (R * R)) * (R * S) := by simp [mul_assoc]
        _ = R * S := by rw [hRRR, one_mul]
    have hC : S * (R * (R * S)) = R := by
      calc
        S * (R * (R * S)) = (S * (R * R)) * S := by simp [mul_assoc]
        _ = (R * S) * S := by rw [hB]
        _ = R := by rw [mul_assoc, hS2, mul_one]
    have hD : R * (R * (R * S)) = S := by
      calc
        R * (R * (R * S)) = (R * (R * R)) * S := by simp [mul_assoc]
        _ = S := by rw [hRRR, one_mul]
    have hE : R * (S * (R * S)) = 1 := by rw [hA, hRRR]
    rintro ⟨i, k⟩ ⟨j, l⟩
    fin_cases i <;> fin_cases j <;> cases k <;> cases l <;>
      simp [Fin.neg_def, hS2, hSR', hRRR, hA, hB, hC, hD,
        pow_succ, mul_assoc]

private theorem triangularSwap_conjugates_thirdTurn :
    triangularSwapIsometry * triangularThirdTurn =
      triangularThirdTurn ^ 2 * triangularSwapIsometry := by
  apply LinearIsometryEquiv.ext
  intro p
  have h : (triangularSwapIsometry * triangularThirdTurn).toLinearMap =
      (triangularThirdTurn ^ 2 * triangularSwapIsometry).toLinearMap := by
    apply triangularLatticeBasis.ext
    intro i
    fin_cases i
    · change triangularSwapIsometry (triangularThirdTurn (triangularLatticeBasis 0)) =
        triangularThirdTurn (triangularThirdTurn
          (triangularSwapIsometry (triangularLatticeBasis 0)))
      rw [triangularThirdTurn_basis_zero, triangularSwapIsometry_basis_one,
        triangularSwapIsometry_basis_zero, triangularThirdTurn_basis_one,
        map_neg, map_add, triangularThirdTurn_basis_zero,
        triangularThirdTurn_basis_one]
      abel
    · change triangularSwapIsometry (triangularThirdTurn (triangularLatticeBasis 1)) =
        triangularThirdTurn (triangularThirdTurn
          (triangularSwapIsometry (triangularLatticeBasis 1)))
      rw [triangularThirdTurn_basis_one, map_neg, map_add,
        triangularSwapIsometry_basis_zero, triangularSwapIsometry_basis_one,
        triangularThirdTurn_basis_zero, triangularThirdTurn_basis_one]
      abel
  exact LinearMap.congr_fun h p

private theorem triangularNegativeSwap_conjugates_thirdTurn :
    triangularNegativeSwapIsometry * triangularThirdTurn =
      triangularThirdTurn ^ 2 * triangularNegativeSwapIsometry := by
  apply LinearIsometryEquiv.ext
  intro p
  have h : (triangularNegativeSwapIsometry * triangularThirdTurn).toLinearMap =
      (triangularThirdTurn ^ 2 * triangularNegativeSwapIsometry).toLinearMap := by
    apply triangularLatticeBasis.ext
    intro i
    fin_cases i
    · change triangularNegativeSwapIsometry
          (triangularThirdTurn (triangularLatticeBasis 0)) =
        triangularThirdTurn (triangularThirdTurn
          (triangularNegativeSwapIsometry (triangularLatticeBasis 0)))
      rw [triangularThirdTurn_basis_zero, triangularNegativeSwapIsometry_basis_one,
        triangularNegativeSwapIsometry_basis_zero, map_neg,
        triangularThirdTurn_basis_one, neg_neg, map_add,
        triangularThirdTurn_basis_zero, triangularThirdTurn_basis_one]
      abel
    · change triangularNegativeSwapIsometry
          (triangularThirdTurn (triangularLatticeBasis 1)) =
        triangularThirdTurn (triangularThirdTurn
          (triangularNegativeSwapIsometry (triangularLatticeBasis 1)))
      rw [triangularThirdTurn_basis_one, map_neg, map_add,
        triangularNegativeSwapIsometry_basis_zero,
        triangularNegativeSwapIsometry_basis_one, map_neg,
        triangularThirdTurn_basis_zero, map_neg,
        triangularThirdTurn_basis_one]
      abel
  exact LinearMap.congr_fun h p

private theorem triangularThirdTurn_pow_three : triangularThirdTurn ^ 3 = 1 := by
  simpa only [triangularThirdTurn_order] using pow_orderOf_eq_one triangularThirdTurn

/-- The faithful swap-reflection representation of the triangular dihedral group. -/
noncomputable def triangularSwapRepresentation :
    TriangularDihedralGroup →* Plane ≃ₗᵢ[ℝ] Plane :=
  dihedralThreeRepresentation triangularThirdTurn triangularSwapIsometry
    triangularThirdTurn_pow_three triangularSwapIsometry_sq
    triangularSwap_conjugates_thirdTurn

/-- The faithful negative-swap representation of the triangular dihedral group. -/
noncomputable def triangularNegativeSwapRepresentation :
    TriangularDihedralGroup →* Plane ≃ₗᵢ[ℝ] Plane :=
  dihedralThreeRepresentation triangularThirdTurn triangularNegativeSwapIsometry
    triangularThirdTurn_pow_three triangularNegativeSwapIsometry_sq
    triangularNegativeSwap_conjugates_thirdTurn

/-- The literal identification with the six normal-form indices. -/
def triangularDihedralIndexEquiv :
    TriangularDihedralIndex ≃ TriangularDihedralGroup where
  toFun g := ⟨g.1, g.2⟩
  invFun g := (g.turn, g.flip)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem triangularDihedralIndexEquiv_apply (g : TriangularDihedralIndex) :
    triangularDihedralIndexEquiv g = ⟨g.1, g.2⟩ := rfl

def triangularDihedralRotation : TriangularDihedralGroup := ⟨1, false⟩

def triangularDihedralReflection : TriangularDihedralGroup := ⟨0, true⟩

private theorem thirdTurn_pow_lattice_mem (n : ℕ)
    (z : lattice triangularLatticeBasis) :
    (triangularThirdTurn ^ n) (z : Plane) ∈ lattice triangularLatticeBasis := by
  induction n with
  | zero => simp [z.property]
  | succ n ih =>
      rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
      exact triangularThirdTurn_lattice_mem ⟨_, ih⟩

private theorem triangularSwapRepresentation_lattice_mem
    (g : TriangularDihedralGroup) (z : lattice triangularLatticeBasis) :
    triangularSwapRepresentation g (z : Plane) ∈ lattice triangularLatticeBasis := by
  rcases g with ⟨i, k⟩
  change (triangularThirdTurn ^ i.val)
    ((if k then triangularSwapIsometry else 1) (z : Plane)) ∈
      lattice triangularLatticeBasis
  cases k
  · simpa using thirdTurn_pow_lattice_mem i.val z
  · exact thirdTurn_pow_lattice_mem i.val
      ⟨_, triangularSwapIsometry_lattice_mem z⟩

private theorem triangularNegativeSwapRepresentation_lattice_mem
    (g : TriangularDihedralGroup) (z : lattice triangularLatticeBasis) :
    triangularNegativeSwapRepresentation g (z : Plane) ∈
      lattice triangularLatticeBasis := by
  rcases g with ⟨i, k⟩
  change (triangularThirdTurn ^ i.val)
    ((if k then triangularNegativeSwapIsometry else 1) (z : Plane)) ∈
      lattice triangularLatticeBasis
  cases k
  · simpa using thirdTurn_pow_lattice_mem i.val z
  · exact thirdTurn_pow_lattice_mem i.val
      ⟨_, triangularNegativeSwapIsometry_lattice_mem z⟩

/-- The linear swap-reflection action on the triangular torus. -/
noncomputable def triangularSwapAction :
    AffineTorusAction TriangularDihedralGroup triangularLatticeBasis where
  linear := triangularSwapRepresentation
  lattice_mem := triangularSwapRepresentation_lattice_mem
  translation _ := 0
  translation_mul _ _ := by simp

/-- The linear negative-swap action on the triangular torus. -/
noncomputable def triangularNegativeSwapAction :
    AffineTorusAction TriangularDihedralGroup triangularLatticeBasis where
  linear := triangularNegativeSwapRepresentation
  lattice_mem := triangularNegativeSwapRepresentation_lattice_mem
  translation _ := 0
  translation_mul _ _ := by simp

private theorem triangularLatticeBasis_repr (i j : Fin 2) :
    triangularLatticeBasis.repr (triangularLatticeBasis i) j =
      if i = j then 1 else 0 := by
  rw [Module.Basis.repr_self]
  simp [Finsupp.single_apply]

@[simp] private theorem triangularLinearIsometry_one_apply (p : Plane) :
    (1 : Plane ≃ₗᵢ[ℝ] Plane) p = p := by
  rfl

theorem triangularSwapAction_effective :
    Function.Injective triangularSwapAction.linear := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  have h0 := congrArg (fun L : Plane ≃ₗᵢ[ℝ] Plane =>
    triangularLatticeBasis.repr (L (triangularLatticeBasis 0))) h
  have h1 := congrArg (fun L : Plane ≃ₗᵢ[ℝ] Plane =>
    triangularLatticeBasis.repr (L (triangularLatticeBasis 1))) h
  have h0' := h0
  have h1' := h1
  fin_cases i <;> fin_cases j <;> cases k <;> cases l <;>
    simp only [triangularSwapAction, triangularSwapRepresentation,
      dihedralThreeRepresentation, MonoidHom.coe_mk, OneHom.coe_mk, pow_zero,
      pow_one, pow_two, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      triangularLinearIsometry_one_apply, Bool.false_eq_true,
      ite_false, ite_true,
      triangularSwapIsometry_basis_zero, triangularSwapIsometry_basis_one,
      triangularThirdTurn_basis_zero, triangularThirdTurn_basis_one,
      map_neg, map_add] at h0 h1 h0' h1' ⊢
  all_goals
    try apply_fun (fun f => f 0) at h0
    try apply_fun (fun f => f 0) at h1
    try apply_fun (fun f => f 1) at h0'
    try apply_fun (fun f => f 1) at h1'
    norm_num only [one_apply, map_neg, map_add, Finsupp.neg_apply,
      Finsupp.add_apply, triangularLatticeBasis_repr] at h0 h1 h0' h1'
    try norm_num at h0
    try norm_num at h1
    try norm_num at h0'
    try norm_num at h1'

theorem triangularNegativeSwapAction_effective :
    Function.Injective triangularNegativeSwapAction.linear := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  have h0 := congrArg (fun L : Plane ≃ₗᵢ[ℝ] Plane =>
    triangularLatticeBasis.repr (L (triangularLatticeBasis 0))) h
  have h1 := congrArg (fun L : Plane ≃ₗᵢ[ℝ] Plane =>
    triangularLatticeBasis.repr (L (triangularLatticeBasis 1))) h
  have h0' := h0
  have h1' := h1
  fin_cases i <;> fin_cases j <;> cases k <;> cases l <;>
    simp only [triangularNegativeSwapAction, triangularNegativeSwapRepresentation,
      dihedralThreeRepresentation, MonoidHom.coe_mk, OneHom.coe_mk, pow_zero,
      pow_one, pow_two, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      triangularLinearIsometry_one_apply, Bool.false_eq_true,
      ite_false, ite_true,
      triangularNegativeSwapIsometry_basis_zero,
      triangularNegativeSwapIsometry_basis_one,
      triangularThirdTurn_basis_zero, triangularThirdTurn_basis_one,
      map_neg, map_add] at h0 h1 h0' h1' ⊢
  all_goals
    try apply_fun (fun f => f 0) at h0
    try apply_fun (fun f => f 0) at h1
    try apply_fun (fun f => f 1) at h0'
    try apply_fun (fun f => f 1) at h1'
    norm_num only [one_apply, map_neg, map_add, Finsupp.neg_apply,
      Finsupp.add_apply, triangularLatticeBasis_repr] at h0 h1 h0' h1'
    try norm_num at h0
    try norm_num at h1
    try norm_num at h0'
    try norm_num at h1'

/-- The central order-two factor in the twelve-element hexagonal group. -/
structure HexagonalNegation where
  flag : Bool
  deriving DecidableEq, Fintype

@[reducible] instance : Group HexagonalNegation where
  mul g h := ⟨g.flag != h.flag⟩
  mul_assoc := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩
    cases i <;> cases j <;> cases k <;> rfl
  one := ⟨false⟩
  one_mul := by rintro ⟨i⟩; cases i <;> rfl
  mul_one := by rintro ⟨i⟩; cases i <;> rfl
  inv g := g
  inv_mul_cancel := by rintro ⟨i⟩; cases i <;> rfl

@[simp] theorem hexagonalNegation_one : (1 : HexagonalNegation) = ⟨false⟩ := rfl

@[simp] theorem hexagonalNegation_mul (g h : HexagonalNegation) :
    g * h = ⟨g.flag != h.flag⟩ := rfl

/-- The twelve-element hexagonal dihedral group. -/
abbrev HexagonalDihedralGroup := TriangularDihedralGroup × HexagonalNegation

private noncomputable def hexagonalNegationRepresentation :
    HexagonalNegation →* Plane ≃ₗᵢ[ℝ] Plane where
  toFun g := if g.flag then LinearIsometryEquiv.neg ℝ else 1
  map_one' := rfl
  map_mul' := by
    rintro ⟨j⟩ ⟨k⟩
    cases j <;> cases k <;>
      apply LinearIsometryEquiv.ext <;> intro p <;>
      simp [hexagonalNegation_mul, LinearIsometryEquiv.one_def]

private theorem hexagonalNegation_commute
    (j : HexagonalNegation) (L : Plane ≃ₗᵢ[ℝ] Plane) :
    hexagonalNegationRepresentation j * L = L * hexagonalNegationRepresentation j := by
  rcases j with ⟨j⟩
  cases j
  · change (1 : Plane ≃ₗᵢ[ℝ] Plane) * L = L * 1
    simp
  · apply LinearIsometryEquiv.ext
    intro p
    simp [hexagonalNegationRepresentation]

/-- The faithful twelve-element hexagonal dihedral representation. -/
noncomputable def hexagonalDihedralRepresentation :
    HexagonalDihedralGroup →* Plane ≃ₗᵢ[ℝ] Plane where
  toFun g := triangularSwapRepresentation g.1 * hexagonalNegationRepresentation g.2
  map_one' := by
    change triangularSwapRepresentation 1 * hexagonalNegationRepresentation 1 = 1
    rw [map_one, map_one, mul_one]
  map_mul' := by
    rintro ⟨g, j⟩ ⟨h, k⟩
    change triangularSwapRepresentation (g * h) *
        hexagonalNegationRepresentation (j * k) =
      (triangularSwapRepresentation g * hexagonalNegationRepresentation j) *
        (triangularSwapRepresentation h * hexagonalNegationRepresentation k)
    rw [map_mul, map_mul]
    calc
      (triangularSwapRepresentation g * triangularSwapRepresentation h) *
          (hexagonalNegationRepresentation j * hexagonalNegationRepresentation k) =
        triangularSwapRepresentation g *
          (triangularSwapRepresentation h * hexagonalNegationRepresentation j) *
            hexagonalNegationRepresentation k := by simp [mul_assoc]
      _ = triangularSwapRepresentation g *
          (hexagonalNegationRepresentation j * triangularSwapRepresentation h) *
            hexagonalNegationRepresentation k := by
              rw [hexagonalNegation_commute]
      _ = (triangularSwapRepresentation g * hexagonalNegationRepresentation j) *
          (triangularSwapRepresentation h * hexagonalNegationRepresentation k) := by
            simp [mul_assoc]

/-- Literal identification with the twelve normal-form indices `r^i N^j S^k`. -/
def hexagonalDihedralIndexEquiv :
    HexagonalDihedralIndex ≃ HexagonalDihedralGroup where
  toFun g := (⟨g.1, g.2.2⟩, ⟨g.2.1⟩)
  invFun g := (g.1.turn, g.2.flag, g.1.flip)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem hexagonalDihedralIndexEquiv_apply (g : HexagonalDihedralIndex) :
    hexagonalDihedralIndexEquiv g = (⟨g.1, g.2.2⟩, ⟨g.2.1⟩) := rfl

def hexagonalDihedralRotation : HexagonalDihedralGroup :=
  (⟨2, false⟩, ⟨true⟩)

def hexagonalDihedralReflection : HexagonalDihedralGroup :=
  (⟨0, true⟩, ⟨false⟩)

private theorem hexagonalDihedralRepresentation_lattice_mem
    (g : HexagonalDihedralGroup) (z : lattice triangularLatticeBasis) :
    hexagonalDihedralRepresentation g (z : Plane) ∈ lattice triangularLatticeBasis := by
  rcases g with ⟨g, ⟨j⟩⟩
  change triangularSwapRepresentation g
    ((if j then LinearIsometryEquiv.neg ℝ else 1) (z : Plane)) ∈
      lattice triangularLatticeBasis
  cases j
  · simpa using triangularSwapRepresentation_lattice_mem g z
  · simpa using triangularSwapRepresentation_lattice_mem g
      ⟨_, (lattice triangularLatticeBasis).neg_mem z.property⟩

/-- The twelve-element linear hexagonal dihedral action. -/
noncomputable def hexagonalDihedralAction :
    AffineTorusAction HexagonalDihedralGroup triangularLatticeBasis where
  linear := hexagonalDihedralRepresentation
  lattice_mem := hexagonalDihedralRepresentation_lattice_mem
  translation _ := 0
  translation_mul _ _ := by simp

theorem hexagonalDihedralAction_effective :
    Function.Injective hexagonalDihedralAction.linear := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨g, ⟨j⟩⟩ hg
  cases j
  · have h : triangularSwapRepresentation g = 1 := by
      change triangularSwapRepresentation g * (1 : Plane ≃ₗᵢ[ℝ] Plane) = 1 at hg
      simpa only [mul_one] using hg
    have hOne : g = 1 := triangularSwapAction_effective
      (h.trans (map_one triangularSwapRepresentation).symm)
    exact Prod.ext hOne rfl
  · let N : Plane ≃ₗᵢ[ℝ] Plane := hexagonalNegationRepresentation ⟨true⟩
    change triangularSwapRepresentation g * N = 1 at hg
    have hNN : N * N = 1 := by
      change hexagonalNegationRepresentation ⟨true⟩ * hexagonalNegationRepresentation ⟨true⟩ = 1
      rw [← map_mul]
      exact map_one hexagonalNegationRepresentation
    have hNeg : triangularSwapRepresentation g = N := mul_right_cancel (hg.trans hNN.symm)
    have hComm (k : TriangularDihedralGroup) : g * k = k * g := by
      apply triangularSwapAction_effective
      change triangularSwapRepresentation (g * k) = triangularSwapRepresentation (k * g)
      rw [map_mul, map_mul, hNeg]
      exact hexagonalNegation_commute ⟨true⟩ _
    have hCenter : ∀ k : TriangularDihedralGroup,
        k * triangularDihedralRotation = triangularDihedralRotation * k →
        k * triangularDihedralReflection = triangularDihedralReflection * k → k = 1 := by
      decide
    have hOne := hCenter g (hComm _) (hComm _)
    have hIdentity : N = 1 := hNeg.symm.trans (by rw [hOne, map_one])
    have he := congrArg (fun L : Plane ≃ₗᵢ[ℝ] Plane =>
      triangularLatticeBasis.repr (L (triangularLatticeBasis 0)) 0) hIdentity
    change triangularLatticeBasis.repr (-(triangularLatticeBasis 0)) 0 =
      triangularLatticeBasis.repr (triangularLatticeBasis 0) 0 at he
    have hValue : triangularLatticeBasis.repr (triangularLatticeBasis 0) 0 = 1 := by
      simp only [triangularLatticeBasis_repr, eq_self, ite_true]
    rw [map_neg, Finsupp.neg_apply, hValue] at he
    norm_num at he

namespace AffineTorusAction

private def triangularLinearDihedralNormalForm
    (S : Plane ≃ₗᵢ[ℝ] Plane) (g : TriangularDihedralIndex) (p : Plane) : Plane :=
  let q := if g.2 then S p else p
  if g.1 = 0 then q else if g.1 = 1 then triangularThirdTurn q
  else triangularThirdTurn (triangularThirdTurn q)

private theorem triangularSwapRepresentation_normalForm
    (i : Fin 3) (k : Bool) (p : Plane) :
    triangularSwapRepresentation ⟨i, k⟩ p =
      triangularLinearDihedralNormalForm triangularSwapIsometry (i, k) p := by
  fin_cases i <;> cases k <;>
    simp [triangularSwapRepresentation, dihedralThreeRepresentation,
      triangularLinearDihedralNormalForm, LinearIsometryEquiv.one_def, pow_two]

private theorem triangularNegativeSwapRepresentation_normalForm
    (i : Fin 3) (k : Bool) (p : Plane) :
    triangularNegativeSwapRepresentation ⟨i, k⟩ p =
      triangularLinearDihedralNormalForm triangularNegativeSwapIsometry (i, k) p := by
  fin_cases i <;> cases k <;>
    simp [triangularNegativeSwapRepresentation, dihedralThreeRepresentation,
      triangularLinearDihedralNormalForm, LinearIsometryEquiv.one_def, pow_two]

private theorem hexagonalDihedralRepresentation_normalForm
    (i : Fin 3) (j k : Bool) (p : Plane) :
    hexagonalDihedralRepresentation (⟨i, k⟩, ⟨j⟩) p =
      triangularLinearDihedralNormalForm triangularSwapIsometry (i, k)
        (if j then -p else p) := by
  change triangularSwapRepresentation ⟨i, k⟩
      ((if j then LinearIsometryEquiv.neg ℝ else 1) p) = _
  rw [triangularSwapRepresentation_normalForm]
  cases j <;> rfl

private def triangularThirdTurnCoordinate (i : Fin 3)
    (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  if i = 0 then p else if i = 1 then thirdTurnCirclePair p
  else thirdTurnCirclePair (thirdTurnCirclePair p)

private theorem triangularSwapDihedralMap_eq (i : TriangularDihedralIndex) (p) :
    triangularSwapDihedralMap i p =
      triangularThirdTurnCoordinate i.1 (if i.2 then triangularSwap p else p) := rfl

private theorem triangularNegativeSwapDihedralMap_eq
    (i : TriangularDihedralIndex) (p) :
    triangularNegativeSwapDihedralMap i p =
      triangularThirdTurnCoordinate i.1
        (if i.2 then triangularNegativeSwap p else p) := rfl

private theorem hexagonalDihedralMap_eq (i : HexagonalDihedralIndex) (p) :
    hexagonalDihedralMap i p =
      triangularThirdTurnCoordinate i.1
        (if i.2.1 then -(if i.2.2 then triangularSwap p else p)
          else if i.2.2 then triangularSwap p else p) := rfl

private theorem triangularSwapAction_normalForm
    (i : TriangularDihedralIndex) (p : UnitAddCircle × UnitAddCircle) :
    letI := triangularSwapAction.torusMulAction
    triangularDihedralIndexEquiv i •
        latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0 p =
      latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0
        (triangularSwapDihedralMap i p) := by
  let _ := triangularSwapAction.torusMulAction
  rcases i with ⟨i, k⟩
  rcases p with ⟨a, b⟩
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    induction b using QuotientAddGroup.induction_on with
    | H b =>
      fin_cases i <;> cases k <;>
        rw [latticeCoordinateHomeomorphAt_coe, zero_add] <;>
        change triangularSwapAction.linearTorus _
            ((a • triangularLatticeBasis 0 + b • triangularLatticeBasis 1 : Plane) :
              Torus triangularLatticeBasis) + triangularSwapAction.translation _ = _ <;>
        rw [show triangularSwapAction.translation _ = 0 from rfl, add_zero] <;>
        change ((triangularSwapRepresentation _
          (a • triangularLatticeBasis 0 + b • triangularLatticeBasis 1) : Plane) :
            Torus triangularLatticeBasis) = _ <;>
        rw [triangularSwapDihedralMap_eq] <;>
        dsimp [triangularThirdTurnCoordinate, triangularSwap,
          thirdTurnCirclePair] <;>
        (try simp only [← AddCircle.coe_neg, ← AddCircle.coe_sub]) <;>
        rw [latticeCoordinateHomeomorphAt_coe, zero_add] <;>
        refine congrArg (fun q : Plane => (q : Torus triangularLatticeBasis)) ?_ <;>
        rw [triangularSwapRepresentation_normalForm] <;>
        dsimp [triangularLinearDihedralNormalForm] <;>
        (try simp only [map_add, map_smul, map_neg,
          triangularSwapLinear_basis_zero, triangularSwapLinear_basis_one,
          triangularThirdTurn_basis_zero, triangularThirdTurn_basis_one]) <;>
        module

private theorem triangularNegativeSwapAction_normalForm
    (i : TriangularDihedralIndex) (p : UnitAddCircle × UnitAddCircle) :
    letI := triangularNegativeSwapAction.torusMulAction
    triangularDihedralIndexEquiv i •
        latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0 p =
      latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0
        (triangularNegativeSwapDihedralMap i p) := by
  let _ := triangularNegativeSwapAction.torusMulAction
  rcases i with ⟨i, k⟩
  rcases p with ⟨a, b⟩
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    induction b using QuotientAddGroup.induction_on with
    | H b =>
      fin_cases i <;> cases k <;>
        rw [latticeCoordinateHomeomorphAt_coe, zero_add] <;>
        change triangularNegativeSwapAction.linearTorus _
            ((a • triangularLatticeBasis 0 + b • triangularLatticeBasis 1 : Plane) :
              Torus triangularLatticeBasis) +
            triangularNegativeSwapAction.translation _ = _ <;>
        rw [show triangularNegativeSwapAction.translation _ = 0 from rfl,
          add_zero] <;>
        change ((triangularNegativeSwapRepresentation _
          (a • triangularLatticeBasis 0 + b • triangularLatticeBasis 1) : Plane) :
            Torus triangularLatticeBasis) = _ <;>
        rw [triangularNegativeSwapDihedralMap_eq] <;>
        dsimp [triangularThirdTurnCoordinate, triangularNegativeSwap,
          triangularSwap, thirdTurnCirclePair] <;>
        (try simp only [← AddCircle.coe_neg, ← AddCircle.coe_sub]) <;>
        rw [latticeCoordinateHomeomorphAt_coe, zero_add] <;>
        refine congrArg (fun q : Plane => (q : Torus triangularLatticeBasis)) ?_ <;>
        rw [triangularNegativeSwapRepresentation_normalForm] <;>
        dsimp [triangularLinearDihedralNormalForm] <;>
        simp only [map_add, map_smul, map_neg,
          triangularSwapLinear_basis_zero, triangularSwapLinear_basis_one,
          triangularThirdTurn_basis_zero, triangularThirdTurn_basis_one] <;>
        module

private theorem hexagonalDihedralAction_normalForm
    (i : HexagonalDihedralIndex) (p : UnitAddCircle × UnitAddCircle) :
    letI := hexagonalDihedralAction.torusMulAction
    hexagonalDihedralIndexEquiv i •
        latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0 p =
      latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0
        (hexagonalDihedralMap i p) := by
  let _ := hexagonalDihedralAction.torusMulAction
  rcases i with ⟨i, j, k⟩
  rcases p with ⟨a, b⟩
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    induction b using QuotientAddGroup.induction_on with
    | H b =>
      fin_cases i <;> cases j <;> cases k <;>
        rw [latticeCoordinateHomeomorphAt_coe, zero_add] <;>
        change hexagonalDihedralAction.linearTorus _
            ((a • triangularLatticeBasis 0 + b • triangularLatticeBasis 1 : Plane) :
              Torus triangularLatticeBasis) +
            hexagonalDihedralAction.translation _ = _ <;>
        rw [show hexagonalDihedralAction.translation _ = 0 from rfl, add_zero] <;>
        change ((hexagonalDihedralRepresentation _
          (a • triangularLatticeBasis 0 + b • triangularLatticeBasis 1) : Plane) :
            Torus triangularLatticeBasis) = _ <;>
        rw [hexagonalDihedralMap_eq] <;>
        dsimp [triangularThirdTurnCoordinate, triangularSwap,
          thirdTurnCirclePair] <;>
        (try simp only [← AddCircle.coe_neg, ← AddCircle.coe_sub]) <;>
        rw [latticeCoordinateHomeomorphAt_coe, zero_add] <;>
        refine congrArg (fun q : Plane => (q : Torus triangularLatticeBasis)) ?_ <;>
        rw [hexagonalDihedralRepresentation_normalForm] <;>
        dsimp [triangularLinearDihedralNormalForm] <;>
        (try simp only [map_add, map_smul, map_neg,
          triangularSwapLinear_basis_zero, triangularSwapLinear_basis_one,
          triangularThirdTurn_basis_zero, triangularThirdTurn_basis_one]) <;>
        module

/-- The genuine swap-reflection action realizes `p31m`. -/
theorem triangular_p31m_realization :
    triangularSwapAction.IsOtherReversingAffineNormalForm
      triangularDihedralRotation triangularDihedralReflection .p31m := by
  let _ := triangularSwapAction.torusMulAction
  refine ⟨latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0,
    triangularDihedralIndexEquiv, ?_, ?_, ?_⟩
  · simpa [triangularDihedralRotation, triangularDihedralIndexEquiv] using
      triangularSwapAction_normalForm (1, false)
  · simpa [triangularDihedralReflection, triangularDihedralIndexEquiv] using
      triangularSwapAction_normalForm (0, true)
  · exact triangularSwapAction_normalForm

/-- The genuine negative-swap reflection action realizes `p3m1`. -/
theorem triangular_p3m1_realization :
    triangularNegativeSwapAction.IsOtherReversingAffineNormalForm
      triangularDihedralRotation triangularDihedralReflection .p3m1 := by
  let _ := triangularNegativeSwapAction.torusMulAction
  refine ⟨latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0,
    triangularDihedralIndexEquiv, ?_, ?_, ?_⟩
  · simpa [triangularDihedralRotation, triangularDihedralIndexEquiv] using
      triangularNegativeSwapAction_normalForm (1, false)
  · simpa [triangularDihedralReflection, triangularDihedralIndexEquiv] using
      triangularNegativeSwapAction_normalForm (0, true)
  · exact triangularNegativeSwapAction_normalForm

/-- The genuine twelve-element action realizes `p6m`. -/
theorem triangular_p6m_realization :
    hexagonalDihedralAction.IsOtherReversingAffineNormalForm
      hexagonalDihedralRotation hexagonalDihedralReflection .p6m := by
  let _ := hexagonalDihedralAction.torusMulAction
  refine ⟨latticeCoordinateHomeomorphAt (b := triangularLatticeBasis) rfl 0,
    hexagonalDihedralIndexEquiv, ?_, ?_, ?_⟩
  · simpa [hexagonalDihedralRotation, hexagonalDihedralIndexEquiv] using
      hexagonalDihedralAction_normalForm (2, true, false)
  · simpa [hexagonalDihedralReflection, hexagonalDihedralIndexEquiv] using
      hexagonalDihedralAction_normalForm (0, false, true)
  · exact hexagonalDihedralAction_normalForm

end AffineTorusAction

end

end MinMax.FlatTorus
