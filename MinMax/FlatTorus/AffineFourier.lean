import MinMax.FlatTorus.Fourier
import MinMax.FlatTorus.FrequencyOrbits
import Mathlib.LinearAlgebra.Determinant

/-!
# Affine pullback of torus characters

The Fourier indices are primal lattice vectors. Pullback by the inverse
linear part of an affine isometry sends an index to its image under
the forward linear part, multiplied by the determinant sign.
-/

namespace MinMax.FlatTorus

theorem detInBasis_eq_basisDet (basis : LatticeBasis) (z x : Plane) :
    detInBasis basis z x = basis.det ![z, x] := by
  rw [detInBasis_apply, Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem detInBasis_map_map (basis : LatticeBasis) (L : Plane →ₗ[ℝ] Plane) (z x : Plane) :
    detInBasis basis (L z) (L x) = LinearMap.det L * detInBasis basis z x := by
  rw [detInBasis_eq_basisDet, detInBasis_eq_basisDet]
  have h : (![L z, L x] : Fin 2 → Plane) = L ∘ ![z, x] := by
    funext i
    fin_cases i <;> rfl
  rw [h, basis.det_comp]

theorem detInBasis_smul_left (basis : LatticeBasis) (r : ℝ) (z x : Plane) :
    detInBasis basis (r • z) x = r * detInBasis basis z x := by
  simp only [detInBasis_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

theorem det_isometry_eq_one_or_neg_one (L : Plane ≃ₗᵢ[ℝ] Plane) :
    LinearMap.det L.toLinearEquiv.toLinearMap = 1 ∨
      LinearMap.det L.toLinearEquiv.toLinearMap = -1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h : b.toBasis.det (b.map L) = LinearMap.det L.toLinearEquiv.toLinearMap := by
    change b.toBasis.det (L.toLinearEquiv.toLinearMap ∘ b.toBasis) = _
    rw [b.toBasis.det_comp, b.toBasis.det_self, mul_one]
  rw [← h]
  exact b.det_to_matrix_orthonormalBasis_real (b.map L)

/-- The additive map on the torus induced by a lattice-preserving linear map. -/
def mapTorus (basis : LatticeBasis) (L : Plane →ₗ[ℝ] Plane)
    (hL : ∀ z : lattice basis, L (z : Plane) ∈ lattice basis) :
    Torus basis →+ Torus basis :=
  QuotientAddGroup.lift (lattice basis).toAddSubgroup
    ((QuotientAddGroup.mk' (lattice basis).toAddSubgroup).comp L.toAddMonoidHom)
    (fun z hz => (QuotientAddGroup.eq_zero_iff _).mpr (hL ⟨z, hz⟩))

@[simp] theorem mapTorus_coe (basis : LatticeBasis) (L : Plane →ₗ[ℝ] Plane)
    (hL : ∀ z : lattice basis, L (z : Plane) ∈ lattice basis) (x : Plane) :
    mapTorus basis L hL (x : Torus basis) = (L x : Torus basis) :=
  rfl

/-- The determinant-twisted image of a lattice frequency under an isometry. -/
noncomputable def twistedFrequency (basis : LatticeBasis) (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hL : ∀ z : lattice basis, L (z : Plane) ∈ lattice basis) (z : lattice basis) :
    lattice basis :=
  ⟨LinearMap.det L.toLinearEquiv.toLinearMap • L (z : Plane), by
    rcases det_isometry_eq_one_or_neg_one L with h | h
    · simpa only [h, one_smul] using hL z
    · simpa only [h, neg_smul, one_smul] using (lattice basis).neg_mem (hL z)⟩

/-- Pullback by the inverse linear isometry acts on the additive phase by
the determinant-twisted frequency. -/
theorem torusPhase_linear_pullback (basis : LatticeBasis) (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hL : ∀ z : lattice basis, L (z : Plane) ∈ lattice basis)
    (hLinv : ∀ z : lattice basis, L.symm (z : Plane) ∈ lattice basis)
    (z : lattice basis) (x : Torus basis) :
    torusPhase basis z (mapTorus basis L.symm.toLinearEquiv.toLinearMap hLinv x) =
      torusPhase basis (twistedFrequency basis L hL z) x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    rw [mapTorus_coe, torusPhase_coe, torusPhase_coe]
    have hdet : (LinearMap.det L.toLinearEquiv.toLinearMap) ^ 2 = 1 :=
      sq_eq_one_iff.mpr (det_isometry_eq_one_or_neg_one L)
    have hpair := detInBasis_map_map basis L.toLinearEquiv.toLinearMap (z : Plane) (L.symm x)
    change detInBasis basis (L (z : Plane)) (L (L.symm x)) =
      LinearMap.det L.toLinearEquiv.toLinearMap * detInBasis basis (z : Plane) (L.symm x)
      at hpair
    rw [L.apply_symm_apply] at hpair
    have hfreq : detInBasis basis (twistedFrequency basis L hL z) x =
        detInBasis basis z (L.symm x) := by
      unfold twistedFrequency
      rw [detInBasis_smul_left, hpair, ← mul_assoc, ← pow_two, hdet, one_mul]
    rw [hfreq]
    rfl

/-- The inverse affine pullback sends each character to the determinant-twisted
character multiplied by the character of the inverse translation. -/
theorem torusCharacter_affine_pullback (basis : LatticeBasis) (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hL : ∀ z : lattice basis, L (z : Plane) ∈ lattice basis)
    (hLinv : ∀ z : lattice basis, L.symm (z : Plane) ∈ lattice basis)
    (z : lattice basis) (x t : Torus basis) :
    torusCharacter basis z (mapTorus basis L.symm.toLinearEquiv.toLinearMap hLinv x + t) =
      torusCharacter basis z t * torusCharacter basis (twistedFrequency basis L hL z) x := by
  rw [AddChar.map_add_eq_mul, mul_comm]
  congr 1
  change (AddCircle.toCircle
      (torusPhase basis z (mapTorus basis L.symm.toLinearEquiv.toLinearMap hLinv x)) : ℂ) =
    AddCircle.toCircle (torusPhase basis (twistedFrequency basis L hL z) x)
  rw [torusPhase_linear_pullback basis L hL hLinv]

end MinMax.FlatTorus

namespace MinMax.FlatTorus

/-- The multiplier associated to a unit-period additive phase. -/
noncomputable def unitPhaseCharacter : AddChar (AddCircle (1 : ℝ)) ℂ where
  toFun x := AddCircle.toCircle x
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [AddCircle.toCircle_add, Circle.coe_mul]

theorem unitPhaseCharacter_injective : Function.Injective unitPhaseCharacter :=
  Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero)

theorem unitPhaseCharacter_neg (t : AddCircle (1 : ℝ)) :
    unitPhaseCharacter (-t) = star (unitPhaseCharacter t) := by
  change (AddCircle.toCircle (-t) : ℂ) = star (AddCircle.toCircle t : ℂ)
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  rfl

/-- A group action by lattice-preserving linear isometries and translations on
the torus. The translations are specified modulo the lattice. -/
structure AffineTorusAction (G : Type*) [Group G] (basis : LatticeBasis) where
  linear : G →* (Plane ≃ₗᵢ[ℝ] Plane)
  lattice_mem (g : G) (z : lattice basis) : linear g (z : Plane) ∈ lattice basis
  translation : G → Torus basis
  translation_mul (g h : G) :
    translation (g * h) =
      mapTorus basis (linear g).toLinearEquiv.toLinearMap (lattice_mem g) (translation h) +
        translation g

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

def linearTorus (g : G) : Torus basis →+ Torus basis :=
  mapTorus basis (A.linear g).toLinearEquiv.toLinearMap (A.lattice_mem g)

theorem linearTorus_one (x : Torus basis) : A.linearTorus 1 x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    rw [linearTorus, mapTorus_coe, map_one A.linear]
    rfl

theorem linearTorus_mul (g h : G) (x : Torus basis) :
    A.linearTorus (g * h) x = A.linearTorus g (A.linearTorus h x) := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    simp only [linearTorus, mapTorus_coe, map_mul A.linear]
    rfl

theorem translation_one : A.translation 1 = 0 := by
  have h := A.translation_mul 1 1
  change A.translation (1 * 1) = A.linearTorus 1 (A.translation 1) + A.translation 1 at h
  rw [one_mul, A.linearTorus_one] at h
  exact add_left_cancel (h.symm.trans (add_zero (A.translation 1)).symm)

/-- The affine action on the quotient torus. -/
@[instance_reducible]
def torusMulAction : MulAction G (Torus basis) where
  smul g x := A.linearTorus g x + A.translation g
  one_smul x := by
    change A.linearTorus 1 x + A.translation 1 = x
    rw [A.linearTorus_one, A.translation_one, add_zero]
  mul_smul g h x := by
    change A.linearTorus (g * h) x + A.translation (g * h) =
      A.linearTorus g (A.linearTorus h x + A.translation h) + A.translation g
    rw [A.linearTorus_mul, A.translation_mul, map_add, add_assoc]
    rfl

/-- The induced action on the primal-lattice indices of the Fourier characters. -/
@[instance_reducible]
noncomputable def frequencyMulAction : MulAction G (lattice basis) where
  smul g z := twistedFrequency basis (A.linear g) (A.lattice_mem g) z
  one_smul z := by
    apply Subtype.ext
    change LinearMap.det (A.linear 1).toLinearEquiv.toLinearMap • A.linear 1 (z : Plane) = _
    rw [A.linear.map_one]
    change LinearMap.det (1 : Plane →ₗ[ℝ] Plane) • (z : Plane) = (z : Plane)
    rw [map_one, one_smul]
  mul_smul g h z := by
    apply Subtype.ext
    change LinearMap.det (A.linear (g * h)).toLinearEquiv.toLinearMap •
        A.linear (g * h) (z : Plane) =
      LinearMap.det (A.linear g).toLinearEquiv.toLinearMap •
        A.linear g (LinearMap.det (A.linear h).toLinearEquiv.toLinearMap • A.linear h (z : Plane))
    have hcomp :
        (A.linear g * A.linear h).toLinearEquiv.toLinearMap =
          (A.linear g).toLinearEquiv.toLinearMap * (A.linear h).toLinearEquiv.toLinearMap := rfl
    simp only [map_mul A.linear, hcomp, map_mul LinearMap.det, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, map_smul, smul_smul]

theorem lattice_mem_inv (g : G) (w : lattice basis) :
    (A.linear g).symm (w : Plane) ∈ lattice basis := by
  simpa only [map_inv, LinearIsometryEquiv.coe_inv] using A.lattice_mem g⁻¹ w

theorem linearTorus_inv (g : G) (x : Torus basis) :
    A.linearTorus g⁻¹ x =
      mapTorus basis (A.linear g).symm.toLinearEquiv.toLinearMap (A.lattice_mem_inv g) x := by
  induction x using QuotientAddGroup.induction_on with
  | H x => simp only [linearTorus, mapTorus_coe, map_inv]; rfl

/-- The phase cocycle for inverse pullback on Fourier characters. -/
noncomputable def frequencyPhase :
    @FrequencyPhase G (lattice basis) (AddCircle (1 : ℝ)) _ A.frequencyMulAction _ := by
  letI := A.frequencyMulAction
  refine { phase := fun g z => torusPhase basis z (A.translation g⁻¹), phase_mul := ?_ }
  intro g h z
  rw [mul_inv_rev, A.translation_mul, map_add]
  change torusPhase basis z (A.linearTorus h⁻¹ (A.translation g⁻¹)) +
      torusPhase basis z (A.translation h⁻¹) =
    torusPhase basis (h • z) (A.translation g⁻¹) + torusPhase basis z (A.translation h⁻¹)
  rw [A.linearTorus_inv, torusPhase_linear_pullback basis (A.linear h) (A.lattice_mem h)
    (A.lattice_mem_inv h)]
  rfl

theorem frequencyPhase_neg (g : G) (z : lattice basis) :
    letI := A.frequencyMulAction
    A.frequencyPhase.phase g (-z) = -A.frequencyPhase.phase g z := by
  change torusPhase basis (-z) (A.translation g⁻¹) = -torusPhase basis z (A.translation g⁻¹)
  induction A.translation g⁻¹ using QuotientAddGroup.induction_on with
  | H x =>
    rw [torusPhase_coe, torusPhase_coe, ← AddCircle.coe_neg]
    rw [Submodule.coe_neg, ← neg_one_smul ℝ (z : Plane), detInBasis_smul_left, neg_one_mul]

theorem compatible_zero :
    letI := A.frequencyMulAction
    A.frequencyPhase.Compatible 0 := by
  intro g _
  change torusPhase basis 0 (A.translation g⁻¹) = 0
  induction A.translation g⁻¹ using QuotientAddGroup.induction_on with
  | H x => simp [torusPhase_coe, detInBasis_apply]

/-- Compatibility can be tested against the translations of the forward action. -/
theorem compatible_iff (z : lattice basis) :
    letI := A.frequencyMulAction
    A.frequencyPhase.Compatible z ↔
      ∀ g : G, g • z = z → torusPhase basis z (A.translation g) = 0 := by
  let := A.frequencyMulAction
  constructor
  · intro h g hg
    have hphase := h g⁻¹ ((inv_smul_eq_iff).mpr hg.symm)
    change torusPhase basis z (A.translation (g⁻¹)⁻¹) = 0 at hphase
    simpa only [inv_inv] using hphase
  · intro h g hg
    exact h g⁻¹ ((inv_smul_eq_iff).mpr hg.symm)

/-- If the affine action fixes the origin, every lattice frequency is compatible. -/
theorem compatible_of_fixes_origin
    (hfix : letI := A.torusMulAction; ∀ g : G, g • (0 : Torus basis) = 0)
    (z : lattice basis) :
    letI := A.frequencyMulAction
    A.frequencyPhase.Compatible z := by
  intro g _
  change torusPhase basis z (A.translation g⁻¹) = 0
  have h := hfix g⁻¹
  change A.linearTorus g⁻¹ 0 + A.translation g⁻¹ = 0 at h
  rw [map_zero, zero_add] at h
  rw [h, map_zero]

/-- The determinant-twisted group action commutes with negation of indices. -/
theorem frequency_smul_neg (g : G) (z : lattice basis) :
    letI := A.frequencyMulAction
    g • (-z) = -(g • z) := by
  apply Subtype.ext
  change LinearMap.det (A.linear g).toLinearEquiv.toLinearMap • A.linear g (-(z : Plane)) =
    -(LinearMap.det (A.linear g).toLinearEquiv.toLinearMap • A.linear g (z : Plane))
  rw [map_neg, smul_neg]

theorem frequency_smul_zero (g : G) :
    letI := A.frequencyMulAction
    g • (0 : lattice basis) = 0 := by
  apply Subtype.ext
  change LinearMap.det (A.linear g).toLinearEquiv.toLinearMap • A.linear g (0 : Plane) = 0
  rw [map_zero, smul_zero]

/-- Character covariance for the affine action and its associated phase cocycle. -/
theorem torusCharacter_smul_inv (g : G) (z : lattice basis) (x : Torus basis) :
    letI := A.torusMulAction
    letI := A.frequencyMulAction
    torusCharacter basis z (g⁻¹ • x) =
      unitPhaseCharacter (A.frequencyPhase.phase g z) * torusCharacter basis (g • z) x := by
  change torusCharacter basis z (A.linearTorus g⁻¹ x + A.translation g⁻¹) = _
  rw [A.linearTorus_inv]
  exact torusCharacter_affine_pullback basis (A.linear g) (A.lattice_mem g)
    (A.lattice_mem_inv g) z x (A.translation g⁻¹)

end AffineTorusAction
end MinMax.FlatTorus
