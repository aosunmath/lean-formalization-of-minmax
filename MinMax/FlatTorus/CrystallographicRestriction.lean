import MinMax.FlatTorus.AffineFourier
import MinMax.FlatTorus.DirectionalWidth
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.IntegralDomain

/-!
# Crystallographic restriction for the flat torus

The trace of a lattice-preserving isometry is an integer. For a
rotation it is twice the cosine of the angle. The five possible traces
give precisely the allowed rotation orders in the planar point group.
-/

namespace MinMax.FlatTorus

open Module

private theorem trace_isInteger (basis : LatticeBasis) (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hL : ∀ z : lattice basis, L (z : Plane) ∈ lattice basis) :
    ∃ k : ℤ, (k : ℝ) = LinearMap.trace ℝ Plane L.toLinearMap := by
  have hc (i : Fin 2) : ∃ k : ℤ, (k : ℝ) = basis.repr (L (basis i)) i :=
    ((basis.mem_span_iff_repr_mem ℤ _).mp (hL (latticeBasisVector basis i))) i
  obtain ⟨a, ha⟩ := hc 0
  obtain ⟨b, hb⟩ := hc 1
  refine ⟨a + b, ?_⟩
  rw [Int.cast_add, ha, hb, LinearMap.trace_eq_matrix_trace ℝ basis, Matrix.trace,
    Fin.sum_univ_two]
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply]

private instance : Fact (finrank ℝ Plane = 2) :=
  ⟨by simp [Plane, finrank_euclideanSpace]⟩

theorem trace_rotation (o : Orientation ℝ Plane (Fin 2)) (θ : Real.Angle) :
    LinearMap.trace ℝ Plane (o.rotation θ).toLinearMap = 2 * θ.cos := by
  obtain ⟨x, hx⟩ := exists_ne (0 : Plane)
  let b := o.basisRightAngleRotation x hx
  rw [LinearMap.trace_eq_matrix_trace ℝ b, o.rotation_eq_matrix_toLin θ hx,
    LinearMap.toMatrix_toLin, Matrix.trace, Fin.sum_univ_two]
  change θ.cos + θ.cos = 2 * θ.cos
  ring

/-- A nontrivial planar rotation fixes only the origin in the covering plane. -/
theorem injective_id_sub_of_isometry_det_pos (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hL : L ≠ 1) (hpos : 0 < LinearMap.det L.toLinearMap) :
    Function.Injective ((LinearMap.id : Plane →ₗ[ℝ] Plane) - L.toLinearMap) := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  obtain ⟨θ, hθ⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos hpos
  have hθ₀ : θ ≠ 0 := by
    intro hz
    apply hL
    rw [hθ, hz, o.rotation_zero, LinearIsometryEquiv.one_def]
  apply (injective_iff_map_eq_zero (LinearMap.id - L.toLinearMap)).mpr
  intro x hx
  change x - L x = 0 at hx
  by_contra hne
  apply hθ₀
  apply (o.rotation_eq_self_iff_angle_eq_zero hne _).mp
  rw [← hθ]
  exact (sub_eq_zero.mp hx).symm

private theorem pow_rotation (o : Orientation ℝ Plane (Fin 2)) (θ : Real.Angle) (n : ℕ) :
    o.rotation θ ^ n = o.rotation (n • θ) := by
  induction n with
  | zero => simp [LinearIsometryEquiv.one_def]
  | succ n ih =>
    rw [pow_succ, ih, succ_nsmul]
    apply LinearIsometryEquiv.ext
    intro x
    exact o.rotation_rotation _ _ _

private theorem angle_eq_or_eq_neg_of_cos (θ : Real.Angle) (x : ℝ)
    (h : θ.cos = Real.cos x) : θ = (x : Real.Angle) ∨ θ = -(x : Real.Angle) := by
  have hh : Real.cos θ.toReal = Real.cos x := by
    rw [← Real.Angle.cos_coe, Real.Angle.coe_toReal]
    exact h
  simpa only [Real.Angle.coe_toReal] using Real.Angle.cos_eq_iff_coe_eq_or_eq_neg.mp hh

private theorem orderOf_rotation_eq_addOrderOf (o : Orientation ℝ Plane (Fin 2)) (θ : Real.Angle) :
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

private theorem orderOf_rotation_period_div (o : Orientation ℝ Plane (Fin 2)) (θ : Real.Angle)
    {n : ℕ} (hn : 0 < n) (h : θ.cos = Real.cos (2 * Real.pi / n)) : orderOf (o.rotation θ) = n := by
  let _ : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  have horder : addOrderOf ((2 * Real.pi / (n : ℝ) : ℝ) : Real.Angle) = n :=
    AddCircle.addOrderOf_period_div hn
  rw [orderOf_rotation_eq_addOrderOf]
  rcases angle_eq_or_eq_neg_of_cos θ _ h with hθ | hθ
  · exact hθ.symm ▸ horder
  · rw [hθ, addOrderOf_neg, horder]

/-- The exact order and trace pairs for planar lattice-preserving rotations. -/
theorem crystallographic_rotation_order_trace (basis : LatticeBasis) (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hL : ∀ z : lattice basis, L (z : Plane) ∈ lattice basis)
    (hpos : 0 < LinearMap.det L.toLinearMap) :
    ∃ k : ℤ, (k : ℝ) = LinearMap.trace ℝ Plane L.toLinearMap ∧
      (orderOf L, k) ∈ ({(1, 2), (2, -2), (3, -1), (4, 0), (6, 1)} : Finset (ℕ × ℤ)) := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  obtain ⟨k, hk⟩ := trace_isInteger basis L hL
  obtain ⟨θ, rfl⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos hpos
  refine ⟨k, hk, ?_⟩
  rw [trace_rotation] at hk
  have hlo : -1 ≤ θ.cos := by
    rw [← Real.Angle.coe_toReal θ, Real.Angle.cos_coe]
    exact Real.neg_one_le_cos _
  have hhi : θ.cos ≤ 1 := by
    rw [← Real.Angle.coe_toReal θ, Real.Angle.cos_coe]
    exact Real.cos_le_one _
  have hk₁ : (-2 : ℤ) ≤ k := by exact_mod_cast (show (-2 : ℝ) ≤ k by linarith)
  have hk₂ : k ≤ (2 : ℤ) := by exact_mod_cast (show (k : ℝ) ≤ 2 by linarith)
  interval_cases k <;> norm_num at hk
  · have h : orderOf (o.rotation θ) = 2 := orderOf_rotation_period_div o θ (by decide) (by
      rw [show 2 * Real.pi / (2 : ℕ) = Real.pi by norm_num, Real.cos_pi]
      linarith)
    rw [h]
    decide
  · have h : orderOf (o.rotation θ) = 3 := orderOf_rotation_period_div o θ (by decide) (by
      rw [show 2 * Real.pi / (3 : ℕ) = Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      linarith)
    rw [h]
    decide
  · have h : orderOf (o.rotation θ) = 4 := orderOf_rotation_period_div o θ (by decide) (by
      rw [show 2 * Real.pi / (4 : ℕ) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
      linarith)
    rw [h]
    decide
  · have h : orderOf (o.rotation θ) = 6 := orderOf_rotation_period_div o θ (by decide) (by
      rw [show 2 * Real.pi / (6 : ℕ) = Real.pi / 3 by push_cast; ring, Real.cos_pi_div_three]
      linarith)
    rw [h]
    decide
  · have h : θ.cos = Real.cos 0 := by rw [Real.cos_zero]; linarith
    have hθ : θ = 0 := by simpa using angle_eq_or_eq_neg_of_cos θ 0 h
    rw [hθ, o.rotation_zero, ← LinearIsometryEquiv.one_def, orderOf_one]
    decide

/-- An orientation-preserving isometry that preserves a planar lattice has
order one, two, three, four, or six. -/
theorem crystallographic_rotation_order (basis : LatticeBasis) (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hL : ∀ z : lattice basis, L (z : Plane) ∈ lattice basis)
    (hpos : 0 < LinearMap.det L.toLinearMap) :
    orderOf L ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  obtain ⟨k, _, hk⟩ := crystallographic_rotation_order_trace basis L hL hpos
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk ⊢
  omega

private theorem trace_eq_zero_of_det_neg (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hneg : LinearMap.det L.toLinearMap < 0) :
    LinearMap.trace ℝ Plane L.toLinearMap = 0 := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  let J := o.rightAngleRotation.toLinearMap
  let F := L.toLinearMap
  have hmap : Orientation.map (Fin 2) L.toLinearEquiv o = -o :=
    (o.map_eq_neg_iff_det_neg L.toLinearEquiv (by simp [finrank_euclideanSpace])).mpr hneg
  have hanti : F * J = -(J * F) := by
    apply LinearMap.ext
    intro x
    have h := o.rightAngleRotation_map L (L x)
    rw [hmap, o.rightAngleRotation_neg_orientation, L.symm_apply_apply] at h
    exact h.symm
  have hJ : J * J = -(1 : Plane →ₗ[ℝ] Plane) := by
    apply LinearMap.ext
    intro x
    exact o.rightAngleRotation_rightAngleRotation x
  have hreorder : J * F * J = F := by
    rw [mul_assoc, hanti, mul_neg, ← mul_assoc, hJ]
    simp
  have h : LinearMap.trace ℝ Plane F = -LinearMap.trace ℝ Plane F := by
    calc
      _ = LinearMap.trace ℝ Plane (J * F * J) := congrArg _ hreorder.symm
      _ = LinearMap.trace ℝ Plane (J * (J * F)) := LinearMap.trace_mul_comm ℝ _ _
      _ = _ := by rw [← mul_assoc, hJ]; simp
  change LinearMap.trace ℝ Plane F = 0
  linarith

/-- An orientation-reversing linear isometry of the plane has order two. -/
theorem orderOf_isometry_of_det_neg (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hneg : LinearMap.det L.toLinearMap < 0) : orderOf L = 2 := by
  let F := L.toLinearMap
  have htrace : LinearMap.trace ℝ Plane F = 0 := trace_eq_zero_of_det_neg L hneg
  have hdet : LinearMap.det F = -1 :=
    (det_isometry_eq_one_or_neg_one L).resolve_left (by change LinearMap.det F < 0 at hneg; linarith)
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hchar : F.charpoly = Polynomial.X ^ 2 - 1 := by
    rw [← LinearMap.charpoly_toMatrix F b, Matrix.charpoly_fin_two,
      ← LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.det_toMatrix, htrace, hdet]
    simp [sub_eq_add_neg]
  have hF : F ^ 2 = 1 := by
    have h := LinearMap.aeval_self_charpoly F
    rw [hchar] at h
    exact sub_eq_zero.mp (by simpa using h)
  have hpow : L ^ 2 = 1 := by
    apply LinearIsometryEquiv.ext
    intro x
    rw [pow_two]
    change (F * F) x = (1 : Plane →ₗ[ℝ] Plane) x
    exact LinearMap.congr_fun (by simpa only [pow_two] using hF) x
  have hle := orderOf_le_of_pow_eq_one (by decide : 0 < 2) hpow
  have hpos := (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hpow⟩).orderOf_pos
  have hne : orderOf L ≠ 1 := by
    intro he
    have h := orderOf_eq_one_iff.mp he
    subst L
    rw [LinearIsometryEquiv.one_def] at hneg
    simp at hneg
    linarith
  omega

private noncomputable def rotationHom (o : Orientation ℝ Plane (Fin 2)) :
    Multiplicative Real.Angle →* (Plane ≃ₗᵢ[ℝ] Plane) where
  toFun θ := o.rotation θ.toAdd
  map_one' := o.rotation_zero.trans LinearIsometryEquiv.one_def.symm
  map_mul' _ _ := LinearIsometryEquiv.ext (fun x => (o.rotation_rotation _ _ x).symm)

private theorem injective_rotationHom (o : Orientation ℝ Plane (Fin 2)) :
    Function.Injective (rotationHom o) := by
  intro θ ψ h
  change o.rotation θ.toAdd = o.rotation ψ.toAdd at h
  obtain ⟨x, hx⟩ := exists_ne (0 : Plane)
  have he : o.rotation (θ.toAdd - ψ.toAdd) x = x := by
    rw [sub_eq_add_neg, ← o.rotation_rotation, h, o.rotation_rotation,
      add_neg_cancel, o.rotation_zero]
    rfl
  exact Multiplicative.toAdd.injective (sub_eq_zero.mp
    ((o.rotation_eq_self_iff_angle_eq_zero hx _).mp he))

private noncomputable def angleCircleHom : Multiplicative Real.Angle →* Circle where
  toFun θ := θ.toAdd.toCircle
  map_one' := Real.Angle.toCircle_zero
  map_mul' _ _ := Real.Angle.toCircle_add _ _

private theorem injective_angleCircleHom : Function.Injective angleCircleHom := by
  intro θ ψ h
  apply Multiplicative.toAdd.injective
  change θ.toAdd.toCircle = ψ.toAdd.toCircle at h
  simpa using congrArg (fun z : Circle => (Complex.arg z : Real.Angle)) h

/-- Every finite orientation-preserving point group in the Euclidean plane
is cyclic. -/
theorem isCyclic_of_finite_rotation_subgroup
    (H : Subgroup (Plane ≃ₗᵢ[ℝ] Plane)) [Finite H]
    (hpos : ∀ L : H, 0 < LinearMap.det L.val.toLinearMap) : IsCyclic H := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  let R := rotationHom o
  have hH : H ≤ R.range := by
    intro L hL
    obtain ⟨θ, hθ⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos (hpos ⟨L, hL⟩)
    exact ⟨Multiplicative.ofAdd θ, hθ.symm⟩
  let e := MonoidHom.ofInjective (f := R) (injective_rotationHom o)
  let χ := Circle.coeHom.comp
    (angleCircleHom.comp (e.symm.toMonoidHom.comp (Subgroup.inclusion hH)))
  apply isCyclic_of_injective_ringHom χ
  exact Subtype.val_injective.comp
    (injective_angleCircleHom.comp (e.symm.injective.comp (Subgroup.inclusion_injective hH)))

/-- The orientation-preserving part of a finite lattice point group has
cardinality one, two, three, four, or six. -/
theorem card_finite_lattice_rotation_subgroup
    (basis : LatticeBasis) (H : Subgroup (Plane ≃ₗᵢ[ℝ] Plane)) [Finite H]
    (hpos : ∀ L : H, 0 < LinearMap.det L.val.toLinearMap)
    (hlattice : ∀ (L : H) (z : lattice basis), L.val (z : Plane) ∈ lattice basis) :
    Nat.card H ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  let _ := isCyclic_of_finite_rotation_subgroup H hpos
  obtain ⟨L, hL⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  rw [← hL, ← orderOf_injective H.subtype Subtype.val_injective L]
  exact crystallographic_rotation_order basis L.val (hlattice L) (hpos L)

/-- A planar orientation-reversing isometry conjugates every rotation to
its inverse. -/
theorem conjugate_rotation_of_det_neg (S R : Plane ≃ₗᵢ[ℝ] Plane)
    (hS : LinearMap.det S.toLinearMap < 0)
    (hR : 0 < LinearMap.det R.toLinearMap) : S * R * S⁻¹ = R⁻¹ := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  obtain ⟨θ, rfl⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos hR
  have hmap : Orientation.map (Fin 2) S.toLinearEquiv o = -o :=
    (o.map_eq_neg_iff_det_neg S.toLinearEquiv (by simp [finrank_euclideanSpace])).mpr hS
  have he (x : Plane) := o.rotation_map θ S x
  simp only [hmap, o.rotation_neg_orientation_eq_neg] at he
  apply LinearIsometryEquiv.ext
  intro x
  change S (o.rotation θ (S.symm x)) = (o.rotation θ).symm x
  rw [o.rotation_symm]
  exact (he x).symm

/-- The determinant of a planar linear isometry as a multiplicative map. -/
noncomputable def determinantHom : (Plane ≃ₗᵢ[ℝ] Plane) →* ℝ where
  toFun L := LinearMap.det L.toLinearMap
  map_one' := by simp [LinearIsometryEquiv.one_def]
  map_mul' F G := show LinearMap.det (F.toLinearMap * G.toLinearMap) = _ from map_mul _ _ _

private theorem det_eq_one_of_pos (L : Plane ≃ₗᵢ[ℝ] Plane)
    (h : 0 < LinearMap.det L.toLinearMap) : LinearMap.det L.toLinearMap = 1 :=
  (det_isometry_eq_one_or_neg_one L).resolve_right (by intro he; linarith)

private theorem det_eq_neg_one_of_neg (L : Plane ≃ₗᵢ[ℝ] Plane)
    (h : LinearMap.det L.toLinearMap < 0) : LinearMap.det L.toLinearMap = -1 :=
  (det_isometry_eq_one_or_neg_one L).resolve_left (by intro he; linarith)

/-- The subgroup of the point group consisting of the rotations. -/
noncomputable def rotationSubgroup (H : Subgroup (Plane ≃ₗᵢ[ℝ] Plane)) :
    Subgroup (Plane ≃ₗᵢ[ℝ] Plane) :=
  H ⊓ determinantHom.ker

theorem mem_rotationSubgroup_iff {H : Subgroup (Plane ≃ₗᵢ[ℝ] Plane)}
    {L : Plane ≃ₗᵢ[ℝ] Plane} :
    L ∈ rotationSubgroup H ↔ L ∈ H ∧ 0 < LinearMap.det L.toLinearMap := by
  change L ∈ H ∧ determinantHom L = 1 ↔ L ∈ H ∧ 0 < LinearMap.det L.toLinearMap
  constructor
  · rintro ⟨hL, hdet⟩
    change LinearMap.det L.toLinearMap = 1 at hdet
    exact ⟨hL, hdet ▸ zero_lt_one⟩
  · rintro ⟨hL, hdet⟩
    exact ⟨hL, det_eq_one_of_pos L hdet⟩

/-- A finite planar lattice point group has a cyclic rotation subgroup of
one of the five crystallographic orders. -/
theorem finite_lattice_pointGroup_rotations
    (basis : LatticeBasis) (H : Subgroup (Plane ≃ₗᵢ[ℝ] Plane)) [Finite H]
    (hlattice : ∀ (L : H) (z : lattice basis), L.val (z : Plane) ∈ lattice basis) :
    IsCyclic (rotationSubgroup H) ∧ Nat.card (rotationSubgroup H) ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  have hle : rotationSubgroup H ≤ H := inf_le_left
  let _ : Finite (rotationSubgroup H) :=
    Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  have hpos (L : rotationSubgroup H) : 0 < LinearMap.det L.val.toLinearMap :=
    (mem_rotationSubgroup_iff.mp L.property).2
  exact ⟨isCyclic_of_finite_rotation_subgroup (rotationSubgroup H) hpos,
    card_finite_lattice_rotation_subgroup basis (rotationSubgroup H) hpos
      (fun L z => hlattice (Subgroup.inclusion hle L) z)⟩

/-- If the point group contains a reversing linear isometry, its complement
of the rotation subgroup is one coset. -/
theorem pointGroup_eq_rotations_union_reflection_coset
    (H : Subgroup (Plane ≃ₗᵢ[ℝ] Plane)) (S : H)
    (hS : LinearMap.det S.val.toLinearMap < 0) :
    (H : Set (Plane ≃ₗᵢ[ℝ] Plane)) =
      (rotationSubgroup H : Set (Plane ≃ₗᵢ[ℝ] Plane)) ∪
        ((S.val * ·) '' (rotationSubgroup H : Set (Plane ≃ₗᵢ[ℝ] Plane))) := by
  have hpow : S.val ^ 2 = 1 := by
    simpa only [orderOf_isometry_of_det_neg S.val hS] using pow_orderOf_eq_one S.val
  rw [pow_two] at hpow
  ext L
  constructor
  · intro hL
    by_cases hpos : 0 < LinearMap.det L.toLinearMap
    · exact Or.inl (mem_rotationSubgroup_iff.mpr ⟨hL, hpos⟩)
    · have hLdet : determinantHom L = -1 :=
        (det_isometry_eq_one_or_neg_one L).resolve_left (by intro he; exact hpos (he ▸ zero_lt_one))
      have hSdet : determinantHom S.val = -1 := det_eq_neg_one_of_neg _ hS
      refine Or.inr ⟨S.val * L, mem_rotationSubgroup_iff.mpr ⟨H.mul_mem S.property hL, ?_⟩, ?_⟩
      · change 0 < determinantHom (S.val * L)
        rw [map_mul, hSdet, hLdet]
        norm_num
      · change S.val * (S.val * L) = L
        rw [← mul_assoc, hpow, one_mul]
  · rintro (hL | ⟨R, hR, rfl⟩)
    · exact (mem_rotationSubgroup_iff.mp hL).1
    · exact H.mul_mem S.property (mem_rotationSubgroup_iff.mp hR).1

/-- A reversing coset has the same cardinality as the rotation subgroup. -/
theorem card_pointGroup_of_reversing_isometry
    (H : Subgroup (Plane ≃ₗᵢ[ℝ] Plane)) [Finite H] (S : H)
    (hS : LinearMap.det S.val.toLinearMap < 0) :
    Nat.card H = 2 * Nat.card (rotationSubgroup H) := by
  let K : Set (Plane ≃ₗᵢ[ℝ] Plane) := rotationSubgroup H
  let f : (Plane ≃ₗᵢ[ℝ] Plane) → (Plane ≃ₗᵢ[ℝ] Plane) := (S.val * ·)
  have hK : K.Finite := (Set.toFinite (H : Set (Plane ≃ₗᵢ[ℝ] Plane))).subset inf_le_left
  have hdisj : Disjoint K (f '' K) := by
    apply Set.disjoint_left.mpr
    rintro _ hL ⟨R, hR, rfl⟩
    have h₀ : determinantHom (S.val * R) = 1 :=
      det_eq_one_of_pos _ (mem_rotationSubgroup_iff.mp hL).2
    have h₁ : determinantHom S.val = -1 := det_eq_neg_one_of_neg _ hS
    have h₂ : determinantHom R = 1 := det_eq_one_of_pos _ (mem_rotationSubgroup_iff.mp hR).2
    rw [map_mul, h₁, h₂] at h₀
    norm_num at h₀
  change (H : Set (Plane ≃ₗᵢ[ℝ] Plane)).ncard = 2 * K.ncard
  rw [pointGroup_eq_rotations_union_reflection_coset H S hS]
  change (K ∪ f '' K).ncard = _
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel h
  rw [Set.ncard_union_eq hdisj hK (hK.image f), Set.ncard_image_of_injective K hf, two_mul]

/-- The point group of a finite affine action on the flat torus satisfies
the crystallographic restriction. -/
theorem AffineTorusAction.finite_linear_pointGroup_rotations
    {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis) :
    IsCyclic (rotationSubgroup A.linear.range) ∧
      Nat.card (rotationSubgroup A.linear.range) ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  let _ := Finite.of_surjective A.linear.rangeRestrict A.linear.rangeRestrict_surjective
  apply finite_lattice_pointGroup_rotations basis
  rintro ⟨_, ⟨g, rfl⟩⟩ z
  exact A.lattice_mem g z

end MinMax.FlatTorus
