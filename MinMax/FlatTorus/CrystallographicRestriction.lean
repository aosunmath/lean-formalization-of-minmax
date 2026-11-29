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

private theorem trace_rotation (o : Orientation ℝ Plane (Fin 2)) (θ : Real.Angle) :
    LinearMap.trace ℝ Plane (o.rotation θ).toLinearMap = 2 * θ.cos := by
  obtain ⟨x, hx⟩ := exists_ne (0 : Plane)
  let b := o.basisRightAngleRotation x hx
  rw [LinearMap.trace_eq_matrix_trace ℝ b, o.rotation_eq_matrix_toLin θ hx,
    LinearMap.toMatrix_toLin, Matrix.trace, Fin.sum_univ_two]
  change θ.cos + θ.cos = 2 * θ.cos
  ring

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

private theorem nsmul_angle_eq_zero_of_cos (θ : Real.Angle) (n : ℕ) (x : ℝ)
    (hc : θ.cos = Real.cos x) (hx : (n : ℝ) * x = 2 * Real.pi) : n • θ = 0 := by
  have hzero : n • (x : Real.Angle) = 0 := by
    rw [← Real.Angle.natCast_mul_eq_nsmul, hx, Real.Angle.coe_two_pi]
  rcases angle_eq_or_eq_neg_of_cos θ x hc with h | h
  · rwa [h]
  · rw [h, ← Real.Angle.coe_neg, ← Real.Angle.natCast_mul_eq_nsmul, mul_neg, hx,
      Real.Angle.coe_neg, Real.Angle.coe_two_pi, neg_zero]

private theorem exists_rotation_pow_eq_one_of_trace (o : Orientation ℝ Plane (Fin 2))
    (θ : Real.Angle) (k : ℤ) (hk : (k : ℝ) = 2 * θ.cos) :
    ∃ n : ℕ, n ∈ ({1, 2, 3, 4, 6} : Finset ℕ) ∧ o.rotation θ ^ n = 1 := by
  have hl : -1 ≤ θ.cos := by
    rw [← Real.Angle.coe_toReal θ, Real.Angle.cos_coe]
    exact Real.neg_one_le_cos _
  have hu : θ.cos ≤ 1 := by
    rw [← Real.Angle.coe_toReal θ, Real.Angle.cos_coe]
    exact Real.cos_le_one _
  have hk₁ : (-2 : ℤ) ≤ k := by exact_mod_cast (show (-2 : ℝ) ≤ k by linarith)
  have hk₂ : k ≤ (2 : ℤ) := by exact_mod_cast (show (k : ℝ) ≤ 2 by linarith)
  suffices ∃ n : ℕ, n ∈ ({1, 2, 3, 4, 6} : Finset ℕ) ∧ n • θ = 0 by
    obtain ⟨n, hn, hzero⟩ := this
    exact ⟨n, hn, by rw [pow_rotation, hzero, o.rotation_zero, LinearIsometryEquiv.one_def]⟩
  interval_cases k <;> norm_num at hk
  · refine ⟨2, by decide, nsmul_angle_eq_zero_of_cos θ 2 Real.pi ?_ (by norm_num)⟩
    rw [Real.cos_pi]
    linarith
  · refine ⟨3, by decide, nsmul_angle_eq_zero_of_cos θ 3 (2 * Real.pi / 3) ?_ (by push_cast; ring)⟩
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    linarith
  · refine ⟨4, by decide, nsmul_angle_eq_zero_of_cos θ 4 (Real.pi / 2) ?_ (by push_cast; ring)⟩
    rw [Real.cos_pi_div_two]
    linarith
  · refine ⟨6, by decide, nsmul_angle_eq_zero_of_cos θ 6 (Real.pi / 3) ?_ (by push_cast; ring)⟩
    rw [Real.cos_pi_div_three]
    linarith
  · refine ⟨1, by decide, ?_⟩
    have h : θ.cos = Real.cos 0 := by rw [Real.cos_zero]; linarith
    simpa using angle_eq_or_eq_neg_of_cos θ 0 h

/-- An orientation-preserving isometry that preserves a planar lattice has
order one, two, three, four, or six. -/
theorem crystallographic_rotation_order (basis : LatticeBasis) (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hL : ∀ z : lattice basis, L (z : Plane) ∈ lattice basis)
    (hpos : 0 < LinearMap.det L.toLinearMap) :
    orderOf L ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  obtain ⟨k, hk⟩ := trace_isInteger basis L hL
  obtain ⟨θ, rfl⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos hpos
  rw [trace_rotation] at hk
  obtain ⟨n, hn, hpow⟩ := exists_rotation_pow_eq_one_of_trace o θ k hk
  have hdvd := orderOf_dvd_of_pow_eq_one hpow
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have hnpos : 0 < n := by omega
  have hle : orderOf (o.rotation θ) ≤ n := Nat.le_of_dvd hnpos hdvd
  have hnle : n ≤ 6 := by omega
  have horder_le : orderOf (o.rotation θ) ≤ 6 := hle.trans hnle
  interval_cases n <;> interval_cases orderOf (o.rotation θ) <;> simp_all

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

private noncomputable def determinantHom : (Plane ≃ₗᵢ[ℝ] Plane) →* ℝ where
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
