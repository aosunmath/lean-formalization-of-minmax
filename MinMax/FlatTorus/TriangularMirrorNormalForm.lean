import MinMax.FlatTorus.TriangularRotationQuotient

/-!
# Normal forms of triangular lattice reflections

The six shortest directions in a triangular period basis are the
rotation orbit of either sign of the first basis vector. A reversing
isometry is determined by the image of that vector.
-/

namespace MinMax.FlatTorus

open Function Set

private theorem triangular_form_eq_one_iff (m n : ℤ) :
    m ^ 2 - m * n + n ^ 2 = 1 ↔
      (m = 1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨ (m = -1 ∧ n = -1) ∨
      (m = -1 ∧ n = 0) ∨ (m = 0 ∧ n = -1) ∨ (m = 1 ∧ n = 1) := by
  constructor
  · intro h
    have hm : 3 * m ^ 2 ≤ 4 := by nlinarith only [h, sq_nonneg (m - 2 * n)]
    have hn : 3 * n ^ 2 ≤ 4 := by nlinarith only [h, sq_nonneg (n - 2 * m)]
    have hBounds (a : ℤ) (ha : 3 * a ^ 2 ≤ 4) : -1 ≤ a ∧ a ≤ 1 := by
      constructor
      · by_contra! hlt
        have h₂ : (2 : ℤ) ≤ -a := by omega
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) h₂ 2
        nlinarith only [ha, hsq]
      · by_contra! hgt
        have h₂ : (2 : ℤ) ≤ a := by omega
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) h₂ 2
        nlinarith only [ha, hsq]
    obtain ⟨hm₀, hm₁⟩ := hBounds m hm
    obtain ⟨hn₀, hn₁⟩ := hBounds n hn
    interval_cases m <;> interval_cases n <;> norm_num at *
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- The lattice vectors of the norm of the first triangular basis vector
are its six signed rotation directions. -/
theorem mem_triangular_directions_of_norm_eq (b : LatticeBasis) (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hDet : 0 < LinearMap.det L.toLinearMap) (hOrder : orderOf L = 3) (h₀ : L (b 0) = b 1)
    {p : Plane} (hp : p ∈ lattice b) (hNorm : ‖p‖ = ‖b 0‖) :
    p = b 0 ∨ p = b 1 ∨ p = -(b 0 + b 1) ∨ p = -b 0 ∨ p = -b 1 ∨ p = b 0 + b 1 := by
  have hc := (b.mem_span_iff_repr_mem ℤ p).mp hp
  obtain ⟨m, hm⟩ := hc 0
  obtain ⟨n, hn⟩ := hc 1
  have hRepr : (m : ℝ) • b 0 + (n : ℝ) • b 1 = p := by
    have h := b.sum_repr p
    rwa [Fin.sum_univ_two, ← hm, ← hn] at h
  have h := thirdTurn_pair_norm_sq L hDet hOrder (b 0) (m : ℝ) (n : ℝ)
  rw [h₀, hRepr, hNorm] at h
  have hNe : ‖b 0‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (b.ne_zero 0))
  have hQ : (m : ℝ) ^ 2 - (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 = 1 := by
    apply mul_left_cancel₀ hNe
    rw [← h, mul_one]
  have hQ' : m ^ 2 - m * n + n ^ 2 = 1 := by exact_mod_cast hQ
  rw [← hRepr]
  rcases (triangular_form_eq_one_iff m n).mp hQ' with
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    simp [add_comm]

/-- Composing a reversing triangular lattice isometry with a third-turn
power makes it the coordinate swap or its negative. -/
theorem exists_thirdTurn_pow_mul_eq_signed_swap_on_basis (b : LatticeBasis)
    (L J : Plane ≃ₗᵢ[ℝ] Plane) (hL : 0 < LinearMap.det L.toLinearMap)
    (hOrder : orderOf L = 3) (h₀ : L (b 0) = b 1) (h₁ : L (b 1) = -(b 0 + b 1))
    (hJ : LinearMap.det J.toLinearMap < 0)
    (hLat : ∀ p : lattice b, J (p : Plane) ∈ lattice b) :
    ∃ j : Fin 3,
      ((L ^ (j : ℕ) * J) (b 0) = b 1 ∧ (L ^ (j : ℕ) * J) (b 1) = b 0) ∨
      ((L ^ (j : ℕ) * J) (b 0) = -b 1 ∧ (L ^ (j : ℕ) * J) (b 1) = -b 0) := by
  have hMem : J (b 0) ∈ lattice b := hLat (latticeBasisVector b 0)
  have hDir := mem_triangular_directions_of_norm_eq b L hL hOrder h₀ hMem (J.norm_map (b 0))
  have hSum : L (-(b 0 + b 1)) = b 0 := by
    rw [map_neg, map_add, h₀, h₁]
    abel
  have hChoose : ∃ j : Fin 3, ((L ^ (j : ℕ) * J) (b 0) = b 1) ∨
      ((L ^ (j : ℕ) * J) (b 0) = -b 1) := by
    rcases hDir with (h | h | h | h | h | h)
    · refine ⟨1, Or.inl ?_⟩
      change L (J (b 0)) = _
      rw [h, h₀]
    · refine ⟨0, Or.inl ?_⟩
      simpa only [Fin.val_zero, pow_zero, one_mul] using h
    · refine ⟨2, Or.inl ?_⟩
      change L (L (J (b 0))) = _
      rw [h, hSum, h₀]
    · refine ⟨1, Or.inr ?_⟩
      change L (J (b 0)) = _
      rw [h, map_neg, h₀]
    · refine ⟨0, Or.inr ?_⟩
      simpa only [Fin.val_zero, pow_zero, one_mul] using h
    · refine ⟨2, Or.inr ?_⟩
      change L (L (J (b 0))) = _
      have h' : L (b 0 + b 1) = -b 0 := by
        simpa only [map_neg, neg_neg] using congrArg Neg.neg hSum
      rw [h, h', map_neg, h₀]
  obtain ⟨j, hj⟩ := hChoose
  let K := L ^ (j : ℕ) * J
  have hDetL : determinantHom L = 1 :=
    (det_isometry_eq_one_or_neg_one L).resolve_right (by linarith)
  have hDetJ : determinantHom J = -1 :=
    (det_isometry_eq_one_or_neg_one J).resolve_left (by linarith)
  have hDetK : LinearMap.det K.toLinearMap < 0 := by
    change determinantHom (L ^ (j : ℕ) * J) < 0
    rw [map_mul, map_pow, hDetL, hDetJ, one_pow, one_mul]
    exact neg_one_lt_zero
  have hConj := eq_mul_of_mul_inv_eq (conjugate_rotation_of_det_neg K L hDetK hL)
  have hMap : K (b 1) = L.symm (K (b 0)) := by
    have h := congrArg (fun P : Plane ≃ₗᵢ[ℝ] Plane => P (b 0)) hConj
    change K (L (b 0)) = L.symm (K (b 0)) at h
    rwa [h₀] at h
  have hInv : L.symm (b 1) = b 0 := L.symm_apply_eq.mpr h₀.symm
  refine ⟨j, ?_⟩
  change (K (b 0) = b 1 ∧ _) ∨ (K (b 0) = -b 1 ∧ _)
  rcases hj with h | h
  · exact Or.inl ⟨h, by rwa [h, hInv] at hMap⟩
  · exact Or.inr ⟨h, by rwa [h, map_neg, hInv] at hMap⟩

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- Period coordinates at a common fixed origin put a third turn and
a suitable representative of its reversing coset into their triangular
normal forms. Inversion at this origin becomes coordinatewise negation. -/
theorem exists_thirdTurnAndMirrorTorusCoordinates
    (r s : G) (x : Torus basis) (hFixed : letI := A.torusMulAction; ∀ g : G, g • x = x)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap) (hOrder : orderOf (A.linear r) = 3)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0) :
    letI := A.torusMulAction
    ∃ E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis,
      (∀ p, r • E p = E (thirdTurnCirclePair p)) ∧
      (∃ j : Fin 3,
        (∀ p, (r ^ (j : ℕ) * s) • E p = E (p.2, p.1)) ∨
        (∀ p, (r ^ (j : ℕ) * s) • E p = E (-p.2, -p.1))) ∧
      (∀ k : G, (∀ p : Plane, A.linear k p = -p) → ∀ p, k • E p = E (-p)) := by
  let _ := A.torusMulAction
  obtain ⟨b, hb, h₀, h₁, -, -, -⟩ :=
    exists_triangularRotationLatticeBasis basis (A.linear r) (A.lattice_mem r) hr hOrder
  have hLat (p : lattice b) : A.linear s (p : Plane) ∈ lattice b :=
    hb.ge (A.lattice_mem s ⟨p.val, hb.le p.property⟩)
  obtain ⟨j, hJ⟩ := exists_thirdTurn_pow_mul_eq_signed_swap_on_basis b (A.linear r) (A.linear s)
    hr hOrder h₀ h₁ hs hLat
  let E := latticeCoordinateHomeomorphAt hb x
  have hE (u v : ℝ) : E ((u : UnitAddCircle), (v : UnitAddCircle)) =
      x + ((u • b 0 + v • b 1 : Plane) : Torus basis) :=
    latticeCoordinateHomeomorphAt_coe hb x u v
  have hAction (k : G) (u v : ℝ) :
      k • E ((u : UnitAddCircle), (v : UnitAddCircle)) =
        x + ((u • A.linear k (b 0) + v • A.linear k (b 1) : Plane) : Torus basis) := by
    rw [hE, A.smul_add_plane_of_fixed k x (hFixed k), map_add, map_smul, map_smul]
  refine ⟨E, ?_, ⟨j, ?_⟩, ?_⟩
  · rintro ⟨u, v⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
    change r • E ((u : UnitAddCircle), (v : UnitAddCircle)) =
      E (-(v : UnitAddCircle), (u : UnitAddCircle) - (v : UnitAddCircle))
    rw [hAction, ← AddCircle.coe_neg, ← AddCircle.coe_sub, hE, h₀, h₁]
    congr 2
    rw [smul_neg, smul_add, neg_smul, sub_smul]
    abel
  · let k := r ^ (j : ℕ) * s
    have hK : A.linear k = A.linear r ^ (j : ℕ) * A.linear s := by dsimp [k]; rw [map_mul, map_pow]
    rcases hJ with ⟨hJ₀, hJ₁⟩ | ⟨hJ₀, hJ₁⟩
    · left
      rintro ⟨u, v⟩
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
      change k • E ((u : UnitAddCircle), (v : UnitAddCircle)) = E ((v : UnitAddCircle), (u : UnitAddCircle))
      rw [hAction, hE, hK, hJ₀, hJ₁, add_comm (u • b 1)]
    · right
      rintro ⟨u, v⟩
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
      change k • E ((u : UnitAddCircle), (v : UnitAddCircle)) = E (-(v : UnitAddCircle), -(u : UnitAddCircle))
      rw [hAction, ← AddCircle.coe_neg, ← AddCircle.coe_neg, hE, hK, hJ₀, hJ₁,
        smul_neg, smul_neg, neg_smul, neg_smul, add_comm (-(u • b 1))]
  · rintro k hInv ⟨u, v⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
    change k • E ((u : UnitAddCircle), (v : UnitAddCircle)) = E (-(u : UnitAddCircle), -(v : UnitAddCircle))
    rw [hAction, ← AddCircle.coe_neg, ← AddCircle.coe_neg, hE, hInv, hInv, smul_neg, smul_neg, neg_smul, neg_smul]

end AffineTorusAction

end MinMax.FlatTorus
