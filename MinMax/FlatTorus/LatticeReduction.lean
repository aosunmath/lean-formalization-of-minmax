import MinMax.FlatTorus.LatticeShortestBasis
import MinMax.FlatTorus.PolygonWidthSimilarity
import MinMax.FlatTorus.SquareRotationLattice

/-!
# Systolic reduction of a planar lattice

Extend a shortest vector to a basis, rotate it to the real axis, and
divide by the systole. An integer shear and coordinate reflections then
put the second vector in the reduction interval.
-/

namespace MinMax.FlatTorus

open Set

theorem mem_lattice_map_iff (basis : LatticeBasis) (L : Plane ≃ₗ[ℝ] Plane) (p : Plane) :
    p ∈ lattice basis ↔ L p ∈ lattice (basis.map L) := by
  have h : lattice (basis.map L) = Submodule.map (L.toLinearMap.restrictScalars ℤ) (lattice basis) := by
    rw [lattice, lattice, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨basis i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  rw [h]
  exact ⟨fun hp => ⟨p, hp, rfl⟩, fun ⟨q, hq, he⟩ => L.injective he ▸ hq⟩

private theorem lattice_eq_of_signed_shear {B C : LatticeBasis} (k : ℤ)
    (hFirst : C 0 = B 0 ∨ C 0 = -B 0) (hSecond : C 1 = B 1 + k • B 0) : lattice C = lattice B := by
  have hB (i : Fin 2) : B i ∈ lattice B := Submodule.subset_span ⟨i, rfl⟩
  have hC (i : Fin 2) : C i ∈ lattice C := Submodule.subset_span ⟨i, rfl⟩
  have hC₀ : C 0 ∈ lattice B := by
    rcases hFirst with h | h
    · exact h.symm ▸ hB 0
    · exact h.symm ▸ (lattice B).neg_mem (hB 0)
  have hB₀ : B 0 ∈ lattice C := by
    rcases hFirst with h | h
    · exact h ▸ hC 0
    · have h' : -C 0 = B 0 := neg_eq_iff_eq_neg.mpr h
      exact h' ▸ (lattice C).neg_mem (hC 0)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hC₀
    · change C 1 ∈ lattice B
      rw [hSecond]
      exact (lattice B).add_mem (hB 1) ((lattice B).smul_mem k (hB 0))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hB₀
    · change B 1 ∈ lattice C
      rw [show B 1 = C 1 - k • B 0 by rw [hSecond, add_sub_cancel_right]]
      exact (lattice C).sub_mem (hC 1) ((lattice C).smul_mem k hB₀)

private theorem exists_coordinateBasis (x A : ℝ) (hA : A ≠ 0) :
    ∃ B : LatticeBasis, B 0 = WithLp.toLp 2 ![1, 0] ∧ B 1 = WithLp.toLp 2 ![x, A] := by
  let v : Fin 2 → Plane := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![x, A]]
  have hV : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    rw [Fin.sum_univ_two] at hw
    have h₁ := congrArg (fun z : Plane => z 1) hw
    have h₀ := congrArg (fun z : Plane => z 0) hw
    simp [v] at h₀ h₁
    have hw₁ := h₁.resolve_right hA
    fin_cases i
    · simpa [hw₁] using h₀
    · exact hw₁
  let B := basisOfLinearIndependentOfCardEqFinrank hV (by simp [Plane])
  have hB : (B : Fin 2 → Plane) = v := coe_basisOfLinearIndependentOfCardEqFinrank hV _
  exact ⟨B, congrFun hB 0, congrFun hB 1⟩

private noncomputable def coordinateSigns (ε η : ℝ) (hε : |ε| = 1) (hη : |η| = 1) : Plane ≃ₗᵢ[ℝ] Plane := by
  let f (p : Plane) : Plane := WithLp.toLp 2 ![ε * p 0, η * p 1]
  have a : ε * ε = 1 := by rw [← pow_two, ← sq_abs, hε, one_pow]
  have b : η * η = 1 := by rw [← pow_two, ← sq_abs, hη, one_pow]
  have hInv (p : Plane) : f (f p) = p := by
    ext i
    fin_cases i <;> simp [f, ← mul_assoc, a, b]
  let e : Plane ≃ₗ[ℝ] Plane :=
    { toFun := f
      invFun := f
      left_inv := hInv
      right_inv := hInv
      map_add' p q := by ext i; fin_cases i <;> simp [f, mul_add]
      map_smul' r p := by
        ext i
        fin_cases i <;> simp [f, smul_eq_mul, mul_left_comm] }
  refine ⟨e, fun p => ?_⟩
  change ‖f p‖ = ‖p‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  change √(‖ε * p 0‖ ^ 2 + ‖η * p 1‖ ^ 2) = _
  simp [norm_mul, Real.norm_eq_abs, hε, hη]

/-- A similarity of ratio inverse systole sends a shortest vector to the
positive horizontal unit vector, while transporting its lattice basis. -/
theorem exists_systolic_unit_basis (basis : LatticeBasis) :
    ∃ (s : ℝ) (L : Plane ≃ₗ[ℝ] Plane) (B : LatticeBasis), 0 < s ∧
      latticeSystole basis = ENNReal.ofReal s ∧
      (∀ p : Plane, ‖L p‖ = s⁻¹ * ‖p‖) ∧
      (∀ p : Plane, p ∈ lattice basis ↔ L p ∈ lattice B) ∧
      B 0 = WithLp.toLp 2 ![1, 0] := by
  obtain ⟨B, hSame, hSys, _⟩ := exists_same_lattice_basis_startingWith_systole basis
  let s := ‖B 0‖
  have hs : 0 < s := norm_pos_iff.mpr (B.ne_zero 0)
  obtain ⟨c, hc⟩ := exists_complexCoordinates_on_real_axis (B 0) (B.ne_zero 0)
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let u : ℂˣ := Units.mk0 (s : ℂ)⁻¹ (inv_ne_zero hsC)
  let L := (c.toLinearEquiv.trans (u.mulLeftLinearEquiv ℝ ℂ)).trans planeComplex.symm.toLinearEquiv
  refine ⟨s, L, B.map L, hs, hSys, ?_, ?_, ?_⟩
  · intro p
    change ‖planeComplex.symm ((s : ℂ)⁻¹ * c p)‖ = _
    rw [planeComplex.symm.norm_map, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, c.norm_map]
  · intro p
    rw [← hSame]
    exact mem_lattice_map_iff B L p
  · change planeComplex.symm ((s : ℂ)⁻¹ * c (B 0)) = _
    rw [hc, inv_mul_cancel₀ hsC]
    change Complex.orthonormalBasisOneI.repr 1 = _
    ext i
    fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply]

set_option maxHeartbeats 900000 in
/-- Systolic normalization presents the lattice by `(1,0)` and `(x,A)` in
the closed reduced shear interval. The polygon spectrum scales by the inverse
of the original systolic length under this normalization. -/
theorem exists_reduced_lattice_basis (basis : LatticeBasis) :
    ∃ (s x A : ℝ) (L : Plane ≃ₗ[ℝ] Plane) (C : LatticeBasis), 0 < s ∧
      latticeSystole basis = ENNReal.ofReal s ∧ x ∈ Icc 0 (1 / 2) ∧ 0 < A ∧ 1 ≤ x ^ 2 + A ^ 2 ∧
      C 0 = WithLp.toLp 2 ![1, 0] ∧ C 1 = WithLp.toLp 2 ![x, A] ∧
      (∀ p : Plane, p ∈ lattice basis ↔ L p ∈ lattice C) ∧
      (∀ p : Plane, ‖L p‖ = s⁻¹ * ‖p‖) ∧
      ∀ n : ℕ, polygonWidth C n = ENNReal.ofReal s⁻¹ * polygonWidth basis n := by
  obtain ⟨s, L, B, hs, hSys, hNorm, hL, hB₀⟩ := exists_systolic_unit_basis basis
  let t := (B 1) 0
  let h := (B 1) 1
  have hh : h ≠ 0 := by
    intro hZero
    have he : B 1 = t • B 0 := by
      rw [hB₀]
      ext i
      fin_cases i
      · simp [t]
      · change h = t * 0
        rw [mul_zero, hZero]
    have he' := congrArg (fun p : Plane => B.repr p 1) he
    simp [map_smul] at he'
  let k : ℤ := -⌊t + 1 / 2⌋
  let x₀ := t + (k : ℝ)
  have hx₀ : |x₀| ≤ 1 / 2 := by
    apply abs_le.mpr
    dsimp [x₀, k]
    rw [Int.cast_neg]
    have hb := Int.floor_le (t + 1 / 2)
    have hb' := Int.lt_floor_add_one (t + 1 / 2)
    exact ⟨by linarith, by linarith⟩
  let x := |x₀|
  let A := |h|
  have hA : 0 < A := abs_pos.mpr hh
  let ε : ℝ := if 0 ≤ x₀ then 1 else -1
  let η : ℝ := if 0 ≤ h then 1 else -1
  have hε : |ε| = 1 := by dsimp [ε]; split <;> norm_num
  have hη : |η| = 1 := by dsimp [η]; split <;> norm_num
  have hX : ε * x₀ = x := by
    by_cases hp : 0 ≤ x₀
    · simp [ε, x, hp, abs_of_nonneg]
    · simp [ε, x, hp, abs_of_nonpos (le_of_not_ge hp)]
  have hY : η * h = A := by
    by_cases hp : 0 ≤ h
    · simp [η, A, hp, abs_of_nonneg]
    · simp [η, A, hp, abs_of_nonpos (le_of_not_ge hp)]
  let R := coordinateSigns ε η hε hη
  let D := B.map R.toLinearEquiv
  let L' := L.trans R.toLinearEquiv
  obtain ⟨C, hC₀, hC₁⟩ := exists_coordinateBasis x A hA.ne'
  have hD₀ : D 0 = WithLp.toLp 2 ![ε, 0] := by
    change R (B 0) = _
    rw [hB₀]
    ext i
    fin_cases i <;> simp [R, coordinateSigns]
  have hD₁ : D 1 = WithLp.toLp 2 ![ε * t, η * h] := rfl
  have hFirst : C 0 = D 0 ∨ C 0 = -D 0 := by
    rw [hC₀, hD₀]
    by_cases hPlus : 0 ≤ x₀
    · left
      rw [show ε = 1 by simp [ε, hPlus]]
    · right
      rw [show ε = -1 by simp [ε, hPlus]]
      ext i
      fin_cases i <;> simp
  have hSecond : C 1 = D 1 + k • D 0 := by
    rw [hC₁, hD₁, hD₀, ← Int.cast_smul_eq_zsmul ℝ]
    ext i
    fin_cases i
    · change x = ε * t + (k : ℝ) * ε
      rw [← hX]
      dsimp [x₀]
      ring
    · change A = η * h + (k : ℝ) * 0
      rw [hY, mul_zero, add_zero]
  have hLat : lattice C = lattice D := lattice_eq_of_signed_shear k hFirst hSecond
  have hL' (p : Plane) : p ∈ lattice basis ↔ L' p ∈ lattice C := by
    rw [hLat]
    exact (hL p).trans (mem_lattice_map_iff B R.toLinearEquiv (L p))
  have hNorm' (p : Plane) : ‖L' p‖ = s⁻¹ * ‖p‖ := by
    change ‖R (L p)‖ = _
    rw [R.norm_map, hNorm]
  have hShortest : 1 ≤ x ^ 2 + A ^ 2 := by
    let q := L'.symm (C 1)
    have hq : L' q = C 1 := L'.apply_symm_apply _
    have hq₀ : q ≠ 0 := by
      intro hZero
      rw [hZero, map_zero] at hq
      exact C.ne_zero 1 hq.symm
    have hqLat : q ∈ lattice basis := (hL' q).mpr (by rw [hq]; exact Submodule.subset_span ⟨1, rfl⟩)
    have hle := latticeSystole_le_norm (z := ⟨q, hqLat⟩) (show (⟨q, hqLat⟩ : lattice basis) ≠ 0 from
      fun he => hq₀ (congrArg Subtype.val he))
    rw [hSys] at hle
    have hsle : s ≤ ‖q‖ := by
      have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      simpa only [ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal (norm_nonneg _)] using hd
    have hLen : 1 ≤ ‖C 1‖ := by
      rw [← hq, hNorm', ← div_eq_inv_mul]
      exact (one_le_div hs).mpr hsle
    have hSq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg (C 1))).mpr hLen
    rw [hC₁, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hSq
    change (1 : ℝ) ^ 2 ≤ (√(‖x‖ ^ 2 + ‖A‖ ^ 2)) ^ 2 at hSq
    rw [Real.sq_sqrt (by positivity), Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, one_pow] at hSq
    simpa only [x, sq_abs] using hSq
  exact ⟨s, x, A, L', C, hs, hSys, ⟨abs_nonneg _, hx₀⟩, hA, hShortest, hC₀, hC₁, hL', hNorm',
    polygonWidth_eq_scaled_of_similarity L' hL' (inv_pos.mpr hs) hNorm'⟩

end MinMax.FlatTorus
