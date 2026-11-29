import MinMax.FlatTorus.ReflectionFixedLoci
import MinMax.FlatTorus.Systole

/-!
# A quarter-turn invariant lattice is square

Take a shortest nonzero lattice vector and its quarter-turn. Rounding
in these orthogonal directions leaves a vector shorter than the systole.
-/

namespace MinMax.FlatTorus

open Function Set
open scoped ComplexConjugate ENNReal

private noncomputable def complexMulUnit (a : ℂ) (ha : ‖a‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := (Units.mk0 a (by intro h; simp [h] at ha)).mulLeftLinearEquiv ℝ ℂ
  norm_map' z := by change ‖a * z‖ = ‖z‖; rw [norm_mul, ha, one_mul]

/-- Choose complex isometric coordinates mapping a nonzero vector to its
positive Euclidean length on the real axis. -/
theorem exists_complexCoordinates_on_real_axis (p : Plane) (hp : p ≠ 0) :
    ∃ c : Plane ≃ₗᵢ[ℝ] ℂ, c p = (‖p‖ : ℂ) := by
  let z := planeComplex p
  let a := ‖p‖
  have ha : 0 < a := norm_pos_iff.mpr hp
  have hz : ‖z‖ = a := planeComplex.norm_map p
  have hNorm : ‖conj z / (a : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_conj, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.le, div_self ha.ne']
  refine ⟨planeComplex.trans (complexMulUnit _ hNorm), ?_⟩
  change (conj z / (a : ℂ)) * z = (a : ℂ)
  rw [div_mul_eq_mul_div]
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  apply (div_eq_iff_mul_eq haC).mpr
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hz, Complex.ofReal_pow, pow_two]

private theorem square_eq_neg_one_of_fourth_eq_one {z : ℂ} (hz : z ^ 4 = 1) (hn : z ^ 2 ≠ 1) : z ^ 2 = -1 := by
  have h : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by
    calc
      _ = z ^ 4 - 1 := by ring
      _ = 0 := by rw [hz, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · exact (hn (sub_eq_zero.mp h)).elim
  · exact eq_neg_of_add_eq_zero_left h

set_option maxHeartbeats 750000 in
/-- In complex coordinates an orientation-preserving order-four
isometry multiplies by one of the two unit imaginary numbers. -/
theorem complexCoordinates_quarterTurn (c : Plane ≃ₗᵢ[ℝ] ℂ) (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hdet : 0 < LinearMap.det L.toLinearMap) (hord : orderOf L = 4) :
    (∀ p, c (L p) = Complex.I * c p) ∨ (∀ p, c (L p) = -Complex.I * c p) := by
  let z := c (L (c.symm 1))
  have hAct (p : Plane) : c (L p) = z * c p := complexCoordinates_apply_rotation c L hdet p
  have hPow (n : ℕ) (p : Plane) : c ((L ^ n) p) = z ^ n * c p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change c (L ((L ^ n) p)) = (z * z ^ n) * c p
      rw [hAct, ih, mul_assoc]
  have hL4 : L ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hord])
  have h4 : z ^ 4 = 1 := by
    have h := hPow 4 (c.symm 1)
    rw [hL4] at h
    change c (c.symm 1) = z ^ 4 * c (c.symm 1) at h
    simpa only [LinearIsometryEquiv.apply_symm_apply, mul_one] using h.symm
  have h2 : z ^ 2 ≠ 1 := by
    intro h
    have he : L ^ 2 = 1 := by
      apply LinearIsometryEquiv.ext
      intro p
      apply c.injective
      change c ((L ^ 2) p) = c p
      rw [hPow, h, one_mul]
    have hh := orderOf_dvd_iff_pow_eq_one.mpr he
    rw [hord] at hh
    norm_num at hh
  have hz := square_eq_neg_one_of_fourth_eq_one h4 h2
  have h : (z - Complex.I) * (z + Complex.I) = 0 := by
    calc
      _ = z ^ 2 - Complex.I ^ 2 := by ring
      _ = 0 := by rw [hz, Complex.I_sq, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl fun p => (hAct p).trans (by rw [sub_eq_zero.mp h])
  · exact Or.inr fun p => (hAct p).trans (by rw [eq_neg_of_add_eq_zero_left h])

set_option maxHeartbeats 1200000 in
/-- A lattice preserved by a quarter-turn has square period coordinates.
Rounding coefficients in the shortest-vector directions leaves a vector
whose norm is strictly smaller than the lattice systole. -/
theorem exists_squareRotationLatticeCoordinates (basis : LatticeBasis) (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hLat : ∀ z : lattice basis, L (z : Plane) ∈ lattice basis) (hDet : 0 < LinearMap.det L.toLinearMap)
    (hOrder : orderOf L = 4) :
    ∃ (c : Plane ≃ₗᵢ[ℝ] ℂ) (a : ℝ), 0 < a ∧
      ((∀ p, c (L p) = Complex.I * c p) ∨ (∀ p, c (L p) = -Complex.I * c p)) ∧
      ∀ p : Plane, p ∈ lattice basis ↔ ∃ m n : ℤ, (c p).re = (m : ℝ) * a ∧ (c p).im = (n : ℝ) * a := by
  obtain ⟨w, hw, hSystole⟩ := exists_latticeSystole_eq basis
  have hw' : (w : Plane) ≠ 0 := fun h => hw (Subtype.ext h)
  obtain ⟨c, hc⟩ := exists_complexCoordinates_on_real_axis (w : Plane) hw'
  let a := ‖(w : Plane)‖
  have ha : 0 < a := norm_pos_iff.mpr hw'
  let u := complexAxis c 1
  let v := complexAxis c Complex.I
  have hu : u a = (w : Plane) := by
    apply c.injective
    rw [show c (u a) = a • (1 : ℂ) from complexAxis_coordinates c 1 a, hc, Complex.real_smul, mul_one]
  have hvC : c (v a) = (a : ℂ) * Complex.I := by
    rw [show c (v a) = a • Complex.I from complexAxis_coordinates c Complex.I a, Complex.real_smul]
  have hRotation := complexCoordinates_quarterTurn c L hDet hOrder
  have hv : v a ∈ lattice basis := by
    rcases hRotation with h | h
    · have he : v a = L (w : Plane) := by
        apply c.injective
        rw [hvC, h, hc, mul_comm]
      exact he.symm ▸ hLat w
    · have he : v a = -L (w : Plane) := by
        apply c.injective
        rw [hvC, map_neg, h, hc, neg_mul, neg_neg, mul_comm]
      exact he.symm ▸ (lattice basis).neg_mem (hLat w)
  have hU (m : ℤ) : u ((m : ℝ) * a) ∈ lattice basis := by
    rw [← smul_eq_mul, map_smul, Int.cast_smul_eq_zsmul ℝ, hu]
    exact (lattice basis).toAddSubgroup.zsmul_mem w.property m
  have hV (n : ℤ) : v ((n : ℝ) * a) ∈ lattice basis := by
    rw [← smul_eq_mul, map_smul, Int.cast_smul_eq_zsmul ℝ]
    exact (lattice basis).toAddSubgroup.zsmul_mem hv n
  have hUV (r s : ℝ) : c (u r + v s) = (r : ℂ) + (s : ℂ) * Complex.I := by
    rw [map_add, show c (u r) = r • (1 : ℂ) from complexAxis_coordinates c 1 r,
      show c (v s) = s • Complex.I from complexAxis_coordinates c Complex.I s]
    simp only [Complex.real_smul, mul_one]
  refine ⟨c, a, ha, hRotation, fun p => ?_⟩
  constructor
  · intro hp
    let r := (c p).re / a
    let s := (c p).im / a
    let m : ℤ := round r
    let n : ℤ := round s
    let z := p - (u ((m : ℝ) * a) + v ((n : ℝ) * a))
    have hzL : z ∈ lattice basis := (lattice basis).sub_mem hp ((lattice basis).add_mem (hU m) (hV n))
    have hRe : (c z).re = (r - (m : ℝ)) * a := by
      change (c (p - (u ((m : ℝ) * a) + v ((n : ℝ) * a)))).re = _
      rw [map_sub, hUV, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
      rw [neg_zero, add_zero, show (c p).re = r * a from (div_mul_cancel₀ _ ha.ne').symm]
      ring
    have hIm : (c z).im = (s - (n : ℝ)) * a := by
      change (c (p - (u ((m : ℝ) * a) + v ((n : ℝ) * a)))).im = _
      rw [map_sub, hUV, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re]
      rw [zero_add, show (c p).im = s * a from (div_mul_cancel₀ _ ha.ne').symm]
      ring
    have hBound (t : ℝ) : |(t - (round t : ℝ)) * a| ≤ a / 2 := by
      rw [abs_mul, abs_of_nonneg ha.le]
      exact (mul_le_mul_of_nonneg_right (abs_sub_round t) ha.le).trans_eq (by ring)
    have h₁ : |(c z).re| ≤ a / 2 := by rw [hRe]; exact hBound r
    have h₂ : |(c z).im| ≤ a / 2 := by rw [hIm]; exact hBound s
    have h₁' := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    have h₂' := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at h₁' h₂'
    have hNorm : ‖z‖ ^ 2 - (c z).re ^ 2 = (c z).im ^ 2 := by
      rw [← c.norm_map z, Complex.sq_norm_sub_sq_re]
    have hZero : z = 0 := by
      by_contra hz
      let z' : lattice basis := ⟨z, hzL⟩
      have hne : z' ≠ 0 := fun h => hz (congrArg Subtype.val h)
      have hmin := latticeSystole_le_norm hne
      rw [hSystole, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hmin
      have hSq : a ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ ha.le hmin 2
      nlinarith only [hSq, hNorm, h₁', h₂', sq_pos_of_pos ha]
    have hEq : p = u ((m : ℝ) * a) + v ((n : ℝ) * a) := sub_eq_zero.mp hZero
    refine ⟨m, n, ?_, ?_⟩
    · rw [hEq, hUV]; simp [Complex.add_re]
    · rw [hEq, hUV]; simp [Complex.add_im]
  · rintro ⟨m, n, hm, hn⟩
    rw [← complexAxis_add_coordinates c p, hm, hn]
    exact (lattice basis).add_mem (hU m) (hV n)

end MinMax.FlatTorus
