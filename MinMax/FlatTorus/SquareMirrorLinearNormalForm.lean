import MinMax.FlatTorus.ReflectionOrbitGeometry
import MinMax.FlatTorus.SquareRotationLattice

/-!
# Linear reflection normal forms in a square lattice
-/

namespace MinMax.FlatTorus

open scoped ComplexConjugate

/-- In fixed complex coordinates a reversing isometry multiplies
complex conjugation by a unit complex number. -/
theorem complexCoordinates_apply_reversing (c : Plane ≃ₗᵢ[ℝ] ℂ)
    (S : Plane ≃ₗᵢ[ℝ] Plane) (hS : LinearMap.det S.toLinearMap < 0) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ p, c (S p) = a * conj (c p) := by
  let J := (c.trans Complex.conjLIE).trans c.symm
  have hJ (u : Plane) : c (J u) = conj (c u) := c.apply_symm_apply _
  have hJJ (u : Plane) : J (J u) = u := by
    apply c.injective
    rw [hJ, hJ, Complex.conj_conj]
  have hDet : LinearMap.det J.toLinearMap = -1 := by
    change LinearMap.det (c.symm.toLinearMap ∘ₗ Complex.conjLIE.toLinearMap ∘ₗ c.toLinearMap) = -1
    exact (LinearMap.det_conj Complex.conjLIE.toLinearMap c.symm.toLinearEquiv).trans Complex.det_conjLIE
  let R := S * J
  have hR : 0 < LinearMap.det R.toLinearMap := by
    change 0 < LinearMap.det (S.toLinearMap * J.toLinearMap)
    rw [map_mul, hDet]
    linarith
  let a := c (R (c.symm 1))
  refine ⟨a, ?_, ?_⟩
  · rw [show a = c (R (c.symm 1)) from rfl, c.norm_map, R.norm_map, c.symm.norm_map, norm_one]
  · intro p
    have h := complexCoordinates_apply_rotation c R hR (J p)
    change c (S (J (J p))) = a * c (J p) at h
    rwa [hJJ, hJ] at h

private theorem square_integer_norm_one (m n : ℤ) (h : m ^ 2 + n ^ 2 = 1) :
    (m = 1 ∧ n = 0) ∨ (m = -1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨ (m = 0 ∧ n = -1) := by
  have hBounds (a : ℤ) (ha : a ^ 2 ≤ 1) : -1 ≤ a ∧ a ≤ 1 := by
    constructor
    · by_contra! h
      have h₂ : (2 : ℤ) ≤ -a := by omega
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) h₂ 2
      nlinarith only [ha, hsq]
    · by_contra! h
      have h₂ : (2 : ℤ) ≤ a := by omega
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) h₂ 2
      nlinarith only [ha, hsq]
  obtain ⟨hm₀, hm₁⟩ := hBounds m (by nlinarith only [h, sq_nonneg n])
  obtain ⟨hn₀, hn₁⟩ := hBounds n (by nlinarith only [h, sq_nonneg m])
  interval_cases m <;> interval_cases n <;> norm_num at *

/-- A reversing isometry preserving the square lattice becomes conjugation
after composing it with a suitable quarter-turn power. -/
theorem exists_quarterTurn_pow_mul_eq_conj_in_squareCoordinates (basis : LatticeBasis)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) {a : ℝ} (ha : 0 < a)
    (hLat : ∀ p : Plane, p ∈ lattice basis ↔ ∃ m n : ℤ, (c p).re = (m : ℝ) * a ∧ (c p).im = (n : ℝ) * a)
    (R S : Plane ≃ₗᵢ[ℝ] Plane) (hR : ∀ p, c (R p) = Complex.I * c p)
    (hDet : LinearMap.det S.toLinearMap < 0)
    (hS : ∀ z : lattice basis, S (z : Plane) ∈ lattice basis) :
    ∃ j : Fin 4, ∀ p, c ((R ^ (j : ℕ) * S) p) = conj (c p) := by
  obtain ⟨ζ, hζ, hζS⟩ := complexCoordinates_apply_reversing c S hDet
  let z := c.symm (a : ℂ)
  have hz : z ∈ lattice basis := (hLat z).mpr ⟨1, 0, by simp [z], by simp [z]⟩
  have hSz : S z ∈ lattice basis := hS ⟨z, hz⟩
  obtain ⟨m, n, hm, hn⟩ := (hLat (S z)).mp hSz
  have hZ : c (S z) = ζ * (a : ℂ) := by rw [hζS, show c z = (a : ℂ) from c.apply_symm_apply _, Complex.conj_ofReal]
  have hRe : ζ.re = m := by
    rw [hZ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hm
    exact mul_right_cancel₀ ha.ne' hm
  have hIm : ζ.im = n := by
    rw [hZ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hn
    exact mul_right_cancel₀ ha.ne' hn
  have hInt : m ^ 2 + n ^ 2 = 1 := by
    have h := Complex.sq_norm ζ
    rw [hζ, one_pow, Complex.normSq_apply, hRe, hIm] at h
    exact_mod_cast (show (m : ℝ) ^ 2 + (n : ℝ) ^ 2 = 1 by nlinarith only [h])
  have hRoot : ∃ j : Fin 4, Complex.I ^ (j : ℕ) * ζ = 1 := by
    rcases square_integer_norm_one m n hInt with
      (⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩)
    · have h : ζ = 1 := Complex.ext (by simpa [hm] using hRe) (by simpa [hn] using hIm)
      exact ⟨0, by simp [h]⟩
    · have h : ζ = -1 := Complex.ext (by simpa [hm] using hRe) (by simpa [hn] using hIm)
      exact ⟨2, by change Complex.I ^ 2 * ζ = 1; rw [Complex.I_sq, h]; norm_num⟩
    · have h : ζ = Complex.I := Complex.ext (by simpa [hm] using hRe) (by simpa [hn] using hIm)
      exact ⟨3, by change Complex.I ^ 3 * ζ = 1; rw [h, ← pow_succ, Complex.I_pow_four]⟩
    · have h : ζ = -Complex.I := Complex.ext (by simpa [hm] using hRe) (by simpa [hn] using hIm)
      exact ⟨1, by change Complex.I ^ 1 * ζ = 1; rw [pow_one, h, mul_neg, ← pow_two, Complex.I_sq, neg_neg]⟩
  obtain ⟨j, hj⟩ := hRoot
  have hPow (i : ℕ) (p : Plane) : c ((R ^ i) p) = Complex.I ^ i * c p := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ']
      change c (R ((R ^ i) p)) = (Complex.I * Complex.I ^ i) * c p
      rw [hR, ih, mul_assoc]
  refine ⟨j, fun p => ?_⟩
  change c ((R ^ (j : ℕ)) (S p)) = _
  rw [hPow, hζS, ← mul_assoc, hj, one_mul]

end MinMax.FlatTorus
