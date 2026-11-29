import MinMax.FlatTorus.ReflectionOrbitGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Angular sectors of planar stabilizer quotients

On a circle of positive radius, rotation orbits have angular period
`2π / m`. A reflection further identifies an angle with its negative,
leaving a closed angular sector of width `π / m`.
-/

namespace MinMax.FlatTorus

open Complex Function Set
open scoped ComplexConjugate

theorem circleMap_pow_eq_iff_angular_period {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ≠ 0)
    (θ φ : ℝ) :
    circleMap 0 r θ ^ n = circleMap 0 r φ ^ n ↔ ∃ k : ℤ, θ = φ + k * (2 * Real.pi / n) := by
  rw [circleMap_zero_pow, circleMap_zero_pow, circleMap_eq_circleMap_iff 0 (pow_ne_zero _ hr)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply exists_congr
  intro k
  rw [show (k : ℂ) * (2 * Real.pi * I) = (k * 2 * Real.pi) * I by ring,
    ← add_mul, mul_left_inj' I_ne_zero]
  norm_cast
  constructor <;> intro h
  · field_simp
    push_cast at h
    linarith
  · field_simp at h
    push_cast
    linarith

theorem circleMap_fold_pow_eq_iff_angular_period {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ≠ 0)
    (θ φ : ℝ) :
    complexFold (circleMap 0 r θ ^ n) = complexFold (circleMap 0 r φ ^ n) ↔
      (∃ k : ℤ, θ = φ + k * (2 * Real.pi / n)) ∨ (∃ k : ℤ, θ = -φ + k * (2 * Real.pi / n)) := by
  rw [complexFold_eq_iff, map_pow, conj_circleMap_zero,
    circleMap_pow_eq_iff_angular_period hn hr, circleMap_pow_eq_iff_angular_period hn hr]

/-- A rotation orbit on a positive-radius circle has a unique angle
in the half-open sector of width `2π / n`. -/
theorem existsUnique_rotationSector_angle {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    ∃! φ : ℝ, φ ∈ Ico 0 (2 * Real.pi / n) ∧ circleMap 0 r θ ^ n = circleMap 0 r φ ^ n := by
  let p : ℝ := 2 * Real.pi / n
  have hp : 0 < p := div_pos Real.two_pi_pos (by exact_mod_cast hn)
  have h (φ : ℝ) : (φ ∈ Ico 0 p ∧ circleMap 0 r θ ^ n = circleMap 0 r φ ^ n) ↔
      toIcoMod hp 0 θ = φ := by
    rw [circleMap_pow_eq_iff_angular_period hn hr, toIcoMod_eq_iff hp]
    simp only [zero_add, zsmul_eq_mul, p]
  exact ⟨toIcoMod hp 0 θ, (h _).mpr rfl, fun φ hφ => ((h φ).mp hφ).symm⟩

/-- A dihedral orbit on a positive-radius circle has a unique angle
in the closed sector between its two mirror rays. -/
theorem existsUnique_reflectionSector_angle {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    ∃! φ : ℝ, φ ∈ Icc 0 (Real.pi / n) ∧
      complexFold (circleMap 0 r θ ^ n) = complexFold (circleMap 0 r φ ^ n) := by
  let p : ℝ := 2 * Real.pi / n
  have hp : 0 < p := div_pos Real.two_pi_pos (by exact_mod_cast hn)
  have hp₂ : p / 2 = Real.pi / n := by dsimp [p]; ring
  rw [← hp₂]
  simp only [circleMap_fold_pow_eq_iff_angular_period hn hr]
  change ∃! φ : ℝ, φ ∈ Icc 0 (p / 2) ∧
    ((∃ k : ℤ, θ = φ + k * p) ∨ (∃ k : ℤ, θ = -φ + k * p))
  have hex : ∃ φ : ℝ, φ ∈ Icc 0 (p / 2) ∧
      ((∃ k : ℤ, θ = φ + k * p) ∨ (∃ k : ℤ, θ = -φ + k * p)) := by
    let a := toIcoMod hp 0 θ
    obtain ⟨ha, k, hk⟩ := (toIcoMod_eq_iff hp).mp (show toIcoMod hp 0 θ = a from rfl)
    have ha' : a ∈ Ico 0 p := by simpa only [zero_add] using ha
    rw [zsmul_eq_mul] at hk
    by_cases h : a ≤ p / 2
    · exact ⟨a, ⟨ha'.1, h⟩, Or.inl ⟨k, hk⟩⟩
    · refine ⟨p - a, ⟨by linarith [ha'.2], by linarith⟩, Or.inr ⟨k + 1, ?_⟩⟩
      rw [hk, Int.cast_add, Int.cast_one]
      ring
  obtain ⟨a, ha, hθa⟩ := hex
  refine ⟨a, ⟨ha, hθa⟩, fun b ⟨hb, hθb⟩ => ?_⟩
  have hsame (k : ℤ) (he : a = b + k * p) : b = a := by
    have ha' : a ∈ Ico 0 p := ⟨ha.1, by linarith [ha.2]⟩
    have hb' : b ∈ Ico 0 p := ⟨hb.1, by linarith [hb.2]⟩
    have hmodA : toIcoMod hp 0 a = a := (toIcoMod_eq_self hp).mpr (by simpa only [zero_add] using ha')
    have hmodB : toIcoMod hp 0 a = b := (toIcoMod_eq_iff hp).mpr
      ⟨by simpa only [zero_add] using hb', k, by simpa only [zsmul_eq_mul] using he⟩
    exact hmodB.symm.trans hmodA
  have hopp (k : ℤ) (he : a + b = k * p) : b = a := by
    have hk₀ : (0 : ℝ) ≤ k := by
      apply nonneg_of_mul_nonneg_left _ hp
      rw [← he]
      exact add_nonneg ha.1 hb.1
    have hk₁ : (k : ℝ) ≤ 1 := by
      apply le_of_mul_le_mul_right _ hp
      rw [← he, one_mul]
      linarith [ha.2, hb.2]
    have hi₀ : 0 ≤ k := by exact_mod_cast hk₀
    have hi₁ : k ≤ 1 := by exact_mod_cast hk₁
    have hi : k = 0 ∨ k = 1 := by omega
    rcases hi with rfl | rfl <;> norm_num at he <;> linarith [ha.1, ha.2, hb.1, hb.2]
  rcases hθa with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases hθb with ⟨j, hj⟩ | ⟨j, hj⟩
  · apply hsame (j - k)
    push_cast
    nlinarith
  · apply hopp (j - k)
    push_cast
    nlinarith
  · apply hopp (k - j)
    push_cast
    nlinarith
  · apply hsame (k - j)
    push_cast
    nlinarith

/-- A nonzero vector has a unique angular representative modulo a finite
faithful rotation group, in the sector of width `2π / m`. -/
theorem existsUnique_linearRotationSector_representative {H : Type*} [Group H] [Finite H]
    (L : H →* (Plane ≃ₗᵢ[ℝ] Plane)) (hinj : Injective L)
    (hpos : ∀ g, 0 < LinearMap.det (L g).toLinearMap)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (u : Plane) (hu : u ≠ 0) :
    ∃! φ : ℝ, φ ∈ Ico 0 (2 * Real.pi / Nat.card H) ∧
      ∃ g : H, L g (c.symm (circleMap 0 ‖u‖ φ)) = u := by
  have hu' : circleMap 0 ‖u‖ (arg (c u)) = c u := by
    rw [circleMap_zero, ← c.norm_map]
    exact norm_mul_exp_arg_mul_I _
  simpa only [linearRotationOrbit_iff_complexPow_eq L hinj hpos c, c.apply_symm_apply, hu'] using
    existsUnique_rotationSector_angle (n := Nat.card H) (r := ‖u‖) Nat.card_pos
      (norm_ne_zero_iff.mpr hu) (arg (c u))

/-- In fixed reflection coordinates, each nonzero vector has a unique
angular representative in the closed sector of width `π / m`, where `m`
is the order of the rotation subgroup. -/
theorem existsUnique_linearReflectionSector_representative (P : Subgroup (Plane ≃ₗᵢ[ℝ] Plane))
    [Finite P] (S : P) (hS : LinearMap.det S.val.toLinearMap < 0) :
    ∃ c : Plane ≃ₗᵢ[ℝ] ℂ, ∀ u : Plane, u ≠ 0 →
      ∃! φ : ℝ, φ ∈ Icc 0 (Real.pi / Nat.card (rotationSubgroup P)) ∧
        ∃ g : P, g.val (c.symm (circleMap 0 ‖u‖ φ)) = u := by
  obtain ⟨c, hc⟩ := exists_linearOrbit_iff_fold_complexPow_eq P S hS
  let K := rotationSubgroup P
  have hKP : K ≤ P := fun _ he => (mem_rotationSubgroup_iff.mp he).1
  let _ : Finite K := Finite.of_injective (Subgroup.inclusion hKP) (Subgroup.inclusion_injective hKP)
  refine ⟨c, fun u hu => ?_⟩
  have hu' : circleMap 0 ‖u‖ (arg (c u)) = c u := by
    rw [circleMap_zero, ← c.norm_map]
    exact norm_mul_exp_arg_mul_I _
  simpa only [hc, c.apply_symm_apply, hu'] using
    existsUnique_reflectionSector_angle (n := Nat.card K) (r := ‖u‖) Nat.card_pos
      (norm_ne_zero_iff.mpr hu) (arg (c u))

end MinMax.FlatTorus
