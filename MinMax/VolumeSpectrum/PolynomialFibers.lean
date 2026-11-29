import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.Tactic.Ring

/-!
# Simple roots after specializing a bivariate polynomial

Over the rational function field in the first variable, replace the
polynomial in the second variable by its radical. Clearing denominators
in the divisibility and Bézout identities gives a polynomial with the
same fiberwise zero sets and only simple roots outside finitely many
first coordinates.
-/

namespace MinMax

open Polynomial Set
open scoped Polynomial

private noncomputable def coefficientEmbedding : ℝ[X] →+* RatFunc ℝ :=
  algebraMap (ℝ[X]) (RatFunc ℝ)

private theorem coefficientEmbedding_injective : Function.Injective coefficientEmbedding :=
  IsFractionRing.injective _ _

private theorem exists_clearPolynomial_denominator (F : (RatFunc ℝ)[X]) :
    ∃ (d : ℝ[X]) (P : (ℝ[X])[X]), d ≠ 0 ∧
      P.map coefficientEmbedding = C (coefficientEmbedding d) * F := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG =>
    obtain ⟨a, P, ha, hP⟩ := hF
    obtain ⟨b, Q, hb, hQ⟩ := hG
    refine ⟨a * b, C b * P + C a * Q, mul_ne_zero ha hb, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hP, hQ, map_mul]
    ring
  | monomial k z =>
    refine ⟨RatFunc.denom z, monomial k (RatFunc.num z), RatFunc.denom_ne_zero z, ?_⟩
    rw [Polynomial.map_monomial, C_mul_monomial]
    have hden := coefficientEmbedding_injective.ne (RatFunc.denom_ne_zero z)
    have hden' : coefficientEmbedding (RatFunc.denom z) ≠ 0 := by simpa only [map_zero] using hden
    have h : coefficientEmbedding (RatFunc.num z) / coefficientEmbedding (RatFunc.denom z) = z :=
      RatFunc.num_div_denom z
    rw [mul_comm, ← (div_eq_iff hden').mp h]

set_option maxHeartbeats 900000 in
/-- Specializing a nonzero bivariate polynomial in the first coordinate,
outside a finite exceptional set, preserves its roots after removing
multiplicities in the second coordinate. -/
theorem exists_polynomial_simpleFiberRoots (P : (ℝ[X])[X]) (hP : P ≠ 0) :
    ∃ (Q : (ℝ[X])[X]) (bad : Set ℝ), bad.Finite ∧
      ∀ x ∉ bad, ∀ y : ℝ,
        ((P.map (evalRingHom x)).eval y = 0 ↔ (Q.map (evalRingHom x)).eval y = 0) ∧
        ((Q.map (evalRingHom x)).eval y = 0 → (Q.map (evalRingHom x)).derivative.eval y ≠ 0) := by
  classical
  have hJ : Function.Injective (Polynomial.map coefficientEmbedding) :=
    Polynomial.map_injective coefficientEmbedding coefficientEmbedding_injective
  let F := P.map coefficientEmbedding
  have hF : F ≠ 0 := fun h => hP (hJ (by simpa only [Polynomial.map_zero] using h))
  let R := UniqueFactorizationMonoid.radical F
  obtain ⟨A, hA⟩ : R ∣ F := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨k, hk⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hF
  obtain ⟨B, hB⟩ : F ∣ R ^ (k + 1) := by
    rw [pow_succ]
    exact hk.trans (dvd_mul_right _ _)
  obtain ⟨d, Q, hd, hQ⟩ := exists_clearPolynomial_denominator R
  obtain ⟨a, A₀, ha, hA₀⟩ := exists_clearPolynomial_denominator A
  obtain ⟨b, B₀, hb, hB₀⟩ := exists_clearPolynomial_denominator B
  have hqa : Q * A₀ = C (d * a) * P := by
    apply hJ
    simp only [Polynomial.map_mul, Polynomial.map_C, hQ, hA₀, map_mul]
    change _ = _ * F
    rw [hA]
    ring
  have hqb : C b * Q ^ (k + 1) = C (d ^ (k + 1)) * P * B₀ := by
    apply hJ
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hQ, hB₀, map_pow]
    change _ = _ * F * _
    rw [mul_pow, hB]
    ring
  have hsep : (Q.map coefficientEmbedding).Separable := by
    rw [hQ, mul_comm]
    apply (PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical).mul_unit
    apply isUnit_C.mpr
    exact isUnit_iff_ne_zero.mpr (fun h => hd (coefficientEmbedding_injective
      (by simpa only [map_zero] using h)))
  obtain ⟨U, V, hbez⟩ := hsep
  obtain ⟨u, U₀, hu, hU₀⟩ := exists_clearPolynomial_denominator U
  obtain ⟨v, V₀, hv, hV₀⟩ := exists_clearPolynomial_denominator V
  have hqbez : C v * U₀ * Q + C u * V₀ * Q.derivative = C (u * v) := by
    apply hJ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, hU₀, hV₀, map_mul]
    calc
      _ = (C (coefficientEmbedding u) * C (coefficientEmbedding v)) *
          (U * Q.map coefficientEmbedding + V * (Q.map coefficientEmbedding).derivative) := by ring
      _ = _ := by rw [hbez, mul_one]
  let D := d * (a * (b * (u * v)))
  have hD : D ≠ 0 := mul_ne_zero hd (mul_ne_zero ha (mul_ne_zero hb (mul_ne_zero hu hv)))
  refine ⟨Q, {x | D.eval x = 0}, finite_setOfPred_isRoot hD, ?_⟩
  intro x hx y
  change D.eval x ≠ 0 at hx
  simp only [D, eval_mul, mul_ne_zero_iff] at hx
  obtain ⟨hdx, hax, hbx, hux, hvx⟩ := hx
  let ev := evalRingHom y |>.comp (Polynomial.mapRingHom (evalRingHom x))
  have ha' := congrArg ev hqa
  have hb' := congrArg ev hqb
  have hc' := congrArg ev hqbez
  simp only [ev, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, ← Polynomial.derivative_map,
    eval_add, eval_mul, eval_pow, eval_C, coe_evalRingHom] at ha' hb' hc'
  constructor
  · constructor
    · intro hz
      rw [hz, mul_zero, zero_mul] at hb'
      exact (pow_eq_zero_iff (Nat.succ_ne_zero k)).mp ((mul_eq_zero.mp hb').resolve_left hbx)
    · intro hz
      rw [hz, zero_mul] at ha'
      exact (mul_eq_zero.mp ha'.symm).resolve_left (mul_ne_zero hdx hax)
  · intro hz hz'
    rw [hz, hz', mul_zero, mul_zero, add_zero] at hc'
    exact (mul_ne_zero hux hvx) hc'.symm

/-- All occurrences of an exceptional first-coordinate fiber divide out.
Specialization of the remaining factor at that coordinate is nonzero. -/
theorem exists_polynomial_remove_fiber_factor (P : (ℝ[X])[X]) (hP : P ≠ 0) (x : ℝ) :
    ∃ (m : ℕ) (Q : (ℝ[X])[X]), P = C ((X : ℝ[X]) - C x) ^ m * Q ∧
      Q.map (evalRingHom x) ≠ 0 := by
  suffices h : ∀ (d : ℕ) (P : (ℝ[X])[X]), P.leadingCoeff.natDegree = d → P ≠ 0 →
      ∃ (m : ℕ) (Q : (ℝ[X])[X]), P = C ((X : ℝ[X]) - C x) ^ m * Q ∧
        Q.map (evalRingHom x) ≠ 0 from h _ P rfl hP
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P hd hP
    by_cases hPx : P.map (evalRingHom x) = 0
    · have hdvd : C ((X : ℝ[X]) - C x) ∣ P := by
        rw [C_dvd_iff_dvd_coeff]
        intro i
        apply dvd_iff_isRoot.mpr
        change (P.coeff i).eval x = 0
        have h := congrArg (fun q : ℝ[X] => q.coeff i) hPx
        simpa only [coeff_map, coeff_zero, coe_evalRingHom] using h
      obtain ⟨Q, rfl⟩ := hdvd
      have hQ : Q ≠ 0 := by
        intro h
        simp [h] at hP
      have hlt : Q.leadingCoeff.natDegree < d := by
        rw [leadingCoeff_mul, leadingCoeff_C,
          natDegree_mul (X_sub_C_ne_zero x) (leadingCoeff_ne_zero.mpr hQ), natDegree_X_sub_C] at hd
        omega
      obtain ⟨m, R, hm, hR⟩ := ih _ hlt Q rfl hQ
      refine ⟨m + 1, R, ?_, hR⟩
      rw [hm, pow_succ', mul_assoc]
    · exact ⟨0, P, by simp, hPx⟩

end MinMax
