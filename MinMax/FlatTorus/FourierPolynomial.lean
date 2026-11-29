import MinMax.FlatTorus.NodalSets
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Algebraic equations for the Fourier nodal sets

In the two lattice circle coordinates a Fourier polynomial is a Laurent
polynomial in the circle characters. Multiplying by a monomial that is
nowhere zero on the product of circles gives an ordinary polynomial with
the same nodal set.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

/-- Stereographic coordinates on the unit circle with the point `-1` removed. -/
noncomputable def rationalCirclePoint (a : ℝ) : ℂ :=
  (1 + (a : ℂ) * Complex.I) / (1 - (a : ℂ) * Complex.I)

theorem rationalCircleDenominator_ne_zero (a : ℝ) : (1 - (a : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [Complex.sub_re, Complex.mul_re] at hre

theorem norm_rationalCirclePoint (a : ℝ) : ‖rationalCirclePoint a‖ = 1 := by
  have hsq : Complex.normSq (1 + (a : ℂ) * Complex.I) =
      Complex.normSq (1 - (a : ℂ) * Complex.I) := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
  have hn : Complex.normSq (1 - (a : ℂ) * Complex.I) ≠ 0 := by
    simpa only [ne_eq, Complex.normSq_eq_zero] using rationalCircleDenominator_ne_zero a
  rw [rationalCirclePoint, Complex.norm_def, Complex.normSq_div, hsq, div_self hn, Real.sqrt_one]

theorem rationalCirclePoint_ne_neg_one (a : ℝ) : rationalCirclePoint a ≠ -1 := by
  intro h
  have hm := (div_eq_iff (rationalCircleDenominator_ne_zero a)).mp h
  have hre := congrArg Complex.re hm
  norm_num [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.neg_re] at hre

/-- Every unit circle point outside the omitted point has a real stereographic
coordinate. -/
theorem exists_rationalCirclePoint {z : ℂ} (hz : ‖z‖ = 1) (hneg : z ≠ -1) :
    ∃ a : ℝ, rationalCirclePoint a = z := by
  have hsq : 1 - z.re ^ 2 = z.im ^ 2 := by simpa only [hz, one_pow] using Complex.sq_norm_sub_sq_re z
  have hden : 1 + z.re ≠ 0 := by
    intro h
    have hre : z.re = -1 := by linarith
    rw [hre] at hsq
    have him : z.im = 0 := by nlinarith
    apply hneg
    exact Complex.ext (by simpa using hre) (by simpa using him)
  let a : ℝ := z.im / (1 + z.re)
  refine ⟨a, ?_⟩
  rw [rationalCirclePoint, div_eq_iff (rationalCircleDenominator_ne_zero _)]
  have hreal : a * z.im = 1 - z.re := by
    dsimp [a]
    field_simp
    nlinarith
  have himag : a * (1 + z.re) = z.im := div_mul_cancel₀ z.im hden
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
  · nlinarith only [hreal]
  · nlinarith only [himag]

private theorem exists_polynomial_rationalCircle_composition (F : MvPolynomial (Fin 2) ℂ) :
    ∃ H : MvPolynomial (Fin 2) ℂ, ∀ a : Fin 2 → ℝ,
      MvPolynomial.eval (fun i => (a i : ℂ)) H =
        (∏ i, (1 - (a i : ℂ) * Complex.I) ^ F.degreeOf i) *
          MvPolynomial.eval (fun i => rationalCirclePoint (a i)) F := by
  classical
  let N (i : Fin 2) : MvPolynomial (Fin 2) ℂ := 1 + MvPolynomial.X i * MvPolynomial.C Complex.I
  let D (i : Fin 2) : MvPolynomial (Fin 2) ℂ := 1 - MvPolynomial.X i * MvPolynomial.C Complex.I
  let H : MvPolynomial (Fin 2) ℂ :=
    ∑ m ∈ F.support, MvPolynomial.C (F.coeff m) *
      ∏ i, N i ^ m i * D i ^ (F.degreeOf i - m i)
  refine ⟨H, fun a => ?_⟩
  let x (i : Fin 2) := (a i : ℂ)
  let eN (i : Fin 2) := 1 + x i * Complex.I
  let eD (i : Fin 2) := 1 - x i * Complex.I
  have hterm (m : Fin 2 →₀ ℕ) (hm : m ∈ F.support) (i : Fin 2) :
      eN i ^ m i * eD i ^ (F.degreeOf i - m i) =
        eD i ^ F.degreeOf i * rationalCirclePoint (a i) ^ m i := by
    have hne : eD i ^ m i ≠ 0 := pow_ne_zero _ (rationalCircleDenominator_ne_zero _)
    rw [rationalCirclePoint, div_pow, ← mul_div_assoc]
    change eN i ^ m i * eD i ^ (F.degreeOf i - m i) =
      (eD i ^ F.degreeOf i * eN i ^ m i) / eD i ^ m i
    apply (eq_div_iff hne).mpr
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (MvPolynomial.monomial_le_degreeOf i hm), mul_comm]
  have hF := congrArg (MvPolynomial.eval (fun i => rationalCirclePoint (a i))) (F.as_sum)
  rw [hF]
  simp only [H, N, D, map_sum, map_mul, map_prod, map_add, map_sub, map_one, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  change F.coeff m * (∏ i, eN i ^ m i * eD i ^ (F.degreeOf i - m i)) =
    (∏ i, eD i ^ F.degreeOf i) * (F.coeff m * ∏ i, rationalCirclePoint (a i) ^ m i)
  simp_rw [hterm m hm, Finset.prod_mul_distrib]
  ring

private theorem exists_realPolynomial_eq_zero (H : MvPolynomial (Fin 2) ℂ) :
    ∃ K : MvPolynomial (Fin 2) ℝ, ∀ a : Fin 2 → ℝ,
      MvPolynomial.eval a K = 0 ↔ MvPolynomial.eval (fun i => (a i : ℂ)) H = 0 := by
  let component (c : ℂ →ₗ[ℝ] ℝ) : MvPolynomial (Fin 2) ℝ :=
    ∑ m ∈ H.support, MvPolynomial.monomial m (c (H.coeff m))
  have hcomponent (c : ℂ →ₗ[ℝ] ℝ) (a : Fin 2 → ℝ) :
      MvPolynomial.eval a (component c) =
        c (MvPolynomial.eval (fun i => (a i : ℂ)) H) := by
    have h := congrArg (MvPolynomial.eval (fun i => (a i : ℂ))) H.as_sum
    rw [h]
    simp only [component, map_sum, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    apply Finset.sum_congr rfl
    intro m _
    have hprod : (∏ i, (a i : ℂ) ^ m i) = (↑(∏ i, a i ^ m i) : ℂ) := by
      simp only [Complex.ofReal_prod, Complex.ofReal_pow]
    rw [hprod, mul_comm (H.coeff m), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  let re := component Complex.reCLM.toLinearMap
  let im := component Complex.imCLM.toLinearMap
  refine ⟨re ^ 2 + im ^ 2, fun a => ?_⟩
  rw [map_add, map_pow, map_pow, hcomponent, hcomponent]
  let z := MvPolynomial.eval (fun i => (a i : ℂ)) H
  change z.re ^ 2 + z.im ^ 2 = 0 ↔ z = 0
  constructor
  · intro hz
    apply Complex.ext
    · simp only [Complex.zero_re]
      nlinarith [sq_nonneg z.im]
    · simp only [Complex.zero_im]
      nlinarith [sq_nonneg z.re]
  · intro hz
    rw [hz]
    simp

namespace LatticePolygon

variable {basis : LatticeBasis} (P : LatticePolygon basis)

private theorem character_latticeCoordinates (z : lattice basis) (t : Fin 2 → UnitAddCircle) :
    torusCharacter basis z (latticeCoordinates basis (t 0, t 1)) =
      ∏ i, (AddCircle.toCircle (t i) : ℂ) ^ latticeFrequency basis z (latticeBasisVector basis i) := by
  have hline (i : Fin 2) :
      torusCharacter basis z (latticeLine basis (latticeBasisVector basis i) (t i)) =
        (AddCircle.toCircle (t i) : ℂ) ^ latticeFrequency basis z (latticeBasisVector basis i) := by
    simpa only [zero_add, AddChar.map_zero_eq_one, one_mul] using
      torusCharacter_latticeLine basis z (latticeBasisVector basis i) 0 (t i)
  change torusCharacter basis z (latticeLine basis (latticeBasisVector basis 0) (t 0) +
    latticeLine basis (latticeBasisVector basis 1) (t 1)) = _
  rw [AddChar.map_add_eq_mul, hline, hline, Fin.prod_univ_two]

/-- A nonzero Fourier polynomial can be replaced, in circle coordinates,
by an ordinary two-variable polynomial with the same zeros. -/
theorem exists_nodalPolynomial {f : Torus basis → ℂ} (hf : f ∈ P.fourierSpace) (hf₀ : f ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℂ, F ≠ 0 ∧ ∀ t : Fin 2 → UnitAddCircle,
      MvPolynomial.eval (fun i => (AddCircle.toCircle (t i) : ℂ)) F = 0 ↔
        f (latticeCoordinates basis (t 0, t 1)) = 0 := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  let freq (z : P.latticePoints) (i : Fin 2) :=
    latticeFrequency basis z.val (latticeBasisVector basis i)
  let shift (i : Fin 2) := P.maxFrequency (latticeBasisVector basis i)
  let exponent (z : P.latticePoints) : Fin 2 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (shift i + freq z i).toNat)
  let F : MvPolynomial (Fin 2) ℂ := ∑ z : P.latticePoints, MvPolynomial.monomial (exponent z) (c z)
  let val (t : Fin 2 → UnitAddCircle) (i : Fin 2) := (AddCircle.toCircle (t i) : ℂ)
  have hval (t : Fin 2 → UnitAddCircle) (i : Fin 2) : val t i ≠ 0 :=
    Circle.coe_ne_zero _
  let S (t : Fin 2 → UnitAddCircle) := ∏ i, (val t i) ^ shift i
  have hS (t : Fin 2 → UnitAddCircle) : S t ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hval t i))
  have hterm (t : Fin 2 → UnitAddCircle) (z : P.latticePoints) (i : Fin 2) :
      val t i ^ exponent z i = (val t i) ^ shift i * (val t i) ^ freq z i := by
    have hn : 0 ≤ shift i + freq z i := by
      have h := (abs_le.mp (P.abs_latticeFrequency_le (latticeBasisVector basis i) z.property)).1
      change -shift i ≤ freq z i at h
      omega
    change val t i ^ (shift i + freq z i).toNat = _
    rw [← zpow_natCast, Int.toNat_of_nonneg hn, zpow_add₀ (hval t i)]
  have hF (t : Fin 2 → UnitAddCircle) :
      MvPolynomial.eval (val t) F = S t * f (latticeCoordinates basis (t 0, t 1)) := by
    rw [← hc]
    simp only [F, map_sum, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      hterm, Finset.prod_mul_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      character_latticeCoordinates, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    change c z * (S t * ∏ i, val t i ^ freq z i) = S t * (c z * ∏ i, val t i ^ freq z i)
    ring
  refine ⟨F, ?_, fun t => ?_⟩
  · intro hzero
    apply hf₀
    funext x
    obtain ⟨⟨s, t⟩, hst⟩ := latticeCoordinates_surjective basis x
    have h := hF ![s, t]
    change MvPolynomial.eval (val ![s, t]) F = S ![s, t] * f (latticeCoordinates basis (s, t)) at h
    rw [hzero, map_zero, hst] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hS _)
  · change MvPolynomial.eval (val t) F = 0 ↔ _
    rw [hF, mul_eq_zero]
    exact or_iff_right (hS t)

private theorem exists_nonzero_of_rationalChart {f : Torus basis → ℂ}
    (hf : f ∈ P.fourierSpace) (hf₀ : f ≠ 0) :
    ∃ (a : Fin 2 → ℝ) (t : Fin 2 → UnitAddCircle),
      (∀ i, rationalCirclePoint (a i) = (AddCircle.toCircle (t i) : ℂ)) ∧
      f (latticeCoordinates basis (t 0, t 1)) ≠ 0 := by
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let ν : Measure UnitAddCircle := volume
  let : IsProbabilityMeasure ν := ⟨by simp [ν, AddCircle.measure_univ]⟩
  let : NullSingletonClass ν :=
    ⟨fun t => by rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]; norm_num⟩
  let ν₂ := ν.prod ν
  let : IsProbabilityMeasure ν₂ := by dsimp [ν₂]; infer_instance
  let : NeZero ν₂ := ⟨fun h => by
    have he := congrArg (fun μ : Measure (UnitAddCircle × UnitAddCircle) => μ univ) h
    simp at he⟩
  have hgood : ∀ᵐ t ∂ν, (AddCircle.toCircle t : ℂ) ≠ -1 := by
    apply ae_iff.mpr
    have hs : {t : UnitAddCircle | (AddCircle.toCircle t : ℂ) = -1}.Subsingleton := by
      intro s hs t ht
      apply AddCircle.injective_toCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
      exact Subtype.ext (hs.trans ht.symm)
    simpa only [not_ne_iff] using hs.finite.measure_zero ν
  have hnonzero : ∀ᵐ st ∂ν₂, f (latticeCoordinates basis st) ≠ 0 := by
    apply ae_iff.mpr
    simp only [not_ne_iff]
    change ν₂ (latticeCoordinates basis ⁻¹' {x | f x = 0}) = 0
    rw [← Measure.map_apply (continuous_latticeCoordinates basis).measurable
      (measurableSet_eq_fun (P.continuous_of_mem_fourierSpace hf).measurable measurable_const)]
    exact P.latticeProbability_nodal_eq_zero hf hf₀
  obtain ⟨⟨s, t⟩, hz, hs, ht⟩ := (hnonzero.and
    (((measurePreserving_fst (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hgood).and
      ((measurePreserving_snd (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hgood))).exists
  obtain ⟨a, ha⟩ := exists_rationalCirclePoint (Circle.norm_coe _) hs
  obtain ⟨b, hb⟩ := exists_rationalCirclePoint (Circle.norm_coe _) ht
  refine ⟨![a, b], ![s, t], ?_, hz⟩
  intro i
  fin_cases i
  · exact ha
  · exact hb

/-- In the real stereographic chart the nodal set is cut out by a polynomial
evaluated on two real coordinates. -/
theorem exists_nodalPolynomial_on_rationalChart {f : Torus basis → ℂ}
    (hf : f ∈ P.fourierSpace) (hf₀ : f ≠ 0) :
    ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ (a : Fin 2 → ℝ) (t : Fin 2 → UnitAddCircle),
      (∀ i, rationalCirclePoint (a i) = (AddCircle.toCircle (t i) : ℂ)) →
        (MvPolynomial.eval (fun i => (a i : ℂ)) H = 0 ↔
          f (latticeCoordinates basis (t 0, t 1)) = 0) := by
  obtain ⟨F, _, hF⟩ := P.exists_nodalPolynomial hf hf₀
  obtain ⟨H, hH⟩ := exists_polynomial_rationalCircle_composition F
  have heq (a : Fin 2 → ℝ) (t : Fin 2 → UnitAddCircle)
      (ht : ∀ i, rationalCirclePoint (a i) = (AddCircle.toCircle (t i) : ℂ)) :
      MvPolynomial.eval (fun i => (a i : ℂ)) H = 0 ↔
        f (latticeCoordinates basis (t 0, t 1)) = 0 := by
    have he : (fun i => rationalCirclePoint (a i)) =
        (fun i => (AddCircle.toCircle (t i) : ℂ)) := funext ht
    rw [hH, he, mul_eq_zero, or_iff_right, hF]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (rationalCircleDenominator_ne_zero _)
  refine ⟨H, ?_, heq⟩
  intro hz
  obtain ⟨a, t, ht, hnonzero⟩ := P.exists_nonzero_of_rationalChart hf hf₀
  apply hnonzero
  apply (heq a t ht).mp
  rw [hz, map_zero]

/-- In the real stereographic chart the Fourier nodal set is the zero set
of a nonzero real bivariate polynomial. -/
theorem exists_real_nodalPolynomial_on_rationalChart {f : Torus basis → ℂ}
    (hf : f ∈ P.fourierSpace) (hf₀ : f ≠ 0) :
    ∃ K : MvPolynomial (Fin 2) ℝ, K ≠ 0 ∧ ∀ (a : Fin 2 → ℝ) (t : Fin 2 → UnitAddCircle),
      (∀ i, rationalCirclePoint (a i) = (AddCircle.toCircle (t i) : ℂ)) →
        (MvPolynomial.eval a K = 0 ↔ f (latticeCoordinates basis (t 0, t 1)) = 0) := by
  obtain ⟨H, _, hH⟩ := P.exists_nodalPolynomial_on_rationalChart hf hf₀
  obtain ⟨K, hK⟩ := exists_realPolynomial_eq_zero H
  have heq (a : Fin 2 → ℝ) (t : Fin 2 → UnitAddCircle)
      (ht : ∀ i, rationalCirclePoint (a i) = (AddCircle.toCircle (t i) : ℂ)) :
      MvPolynomial.eval a K = 0 ↔ f (latticeCoordinates basis (t 0, t 1)) = 0 :=
    (hK a).trans (hH a t ht)
  refine ⟨K, ?_, heq⟩
  intro hz
  obtain ⟨a, t, ht, hnonzero⟩ := P.exists_nonzero_of_rationalChart hf hf₀
  apply hnonzero
  apply (heq a t ht).mp
  rw [hz, map_zero]

end LatticePolygon
end MinMax.FlatTorus
