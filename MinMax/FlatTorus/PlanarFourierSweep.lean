import MinMax.FlatTorus.PlanarSweepStokes
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Radial Fourier sweeps

A trigonometric polynomial on the unit circle extends radially by
multiplying its `n`-th mode by `r ^ |n|`. This is the finite Fourier
construction used to estimate the swept area.
-/

namespace MinMax.FlatTorus

open AddCircle Complex Filter MeasureTheory Real Set
open scoped ENNReal Interval Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private noncomputable abbrev unitMode (n : ℤ) (t : ℝ) : ℂ := fourier n (t : AddCircle (1 : ℝ))

/-- Parseval for a finite Fourier sum on the real unit interval. -/
theorem integral_sq_norm_finite_unit_fourier (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖∑ n ∈ s, a n * unitMode n t‖ ^ 2) = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  classical
  let f : C(AddCircle (1 : ℝ), ℂ) := ∑ n ∈ s, a n • fourier n
  have hfSum : (f : AddCircle (1 : ℝ) → ℂ) = ∑ n ∈ s, a n • (fourier n : AddCircle (1 : ℝ) → ℂ) := by
    funext t
    simp only [f, ContinuousMap.sum_apply, ContinuousMap.smul_apply, Finset.sum_apply, Pi.smul_apply]
  have hfCoeff (n : ℤ) : fourierCoeff f n = if n ∈ s then a n else 0 := by
    have hI (j : ℤ) : Integrable (a j • (fourier j : AddCircle (1 : ℝ) → ℂ)) haarAddCircle :=
      (((fourier j).continuous).const_smul (a j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hfSum, fourierCoeff.sum _ _ (fun j _ => hI j), Finset.sum_apply]
    simp only [fourierCoeff.const_smul, fourierCoeff_fourier, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  let u : Lp ℂ 2 (@haarAddCircle (1 : ℝ) _) := ContinuousMap.toLp 2 haarAddCircle ℂ f
  have hu : (⇑u : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle] f := ContinuousMap.coeFn_toAEEqFun haarAddCircle f
  have he := tsum_sq_fourierCoeff u
  have hcoef (n : ℤ) : fourierCoeff u n = if n ∈ s then a n else 0 := by
    rw [fourierCoeff_congr_ae hu, hfCoeff]
  simp_rw [hcoef] at he
  rw [tsum_eq_sum (s := s) (fun n hn => by simp [hn])] at he
  have hInt : (∫ t in (0 : ℝ)..1, ‖∑ n ∈ s, a n * unitMode n t‖ ^ 2) =
      ∫ t : AddCircle (1 : ℝ), ‖f t‖ ^ 2 ∂haarAddCircle := by
    have h := AddCircle.intervalIntegral_preimage (1 : ℝ) (0 : ℝ) (fun t => ‖f t‖ ^ 2)
    rw [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h
    simpa only [hfSum, smul_eq_mul, Finset.sum_apply, Pi.smul_apply] using h
  rw [hInt, ← integral_congr_ae (hu.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx), ← he]
  exact Finset.sum_congr rfl (fun n hn => by rw [ite_eq_left hn])

private noncomputable def sumModes (s : Finset ℤ) (a : ℤ → ℂ)
    (w : ℤ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑ n ∈ s, w n p.1 * a n * unitMode n p.2

private noncomputable def radialWeight (n : ℤ) (r : ℝ) : ℂ := ((r ^ n.natAbs : ℝ) : ℂ)

private noncomputable def radialDerivWeight (n : ℤ) (r : ℝ) : ℂ :=
  (((n.natAbs : ℝ) * r ^ (n.natAbs - 1)) : ℝ)

private noncomputable def angularRate (n : ℤ) : ℂ := 2 * (π : ℂ) * I * (n : ℂ)

private theorem continuous_sumModes (s : Finset ℤ) (a : ℤ → ℂ) {w : ℤ → ℝ → ℂ}
    (hw : ∀ n, Continuous (w n)) : Continuous (sumModes s a w) := by
  apply continuous_finsetSum
  intro n _
  exact (((hw n).comp continuous_fst).mul continuous_const).mul
    ((fourier n).continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd))

private theorem hasDerivAt_sumModes_fst (s : Finset ℤ) (a : ℤ → ℂ) {w w' : ℤ → ℝ → ℂ}
    (r t : ℝ) (hw : ∀ n, HasDerivAt (w n) (w' n r) r) :
    HasDerivAt (fun x => sumModes s a w (x, t)) (sumModes s a w' (r, t)) r := by
  apply HasDerivAt.fun_sum
  intro n _
  exact ((hw n).mul_const (a n)).mul_const (unitMode n t)

private theorem hasDerivAt_sumModes_snd (s : Finset ℤ) (a : ℤ → ℂ) (w : ℤ → ℝ → ℂ) (r t : ℝ) :
    HasDerivAt (fun x => sumModes s a w (r, x)) (sumModes s (fun n => a n * angularRate n) w (r, t)) t := by
  apply HasDerivAt.fun_sum
  intro n _
  have hn : HasDerivAt (unitMode n) (angularRate n * unitMode n t) t := by
    simpa only [angularRate, ofReal_one, div_one] using hasDerivAt_fourier (1 : ℝ) n t
  simpa only [mul_assoc] using hn.const_mul (w n r * a n)

private theorem hasDerivAt_radialWeight (n : ℤ) (r : ℝ) :
    HasDerivAt (radialWeight n) (radialDerivWeight n r) r :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_pow n.natAbs r)

private noncomputable abbrev complexPlane : ℂ →L[ℝ] Plane :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearMap

private noncomputable def radialSweep (s : Finset ℤ) (a : ℤ → ℂ)
    (w : ℤ → ℝ → ℂ) (p : ℝ × ℝ) : Plane := complexPlane (sumModes s a w p)

private theorem continuous_radialWeight (n : ℤ) : Continuous (radialWeight n) :=
  Complex.continuous_ofReal.comp (continuous_id.pow _)

private theorem continuous_radialDerivWeight (n : ℤ) : Continuous (radialDerivWeight n) :=
  Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow _))

private noncomputable def angularCoeff (a : ℤ → ℂ) (n : ℤ) : ℂ := a n * angularRate n

private noncomputable def scaledAngularWeight (n : ℤ) (r : ℝ) : ℂ := ((r ^ (n.natAbs - 1) : ℝ) : ℂ)

private theorem radialSweep_periodic (s : Finset ℤ) (a : ℤ → ℂ) (w : ℤ → ℝ → ℂ) (r : ℝ) :
    radialSweep s a w (r, 1) = radialSweep s a w (r, 0) := by
  simp only [radialSweep, sumModes, unitMode, AddCircle.coe_period, AddCircle.coe_zero]

private theorem radialSweep_angular_eq_smul (s : Finset ℤ) (a : ℤ → ℂ) (r t : ℝ) :
    radialSweep s (angularCoeff a) radialWeight (r, t) =
      r • radialSweep s (angularCoeff a) scaledAngularWeight (r, t) := by
  rw [radialSweep, radialSweep, ← map_smul]
  congr 1
  rw [sumModes, sumModes, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n = 0
  · simp [hn, angularCoeff, angularRate]
  have hn₀ : n.natAbs ≠ 0 := by simpa using hn
  have hm : n.natAbs = (n.natAbs - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn₀)).symm
  have hPow : (r ^ n.natAbs : ℝ) = r ^ (n.natAbs - 1) * r := by nth_rw 1 [hm]; rw [pow_succ]
  simp only [radialWeight, scaledAngularWeight, hPow, ofReal_mul, Complex.real_smul]
  ring

set_option maxHeartbeats 650000 in
private theorem radialFourier_stokes_bound (s : Finset ℤ) (a : ℤ → ℂ)
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) {A : ℝ}
    (hA : ∀ x, |planarExteriorDerivativeCoefficient ω x| ≤ A) :
    |∫ t in (0 : ℝ)..1, ω (radialSweep s a radialWeight (1, t))
        (radialSweep s (angularCoeff a) radialWeight (1, t))| ≤
      A * ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        |parallelogramDet (radialSweep s a radialDerivWeight (r, t))
          (radialSweep s (angularCoeff a) radialWeight (r, t))| := by
  let F := radialSweep s a radialWeight
  let R := radialSweep s a radialDerivWeight
  let T := radialSweep s (angularCoeff a) radialWeight
  let M := radialSweep s (angularCoeff a) radialDerivWeight
  have hF : Continuous F := complexPlane.continuous.comp (continuous_sumModes _ _ continuous_radialWeight)
  have hR : Continuous R := complexPlane.continuous.comp (continuous_sumModes _ _ continuous_radialDerivWeight)
  have hT : Continuous T := complexPlane.continuous.comp (continuous_sumModes _ _ continuous_radialWeight)
  have hM : Continuous M := complexPlane.continuous.comp (continuous_sumModes _ _ continuous_radialDerivWeight)
  have hFr (r t : ℝ) : HasDerivAt (fun u => F (u, t)) (R (r, t)) r :=
    complexPlane.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_sumModes_fst s a r t (fun n => hasDerivAt_radialWeight n r))
  have hFu (r t : ℝ) : HasDerivAt (fun u => F (r, u)) (T (r, t)) t :=
    complexPlane.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sumModes_snd s a radialWeight r t)
  have hRu (r t : ℝ) : HasDerivAt (fun u => R (r, u)) (M (r, t)) t :=
    complexPlane.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sumModes_snd s a radialDerivWeight r t)
  have hTr (r t : ℝ) : HasDerivAt (fun u => T (u, t)) (M (r, t)) r :=
    complexPlane.hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_sumModes_fst s (angularCoeff a) r t (fun n => hasDerivAt_radialWeight n r))
  have hZero (t : ℝ) : T (0, t) = 0 := by
    change radialSweep s (angularCoeff a) radialWeight (0, t) = 0
    rw [radialSweep_angular_eq_smul, zero_smul]
  exact abs_planarSweep_boundary_le hF hR hT hM hFr hFu hRu hTr (radialSweep_periodic s a radialWeight) hZero hω hA

private theorem norm_radialSweep (s : Finset ℤ) (a : ℤ → ℂ) (w : ℤ → ℝ → ℂ) (p : ℝ × ℝ) :
    ‖radialSweep s a w p‖ = ‖sumModes s a w p‖ := Complex.orthonormalBasisOneI.repr.norm_map _

private theorem integral_sq_norm_radialSweep (s : Finset ℤ) (a : ℤ → ℂ) (w : ℤ → ℝ → ℂ) (r : ℝ) :
    (∫ t in (0 : ℝ)..1, ‖radialSweep s a w (r, t)‖ ^ 2) = ∑ n ∈ s, ‖w n r * a n‖ ^ 2 := by
  simp only [norm_radialSweep, sumModes]
  exact integral_sq_norm_finite_unit_fourier s (fun n => w n r * a n)

private theorem norm_angularRate (n : ℤ) : ‖angularRate n‖ = (2 * π) * (n.natAbs : ℝ) := by
  norm_num [angularRate, norm_mul, Complex.norm_intCast, Real.norm_eq_abs,
    abs_of_nonneg Real.pi_nonneg, Nat.cast_natAbs, Int.cast_abs]

private theorem norm_radialDerivWeight (n : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    ‖radialDerivWeight n r‖ = (n.natAbs : ℝ) * r ^ (n.natAbs - 1) := by
  rw [radialDerivWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  positivity

private theorem norm_scaledAngularWeight (n : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    ‖scaledAngularWeight n r‖ = r ^ (n.natAbs - 1) := by
  rw [scaledAngularWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr _)]

private theorem integral_radialPowerSquared (m : ℕ) (hm : 0 < m) :
    (∫ r in (0 : ℝ)..1, r * (r ^ (m - 1)) ^ 2) = 1 / (2 * (m : ℝ)) := by
  have hEq (r : ℝ) : r * (r ^ (m - 1)) ^ 2 = r ^ (2 * m - 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  simp_rw [hEq]
  rw [integral_pow]
  have hExp : 2 * m - 1 + 1 = 2 * m := by omega
  rw [hExp, one_pow, zero_pow (by omega), sub_zero]
  have hcast : ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast hExp
  rw [hcast]

set_option maxHeartbeats 750000 in
private theorem integral_radialFourier_energy (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ r in (0 : ℝ)..1,
      r * ((2 * π) * (∫ t in (0 : ℝ)..1, ‖radialSweep s a radialDerivWeight (r, t)‖ ^ 2) +
        (2 * π)⁻¹ * (∫ t in (0 : ℝ)..1, ‖radialSweep s (angularCoeff a) scaledAngularWeight (r, t)‖ ^ 2)) / 2) =
      π * ∑ n ∈ s, (n.natAbs : ℝ) * ‖a n‖ ^ 2 := by
  let C : ℝ := 2 * π
  have hC : C ≠ 0 := by dsimp [C]; positivity
  let g (n : ℤ) (r : ℝ) : ℝ := (C * (n.natAbs : ℝ)^2 * ‖a n‖^2) * (r * (r^(n.natAbs - 1))^2)
  have H (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) 1) :
      r * (C * (∫ t in (0 : ℝ)..1, ‖radialSweep s a radialDerivWeight (r, t)‖ ^ 2) +
        C⁻¹ * (∫ t in (0 : ℝ)..1, ‖radialSweep s (angularCoeff a) scaledAngularWeight (r, t)‖ ^ 2)) / 2 =
      ∑ n ∈ s, g n r := by
    have hr' : 0 ≤ r := (show r ∈ Icc (0 : ℝ) 1 by rwa [uIcc_of_le zero_le_one] at hr).1
    rw [integral_sq_norm_radialSweep, integral_sq_norm_radialSweep, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    simp only [norm_mul, norm_radialDerivWeight _ hr', norm_scaledAngularWeight _ hr', angularCoeff,
      norm_angularRate, g]
    change r * (C * ((n.natAbs : ℝ) * r ^ (n.natAbs - 1) * ‖a n‖)^2 +
      C⁻¹ * (r ^ (n.natAbs - 1) * (‖a n‖ * (C * (n.natAbs : ℝ))))^2) / 2 = _
    field_simp
    ring
  calc
    _ = ∫ r in (0 : ℝ)..1, ∑ n ∈ s, g n r := intervalIntegral.integral_congr H
    _ = ∑ n ∈ s, ∫ r in (0 : ℝ)..1, g n r := by
      apply intervalIntegral.integral_finsetSum
      intro n _
      exact (continuous_const.mul (continuous_id.mul ((continuous_id.pow _).pow 2))).intervalIntegrable 0 1
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : n.natAbs = 0
      · have hz : n = 0 := by simpa using h
        subst n
        simp [g]
      unfold g
      rw [intervalIntegral.integral_const_mul, integral_radialPowerSquared _ (Nat.pos_of_ne_zero h)]
      dsimp [C]
      have hn : (n.natAbs : ℝ) ≠ 0 := by exact_mod_cast h
      field_simp

private theorem integral_boundaryFourier_energy (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖radialSweep s (angularCoeff a) radialWeight (1, t)‖ ^ 2) =
      (2 * π)^2 * ∑ n ∈ s, (n.natAbs : ℝ)^2 * ‖a n‖ ^ 2 := by
  rw [integral_sq_norm_radialSweep, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [radialWeight, one_pow, ofReal_one, one_mul, angularCoeff, norm_mul, norm_angularRate]
  ring

private theorem mul_le_weighted_sq (c x y : ℝ) (hc : 0 < c) :
    x * y ≤ (c * x^2 + c⁻¹ * y^2) / 2 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [mul_add]
  have he : c * (c⁻¹ * y^2) = y^2 := by field_simp
  rw [he]
  nlinarith [sq_nonneg (c * x - y)]

private theorem parallelogramDet_smul_right (x y : Plane) (r : ℝ) :
    parallelogramDet x (r • y) = r * parallelogramDet x y := by
  simp only [parallelogramDet, PiLp.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
private theorem radialFourier_area_le (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      |parallelogramDet (radialSweep s a radialDerivWeight (r, t))
        (radialSweep s (angularCoeff a) radialWeight (r, t))|) ≤
      π * ∑ n ∈ s, (n.natAbs : ℝ) * ‖a n‖ ^ 2 := by
  let R := radialSweep s a radialDerivWeight
  let T := radialSweep s (angularCoeff a) radialWeight
  let G := radialSweep s (angularCoeff a) scaledAngularWeight
  let C : ℝ := 2 * π
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let area (p : ℝ × ℝ) := |parallelogramDet (R p) (T p)|
  let energy (p : ℝ × ℝ) := p.1 * (C * ‖R p‖^2 + C⁻¹ * ‖G p‖^2) / 2
  have hR : Continuous R := complexPlane.continuous.comp (continuous_sumModes _ _ continuous_radialDerivWeight)
  have hT : Continuous T := complexPlane.continuous.comp (continuous_sumModes _ _ continuous_radialWeight)
  have hG : Continuous G := complexPlane.continuous.comp (continuous_sumModes _ _ fun n =>
    Complex.continuous_ofReal.comp (continuous_id.pow (n.natAbs - 1)))
  have hRi (i : Fin 2) : Continuous (fun p => R p i) := (PiLp.continuous_apply 2 _ i).comp hR
  have hTi (i : Fin 2) : Continuous (fun p => T p i) := (PiLp.continuous_apply 2 _ i).comp hT
  have hArea : Integrable area (μ.prod μ) := integrable_unitSquare_of_continuous
    (((hRi 0).mul (hTi 1)).sub ((hRi 1).mul (hTi 0))).abs
  have hEnergy : Integrable energy (μ.prod μ) := integrable_unitSquare_of_continuous
    ((continuous_fst.mul ((continuous_const.mul (hR.norm.pow 2)).add
      (continuous_const.mul (hG.norm.pow 2)))).div_const 2)
  have hPoint (p : ℝ × ℝ) (hp : 0 ≤ p.1) : area p ≤ energy p := by
    have hScale : T p = p.1 • G p := radialSweep_angular_eq_smul s a p.1 p.2
    change |parallelogramDet (R p) (T p)| ≤ _
    rw [hScale, parallelogramDet_smul_right, abs_mul, abs_of_nonneg hp]
    have hh := mul_le_weighted_sq C ‖R p‖ ‖G p‖ (by dsimp [C]; positivity)
    calc
      _ ≤ p.1 * (‖R p‖ * ‖G p‖) := mul_le_mul_of_nonneg_left (abs_parallelogramDet_le _ _) hp
      _ ≤ p.1 * ((C * ‖R p‖^2 + C⁻¹ * ‖G p‖^2) / 2) := mul_le_mul_of_nonneg_left hh hp
      _ = _ := by dsimp [energy]; ring
  have hAE : ∀ᵐ p ∂μ.prod μ, area p ≤ energy p := by
    change ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1)), area p ≤ energy p
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1)).prod measurableSet_Ioc)] with p hp
    exact hPoint p hp.1.1.le
  have hEVal (r : ℝ) : (∫ t in (0 : ℝ)..1, energy (r, t)) =
      r * (C * (∫ t in (0 : ℝ)..1, ‖R (r, t)‖^2) + C⁻¹ * (∫ t in (0 : ℝ)..1, ‖G (r, t)‖^2)) / 2 := by
    have hR' : Continuous (fun t => ‖R (r, t)‖^2) := ((hR.comp (continuous_const.prodMk continuous_id)).norm).pow 2
    have hG' : Continuous (fun t => ‖G (r, t)‖^2) := ((hG.comp (continuous_const.prodMk continuous_id)).norm).pow 2
    change (∫ t in (0 : ℝ)..1, r * (C * ‖R (r, t)‖^2 + C⁻¹ * ‖G (r, t)‖^2) / 2) = _
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hR'.const_mul C).intervalIntegrable 0 1)
        ((hG'.const_mul C⁻¹).intervalIntegrable 0 1), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  calc
    _ = ∫ p, area p ∂μ.prod μ := by
      simp only [intervalIntegral.integral_of_le zero_le_one]
      exact (integral_prod area hArea).symm
    _ ≤ ∫ p, energy p ∂μ.prod μ := integral_mono_ae hArea hEnergy hAE
    _ = _ := by
      rw [integral_prod energy hEnergy]
      simp_rw [show μ = (volume : Measure ℝ).restrict (Ioc 0 1) from rfl,
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      simp_rw [hEVal]
      exact integral_radialFourier_energy s a

/-- The finite Fourier curve obtained from the indicated complex coefficients. -/
noncomputable def unitFourierCurve (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) : Plane :=
  radialSweep s a radialWeight (1, t)

/-- The angular velocity of the finite Fourier curve. -/
noncomputable def unitFourierVelocity (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) : Plane :=
  radialSweep s (angularCoeff a) radialWeight (1, t)

theorem continuous_unitFourierVelocity (s : Finset ℤ) (a : ℤ → ℂ) :
    Continuous (unitFourierVelocity s a) :=
  complexPlane.continuous.comp ((continuous_sumModes s (angularCoeff a) continuous_radialWeight).comp
    (continuous_const.prodMk continuous_id))

theorem hasDerivAt_unitFourierCurve (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
    HasDerivAt (unitFourierCurve s a) (unitFourierVelocity s a t) t :=
  complexPlane.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sumModes_snd s a radialWeight 1 t)

set_option maxHeartbeats 650000 in
/-- A finite Fourier loop satisfies the sharp energy bound on its
line integral against a one-form with bounded curl. -/
theorem abs_unitFourierCurve_eval_le_energy (s : Finset ℤ) (a : ℤ → ℂ)
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) {A : ℝ}
    (hA : ∀ x, |planarExteriorDerivativeCoefficient ω x| ≤ A) :
    |∫ t in (0 : ℝ)..1, ω (unitFourierCurve s a t) (unitFourierVelocity s a t)| ≤
      A / (4 * π) * ∫ t in (0 : ℝ)..1, ‖unitFourierVelocity s a t‖^2 := by
  have ha : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hn (n : ℤ) : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ)^2 := by
    by_cases h : n.natAbs = 0
    · simp [h]
    have h₁ : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    nlinarith
  have hsum : (∑ n ∈ s, (n.natAbs : ℝ) * ‖a n‖^2) ≤ ∑ n ∈ s, (n.natAbs : ℝ)^2 * ‖a n‖^2 :=
    Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hn n) (sq_nonneg _)
  calc
    _ ≤ A * ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      |parallelogramDet (radialSweep s a radialDerivWeight (r, t))
        (radialSweep s (angularCoeff a) radialWeight (r, t))| := radialFourier_stokes_bound s a hω hA
    _ ≤ A * (π * ∑ n ∈ s, (n.natAbs : ℝ) * ‖a n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (radialFourier_area_le s a) ha
    _ ≤ A * (π * ∑ n ∈ s, (n.natAbs : ℝ)^2 * ‖a n‖^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum Real.pi_nonneg) ha
    _ = _ := by
      change _ = A / (4 * π) * (∫ t in (0 : ℝ)..1,
        ‖radialSweep s (angularCoeff a) radialWeight (1, t)‖^2)
      rw [integral_boundaryFourier_energy]
      field_simp
      ring

private theorem norm_integral_error_le_L2 {f g : AddCircle (1 : ℝ) → ℂ}
    {u : Lp ℂ 2 (@haarAddCircle (1 : ℝ) _)} (h : (⇑u : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle] f - g) :
    (∫ t : AddCircle (1 : ℝ), ‖f t - g t‖ ∂haarAddCircle) ≤ ‖u‖ := by
  have h' : (fun t => ‖u t‖) =ᵐ[haarAddCircle] fun t => ‖f t - g t‖ :=
    h.mono fun _ ht => congrArg norm ht
  rw [← integral_congr_ae h']
  rw [← lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable u), lpNorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))

private theorem intervalIntegral_unitCircle (f : AddCircle (1 : ℝ) → ℝ) :
    (∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ))) = ∫ t, f t ∂haarAddCircle := by
  have h := AddCircle.intervalIntegral_preimage (1 : ℝ) (0 : ℝ) f
  rwa [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h

set_option maxHeartbeats 520000 in
private theorem exists_finite_fourier_velocity_approximation {v : ℝ → ℂ}
    (hv : MemLp v 2 ((volume : Measure ℝ).restrict (Ioc 0 1)))
    (hmean : (∫ t in (0 : ℝ)..1, v t) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (b : ℤ → ℂ), b 0 = 0 ∧
      (∫ t in (0 : ℝ)..1, ‖(∑ n ∈ s, b n * unitMode n t) - v t‖) < ε ∧
      (∑ n ∈ s, ‖b n‖^2) ≤ ∫ t in (0 : ℝ)..1, ‖v t‖^2 := by
  let g := AddCircle.liftIoc (1 : ℝ) (0 : ℝ) v
  have hv' : MemLp v 2 ((volume : Measure ℝ).restrict (Ioc 0 (0 + 1))) := by
    simpa only [zero_add] using hv
  have hvg : MemLp g 2 (@haarAddCircle (1 : ℝ) _) := hv'.memLp_liftIoc.haarAddCircle
  let U := hvg.toLp g
  let b := fourierCoeff U
  have hb : b = fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) v := by
    ext n
    rw [show b = fourierCoeff U from rfl, fourierCoeff_congr_ae hvg.coeFn_toLp]
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, fourierCoeffOn_eq_integral, zero_add, sub_zero]
    congr 1
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have ht' : t ∈ Ioc (0 : ℝ) (0 + 1) := by simpa only [zero_add] using ht
    simp only [g, AddCircle.liftIoc_coe_apply ht']
  have hb₀ : b 0 = 0 := by
    rw [hb, fourierCoeffOn_eq_integral, neg_zero]
    simp only [fourier_zero, one_smul, hmean, smul_zero]
  let approximant (s : Finset ℤ) : Lp ℂ 2 (@haarAddCircle (1 : ℝ) _) :=
    ∑ n ∈ s, b n • fourierLp 2 n
  have htt : Tendsto approximant atTop (𝓝 U) := hasSum_fourier_series_L2 U
  obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, dist (approximant s) U < ε :=
    (htt.eventually (Metric.ball_mem_nhds U hε)).exists
  let q (t : AddCircle (1 : ℝ)) := ∑ n ∈ s, b n * fourier n t
  have hq : (⇑(approximant s) : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle] q := by
    apply (Lp.coeFn_finsetSum _ _).trans
    have hterm (n : ℤ) : (⇑(b n • fourierLp 2 n) : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
        fun t => b n * fourier n t := by
      exact (Lp.coeFn_smul _ _).trans ((coeFn_fourierLp 2 n).mono fun _ h => by
        simp only [Pi.smul_apply, smul_eq_mul, h])
    exact (eventuallyEq_sum (s := s) fun n _ => hterm n).trans
      (Eventually.of_forall fun t => by simp only [Finset.sum_apply, q])
  have hSub := (Lp.coeFn_sub (approximant s) U).trans (hq.sub hvg.coeFn_toLp)
  refine ⟨s, b, hb₀, ?_, ?_⟩
  · have hInt : (∫ t in (0 : ℝ)..1, ‖(∑ n ∈ s, b n * unitMode n t) - v t‖) =
        ∫ t : AddCircle (1 : ℝ), ‖q t - g t‖ ∂haarAddCircle := by
      rw [← intervalIntegral_unitCircle]
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      have ht' : t ∈ Ioc (0 : ℝ) (0 + 1) := by simpa only [zero_add] using ht
      simp only [q, unitMode, g, AddCircle.liftIoc_coe_apply ht']
    rw [hInt]
    exact (norm_integral_error_le_L2 hSub).trans_lt (by simpa only [dist_eq_norm] using hs)
  · have hsum := hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) hv
    rw [← hb, sub_zero, inv_one, one_smul] at hsum
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum _ (fun n _ => sq_nonneg _)

private theorem angularRate_ne_zero {n : ℤ} (hn : n ≠ 0) : angularRate n ≠ 0 := by
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold angularRate
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr pi_ne_zero)) I_ne_zero) hnc

private theorem unitFourierCurve_apply (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
    unitFourierCurve s a t = complexPlane (∑ n ∈ s, a n * unitMode n t) := by
  simp only [unitFourierCurve, radialSweep, sumModes, radialWeight, one_pow, ofReal_one, one_mul]

private theorem unitFourierVelocity_apply (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
    unitFourierVelocity s a t = complexPlane (∑ n ∈ s, (a n * angularRate n) * unitMode n t) := by
  simp only [unitFourierVelocity, radialSweep, sumModes, radialWeight, angularCoeff, one_pow, ofReal_one, one_mul]

private theorem exists_unitFourier_primitive (s : Finset ℤ) (b : ℤ → ℂ) (hb : b 0 = 0) (z : Plane) :
    ∃ (s' : Finset ℤ) (a : ℤ → ℂ), unitFourierCurve s' a 0 = z ∧
      ∀ t, unitFourierVelocity s' a t = complexPlane (∑ n ∈ s, b n * unitMode n t) := by
  let S := s.erase 0
  let a (n : ℤ) := if n = 0 then
      Complex.orthonormalBasisOneI.repr.symm z - ∑ j ∈ S, b j / angularRate j
    else b n / angularRate n
  have hS : 0 ∉ S := Finset.notMem_erase _ _
  have haS (n : ℤ) (hn : n ∈ S) : a n = b n / angularRate n :=
    ite_eq_right (Finset.ne_of_mem_erase hn)
  refine ⟨insert 0 S, a, ?_, fun t => ?_⟩
  · rw [unitFourierCurve_apply, Finset.sum_insert hS]
    have hmode (n : ℤ) : unitMode n 0 = 1 := by
      simpa only [unitMode, AddCircle.coe_zero] using (@fourier_eval_zero (1 : ℝ) n)
    simp_rw [hmode, mul_one]
    rw [Finset.sum_congr rfl haS]
    change complexPlane ((Complex.orthonormalBasisOneI.repr.symm z - ∑ j ∈ S, b j / angularRate j) +
      ∑ j ∈ S, b j / angularRate j) = z
    rw [sub_add_cancel]
    exact Complex.orthonormalBasisOneI.repr.apply_symm_apply z
  · rw [unitFourierVelocity_apply, Finset.sum_insert hS]
    have hr : angularRate 0 = 0 := by simp [angularRate]
    simp only [hr, mul_zero, zero_mul, zero_add]
    congr 1
    rw [Finset.sum_congr rfl (fun n hn => by rw [haS n hn, div_mul_cancel₀ _ (angularRate_ne_zero (Finset.ne_of_mem_erase hn))])]
    by_cases h : 0 ∈ s
    · simpa only [hb, zero_mul, add_zero] using
        (Finset.sum_erase_add s (fun n => b n * unitMode n t) h)
    · rw [show S = s from Finset.erase_eq_of_notMem h]

/-- A square-integrable mean-zero planar velocity has finite Fourier primitives
with a given starting point, arbitrarily small integrated error, and bounded energy. -/
theorem exists_unitFourierCurve_approximation {v : ℝ → Plane}
    (hv : MemLp v 2 ((volume : Measure ℝ).restrict (Ioc 0 1)))
    (hmean : (∫ t in (0 : ℝ)..1, v t) = 0) (z : Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (a : ℤ → ℂ), unitFourierCurve s a 0 = z ∧
      (∫ t in (0 : ℝ)..1, ‖unitFourierVelocity s a t - v t‖) < ε ∧
      (∫ t in (0 : ℝ)..1, ‖unitFourierVelocity s a t‖ ^ 2) ≤ ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 := by
  let E := Complex.orthonormalBasisOneI.repr
  let vc (t : ℝ) := E.symm (v t)
  have hv' : MemLp vc 2 (volume.restrict (Ioc 0 1)) := hv.continuousLinearMap_comp E.symm.toContinuousLinearMap
  have hvc : (∫ t in (0 : ℝ)..1, vc t) = 0 := by
    change (∫ t in (0 : ℝ)..1, E.symm.toContinuousLinearMap (v t)) = 0
    rw [E.symm.toContinuousLinearMap.intervalIntegral_comp_comm (f := v) (by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hv.integrable (by norm_num)), hmean, map_zero]
  obtain ⟨s, b, hb, hs, hE⟩ := exists_finite_fourier_velocity_approximation hv' hvc hε
  obtain ⟨s', a, ha, hvel⟩ := exists_unitFourier_primitive s b hb z
  have hnorm (w : ℂ) : ‖complexPlane w‖ = ‖w‖ := E.norm_map w
  have hnorm' (t : ℝ) : ‖vc t‖ = ‖v t‖ := E.symm.norm_map _
  refine ⟨s', a, ha, ?_, ?_⟩
  · have herror (t : ℝ) : ‖unitFourierVelocity s' a t - v t‖ = ‖(∑ n ∈ s, b n * unitMode n t) - vc t‖ := by
      rw [hvel, ← hnorm, map_sub]
      exact congrArg norm (congrArg (complexPlane (∑ n ∈ s, b n * unitMode n t) - ·) (E.apply_symm_apply (v t)).symm)
    simpa only [herror] using hs
  · simpa only [hvel, hnorm, ← integral_sq_norm_finite_unit_fourier s b, hnorm'] using hE

end MinMax.FlatTorus
