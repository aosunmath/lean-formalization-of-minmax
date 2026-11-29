import MinMax.FlatTorus.TorusAveragingVariation
import MinMax.FlatTorus.TorusFourierApproximation

/-!
# Fourier averaging on the flat torus

An integrable density averaged by a finite Fourier kernel has frequencies
in the same lattice polygon. Uniform kernel perturbations give a simple
bound on the error of the averages.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

theorem torusAverage_sub_kernel (κ η : C(Torus basis, ℝ))
    (u : Lp ℝ 1 (latticeProbability basis)) :
    torusAverage κ u - torusAverage η u = torusAverage (κ - η) u := by
  ext x
  let K (t : C(Torus basis, ℝ)) : C(Torus basis, ℝ) :=
    ⟨fun y => t (x - y), t.continuous.comp (continuous_const.sub continuous_id)⟩
  have hInt (t : C(Torus basis, ℝ)) :=
    integral_mul_continuousMap_integrable (L1.integrable_coeFn u) (K t)
  simp only [ContinuousMap.sub_apply, torusAverage_apply, mul_sub]
  exact (integral_sub (hInt κ) (hInt η)).symm

theorem norm_torusAverage_sub_kernel_le (κ η : C(Torus basis, ℝ))
    (u : Lp ℝ 1 (latticeProbability basis)) :
    ‖torusAverage κ u - torusAverage η u‖ ≤ ‖u‖ * ‖κ - η‖ := by
  rw [torusAverage_sub_kernel]
  exact (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (abs_torusAverage_le _ _)

set_option maxHeartbeats 1350000 in
/-- Averaging by a Fourier polynomial preserves its frequency polygon. -/
theorem LatticePolygon.torusAverage_mem_continuousRealFourierSpace (P : LatticePolygon basis)
    (κ : P.continuousRealFourierSpace) (u : Lp ℝ 1 (latticeProbability basis)) :
    torusAverage κ.val u ∈ P.continuousRealFourierSpace := by
  classical
  apply (P.mem_continuousRealFourierSpace_iff _).mpr
  let μ := latticeProbability basis
  let χ (z : P.latticePoints) : Torus basis → ℂ := torusCharacter basis z.val
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    ((P.mem_continuousRealFourierSpace_iff κ.val).mp κ.property)
  have hκ (x : Torus basis) : (κ.val x : ℂ) = ∑ z, c z * χ z x := by
    rw [← congrFun hc x]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, χ]
  let coeff (z : P.latticePoints) := ∫ y, c z * (u y : ℂ) * χ z (-y) ∂μ
  have hI (z : P.latticePoints) :
      Integrable (fun y => c z * (u y : ℂ) * χ z (-y)) μ := by
    have hUC : Integrable (fun y => (u y : ℂ)) μ :=
      Complex.ofRealCLM.integrable_comp (L1.integrable_coeFn u)
    have hX : Continuous (fun y => χ z (-y)) := (continuous_torusCharacter basis z.val).comp continuous_neg
    exact (hUC.const_mul _).mul_bdd hX.aestronglyMeasurable (Eventually.of_forall fun y =>
      le_of_eq (Circle.norm_coe (AddCircle.toCircle (torusPhase basis z.val (-y)))))
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨coeff, funext fun x => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ z, coeff z * χ z x) = (torusAverage κ.val u x : ℂ)
  rw [torusAverage_apply, ← integral_complex_ofReal]
  calc
    _ = ∑ z, ∫ y, χ z x * (c z * (u y : ℂ) * χ z (-y)) ∂μ := by
      apply Finset.sum_congr rfl
      intro z _
      rw [integral_const_mul, mul_comm]
    _ = ∫ y, ∑ z, χ z x * (c z * (u y : ℂ) * χ z (-y)) ∂μ :=
      (integral_finsetSum _ (fun z _ => (hI z).const_mul _)).symm
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change (∑ z, χ z x * (c z * (u y : ℂ) * χ z (-y))) = ((u y * κ.val (x - y) : ℝ) : ℂ)
      rw [Complex.ofReal_mul, hκ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      have hChar : χ z (x - y) = χ z x * χ z (-y) := by
        rw [sub_eq_add_neg]
        exact AddChar.map_add_eq_mul (torusCharacter basis z.val) x (-y)
      rw [hChar]
      ring

set_option maxHeartbeats 1100000 in
/-- A nonnegative normalized continuous kernel can be uniformly approximated
by nonnegative normalized Fourier kernels. -/
theorem exists_normalized_fourierKernel_norm_sub_lt (κ : C(Torus basis, ℝ))
    (hκ : ∀ x, 0 ≤ κ x) (hκ₁ : (∫ x, κ x ∂latticeProbability basis) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : LatticePolygon basis) (K : P.continuousRealFourierSpace),
      ‖K.val - κ‖ < ε ∧ (∀ x, 0 ≤ K.val x) ∧
        (∫ x, K.val x ∂latticeProbability basis) = 1 := by
  let μ := latticeProbability basis
  let I (f : C(Torus basis, ℝ)) := ∫ x, f x ∂μ
  have hI : Continuous I := by
    let L : C(Torus basis, ℝ) →L[ℝ] Lp ℝ 1 μ := ContinuousMap.toLp 1 μ ℝ
    have h : Continuous (fun f : C(Torus basis, ℝ) => ∫ x, L f x ∂μ) :=
      MeasureTheory.continuous_integral.comp L.continuous
    have he : (fun f => ∫ x, L f x ∂μ) = I :=
      funext fun f => integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ f)
    rw [← he]
    exact h
  have hIκ : I κ = 1 := hκ₁
  let N (f : C(Torus basis, ℝ)) := (I f)⁻¹ • f
  have hNI : ContinuousAt (fun f => (I f)⁻¹) κ :=
    hI.continuousAt.inv₀ (by rw [hIκ]; exact one_ne_zero)
  have hId : ContinuousAt (fun f : C(Torus basis, ℝ) => f) κ := continuousAt_id
  have hN : ContinuousAt N κ := hNI.smul hId
  have hNκ : N κ = κ := by simp [N, hIκ]
  obtain ⟨δ, hδ, hClose⟩ := Metric.continuousAt_iff.mp hN ε hε
  let t := δ / 3
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨g, hball, hg⟩ := (Metric.dense_iff.mp (dense_realFourierPolynomialAlgebra basis)) κ t ht
  let a : C(Torus basis, ℝ) := algebraMap ℝ C(Torus basis, ℝ) t
  let q := g + a
  have hD : ‖g - κ‖ < t := by simpa only [Metric.mem_ball, dist_eq_norm] using hball
  have hA (x : Torus basis) : a x = t := rfl
  have hQ (x : Torus basis) : 0 < q x := by
    have hx := ((g - κ).norm_coe_le_norm x).trans_lt hD
    change ‖g x - κ x‖ < t at hx
    rw [Real.norm_eq_abs, abs_lt] at hx
    change 0 < g x + a x
    rw [hA]
    linarith only [hx.1, hκ x]
  have hnA : ‖a‖ ≤ t := (ContinuousMap.norm_le _ ht.le).mpr fun x => by
    rw [hA, Real.norm_of_nonneg ht.le]
  have hqd : dist q κ < δ := by
    rw [dist_eq_norm, show q - κ = (g - κ) + a by dsimp [q]; abel]
    exact (norm_add_le _ _).trans_lt (by linarith only [hD, hnA, show t = δ / 3 from rfl, hδ])
  have hqI : 0 < I q :=
    integral_pos_of_integrable_nonneg_nonzero q.continuous
      (q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x => (hQ x).le) (x := 0) (hQ 0).ne'
  have hqF : q ∈ realFourierPolynomialAlgebra basis :=
    (realFourierPolynomialAlgebra basis).add_mem hg ((realFourierPolynomialAlgebra basis).algebraMap_mem t)
  have hNF : N q ∈ realFourierPolynomialAlgebra basis :=
    (realFourierPolynomialAlgebra basis).toSubmodule.smul_mem _ hqF
  obtain ⟨P, hP⟩ := exists_latticePolygon_of_realFourierPolynomial hNF
  refine ⟨P, ⟨N q, hP⟩, ?_, fun x => ?_, ?_⟩
  · have h := hClose hqd
    rwa [hNκ, dist_eq_norm] at h
  · change 0 ≤ (I q)⁻¹ * q x
    exact mul_nonneg (inv_nonneg.mpr hqI.le) (hQ x).le
  · change (∫ x, (I q)⁻¹ * q x ∂μ) = 1
    rw [integral_const_mul, ← show I q = ∫ x, q x ∂μ from rfl, inv_mul_cancel₀ hqI.ne']

end MinMax.FlatTorus
