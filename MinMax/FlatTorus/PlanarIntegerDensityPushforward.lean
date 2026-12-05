import MinMax.FlatTorus.PlanarIntegerDensityJacobianTransport
import MinMax.FlatTorus.PlanarLipschitzJacobianPartition
import MinMax.VolumeSpectrum.IntegralTestDuality
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! # Integer planar multiplicities under arbitrary Lipschitz pushforward -/

namespace MinMax.MetricCurrent

open Filter FlatTorus Function MeasureTheory Set
open scoped ENNReal NNReal

private theorem norm_planarDensityTest_le (f : Plane → ℝ) (π ρ : LipschitzTest Plane) {B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B) (x : Plane) :
    ‖f x * planeWedge (fderiv ℝ π x) (fderiv ℝ ρ x)‖ ≤
      B * ((π.lipschitzConstant : ℝ) * ρ.lipschitzConstant) := by
  rw [norm_mul, Real.norm_eq_abs (planeWedge _ _)]
  have hw := (abs_planeWedge_le (fderiv ℝ π x) (fderiv ℝ ρ x)).trans
    (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ π.lipschitzWith)
      (norm_fderiv_le_of_lipschitz ℝ ρ.lipschitzWith) (norm_nonneg _) π.lipschitzConstant.coe_nonneg)
  exact mul_le_mul (hf x) hw (abs_nonneg _) ((norm_nonneg _).trans (hf x))

private theorem measurable_planarDensityTest {f : Plane → ℝ} (hf : Measurable f) (π ρ : LipschitzTest Plane) :
    Measurable (fun x => f x * planeWedge (fderiv ℝ π x) (fderiv ℝ ρ x)) := by
  apply hf.mul
  unfold planeWedge
  exact ((measurable_fderiv_apply_const ℝ π _).mul (measurable_fderiv_apply_const ℝ ρ _)).sub
    ((measurable_fderiv_apply_const ℝ π _).mul (measurable_fderiv_apply_const ℝ ρ _))

/-- An integrable integer planar density pushed through any Lipschitz map
to the plane again has integer multiplicity. The total absolute multiplicity
is bounded by the square of the Lipschitz constant times the original mass. -/
theorem exists_integerDensity_planarLipschitz_pushforward
    (φ : Plane → Plane) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {S : Set Plane} (hS : MeasurableSet S) (u : Plane → ℝ) (huMeas : Measurable u)
    (hu : IntegrableOn u S volume)
    (huInt : ∀ᵐ x ∂(volume : Measure Plane).restrict S, ∃ k : ℤ, u x = k) :
    ∃ v : Lp ℝ 1 (volume : Measure Plane),
      (∀ᵐ y ∂(volume : Measure Plane), ∃ k : ℤ, v y = k) ∧
      ‖v‖ ≤ (K : ℝ) ^ 2 * ∫ x in S, |u x| ∧
      ∀ (f : Plane → ℝ) (π ρ : LipschitzTest Plane) (B : ℝ), Measurable f → (∀ x, ‖f x‖ ≤ B) →
        (∫ y, v y * f y * planeWedge (fderiv ℝ π y) (fderiv ℝ ρ y)) =
          ∫ x in S, u x * f (φ x) * planeWedge (fderiv ℝ (π ∘ φ) x) (fderiv ℝ (ρ ∘ φ) x) := by
  classical
  obtain ⟨D, hD, hDis, hCover, hInj⟩ := exists_injective_borel_partition_of_nonzero_planar_jacobian φ S hS
  have hUAbs : IntegrableOn (fun x => |u x|) S volume := hu.abs
  have hPartSub : (⋃ n, D n) ⊆ S := hCover.symm ▸ inter_subset_left
  have hSub (n : ℕ) : D n ⊆ S ∩ {x | (fderiv ℝ φ x).det ≠ 0} :=
    hCover ▸ subset_iUnion D n
  have hMassSum : Summable fun n => (K : ℝ) ^ 2 * ∫ x in D n, |u x| := by
    have hs := hasSum_integral_iUnion hD hDis (hUAbs.mono_set hPartSub)
    exact (hs.mul_left ((K : ℝ) ^ 2)).summable
  choose v hvM hvI hvInt hvOff hvSign hvMass using fun n =>
    exists_planar_integerDensity_of_injective_nonzero_jacobian φ hφ (hD n) (hInj n)
      (fun x hx => (hSub n hx).2) u huMeas (hu.mono_set (fun _ hx => (hSub n hx).1))
      (ae_mono (Measure.restrict_mono (fun _ hx => (hSub n hx).1) le_rfl) huInt)
  let V (n : ℕ) : Lp ℝ 1 (volume : Measure Plane) := (hvI n).toL1 (v n)
  have hVAE (n : ℕ) : (V n : Plane → ℝ) =ᵐ[volume] v n := (hvI n).coeFn_toL1
  have hVN (n : ℕ) : ‖V n‖ ≤ (K : ℝ) ^ 2 * ∫ x in D n, |u x| := by
    rw [L1.norm_eq_integral_norm]
    refine Eq.trans_le (integral_congr_ae ?_) (hvMass n)
    filter_upwards [hVAE n] with x hx
    rw [hx, Real.norm_eq_abs]
  have hSumNorm : Summable fun n => ‖V n‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hVN hMassSum
  have hSum : Summable V := Summable.of_norm hSumNorm
  let W := ∑' n, V n
  have hPoint := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hSumNorm)
  refine ⟨W, ?_, ?_, ?_⟩
  · filter_upwards [hPoint, ae_all_iff.mpr hVAE, ae_all_iff.mpr hvInt] with x hx hV hInt
    choose k hk using hInt
    have hPartial (m : ℕ) : (∑ n ∈ Finset.range m, V n x) ∈ range ((↑) : ℤ → ℝ) :=
      ⟨∑ n ∈ Finset.range m, k n, by simp only [hV, hk, Int.cast_sum]⟩
    obtain ⟨j, hj⟩ := Real.isClosed_range_intCast.mem_of_tendsto hx.tendsto_sum_nat (Eventually.of_forall hPartial)
    exact ⟨j, hj.symm⟩
  · refine (norm_tsum_le_tsum_norm hSumNorm).trans ?_
    refine (hSumNorm.tsum_le_tsum hVN hMassSum).trans ?_
    rw [tsum_mul_left, ← integral_iUnion hD hDis (hUAbs.mono_set hPartSub)]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hUAbs (Eventually.of_forall fun x => abs_nonneg _)
      (Eventually.of_forall fun x hx => (show x ∈ S ∩ {y | (fderiv ℝ φ y).det ≠ 0} from hCover ▸ hx).1))
      (sq_nonneg _)
  · intro f π ρ B hfM hf
    let H (x : Plane) := f x * planeWedge (fderiv ℝ π x) (fderiv ℝ ρ x)
    let Λ := integralAgainstBoundedTest volume H (measurable_planarDensityTest hfM π ρ).aestronglyMeasurable
      (Eventually.of_forall (norm_planarDensityTest_le f π ρ hf))
    have hEval (z : Lp ℝ 1 (volume : Measure Plane)) :
        Λ z = ∫ y, z y * f y * planeWedge (fderiv ℝ π y) (fderiv ℝ ρ y) := by
      rw [integralAgainstBoundedTest_apply]
      apply integral_congr_ae
      filter_upwards [] with x
      exact (mul_assoc _ _ _).symm
    let I (x : Plane) := u x * f (φ x) * planeWedge (fderiv ℝ (π ∘ φ) x) (fderiv ℝ (ρ ∘ φ) x)
    have hI : IntegrableOn I S volume := by
      have hBound (x : Plane) : ‖(f ∘ φ) x * planeWedge (fderiv ℝ (π.comp φ hφ) x)
            (fderiv ℝ (ρ.comp φ hφ) x)‖ ≤
          B * ((((π.comp φ hφ).lipschitzConstant : ℝ) * (ρ.comp φ hφ).lipschitzConstant)) :=
        norm_planarDensityTest_le (f ∘ φ) (π.comp φ hφ) (ρ.comp φ hφ) (fun x => hf (φ x)) x
      exact (hu.mul_bdd (measurable_planarDensityTest (hfM.comp hφ.continuous.measurable) (π.comp φ hφ)
        (ρ.comp φ hφ)).aestronglyMeasurable (Eventually.of_forall hBound)).congr
        (Eventually.of_forall fun _ => (mul_assoc _ _ _).symm)
    have hIntegrals := hasSum_integral_iUnion hD hDis (hI.mono_set (hCover.symm ▸ inter_subset_left))
    have hPiece (n : ℕ) : Λ (V n) = ∫ x in D n, I x := by
      rw [hEval]
      have hSame : (∫ y, V n y * f y * planeWedge (fderiv ℝ π y) (fderiv ℝ ρ y)) =
          ∫ y, v n y * f y * planeWedge (fderiv ℝ π y) (fderiv ℝ ρ y) := by
        apply integral_congr_ae
        filter_upwards [hVAE n] with x h
        exact congrArg (fun z => z * f x * planeWedge (fderiv ℝ π x) (fderiv ℝ ρ x)) h
      rw [hSame]
      exact integral_planarDensity_eq_pushforward_of_injective_nonzero_jacobian φ hφ (hD n) (hInj n)
        (fun x hx => (hSub n hx).2) u (v n) (hvOff n) (hvSign n) f π ρ
    have hZero : ∀ᵐ x ∂(volume : Measure Plane).restrict S, x ∉ ⋃ n, D n → I x = 0 := by
      filter_upwards [ae_restrict_of_ae (hφ.ae_differentiableAt (μ := volume)), ae_restrict_mem hS] with x hx hxS hNo
      have hDet : (fderiv ℝ φ x).det = 0 := by
        by_contra h
        exact hNo (hCover.symm ▸ ⟨hxS, h⟩)
      simp only [I, planeWedge_fderiv_lipschitz_comp_eq_zero_of_det_eq_zero φ π ρ hx hDet, mul_zero]
    have hWhole : (∫ x in ⋃ n, D n, I x) = ∫ x in S, I x := by
      have hm := MeasurableSet.iUnion hD
      rw [show (volume : Measure Plane).restrict (⋃ n, D n) = ((volume : Measure Plane).restrict S).restrict (⋃ n, D n) by
        rw [Measure.restrict_restrict hm, inter_eq_left.mpr (hCover.symm ▸ inter_subset_left)]]
      exact setIntegral_eq_integral_of_ae_compl_eq_zero hZero
    rw [← hEval]
    exact (((hSum.hasSum.map Λ Λ.continuous).congr_fun (fun n => (hPiece n).symm)).unique hIntegrals).trans hWhole

end MinMax.MetricCurrent
