import MinMax.FlatTorus.PlanarLipschitzTestSmoothing
import MinMax.FlatTorus.PlanarMetricAreaCurrentStokes
import MinMax.FlatTorus.TorusDensityProjection
import MinMax.FlatTorus.TorusRectifiableMetricCurrent
import MinMax.FlatTorus.TorusLatticeReference
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Top-dimensional metric currents on flat tori

Planar normalized convolution preserves lattice periodicity, so it gives
smooth torus approximants whose derivatives converge almost everywhere.  This
module uses those approximants to define the top-dimensional action of an
arbitrary `L¹` torus density and compare its boundary with an intrinsic metric
one-current.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology
open MinMax.MetricCurrent
open scoped Convolution ContDiff ENNReal NNReal RealInnerProductSpace

variable {basis : LatticeBasis}

private noncomputable def torusLipschitzLift
    (f : LipschitzTest (Torus basis)) : LipschitzTest Plane :=
  f.comp (fun p : Plane => (p : Torus basis)) (lipschitzWith_torusProjection basis)

@[simp] private theorem torusLipschitzLift_apply
    (f : LipschitzTest (Torus basis)) (p : Plane) :
    torusLipschitzLift f p = f (p : Torus basis) :=
  rfl

@[simp] private theorem torusLipschitzLift_lipschitzConstant
    (f : LipschitzTest (Torus basis)) :
    (torusLipschitzLift f).lipschitzConstant = f.lipschitzConstant := by
  simp [torusLipschitzLift, LipschitzTest.comp]

private noncomputable def torusSmoothingRadius (n : ℕ) : ℝ :=
  1 / (n + 1 : ℝ)

private theorem torusSmoothingRadius_pos (n : ℕ) : 0 < torusSmoothingRadius n := by
  dsimp [torusSmoothingRadius]
  positivity

private noncomputable def torusSmoothingBump (n : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨torusSmoothingRadius n / 2, torusSmoothingRadius n,
    half_pos (torusSmoothingRadius_pos n), half_lt_self (torusSmoothingRadius_pos n)⟩

private noncomputable def torusSmoothLift
    (f : LipschitzTest (Torus basis)) (n : ℕ) : LipschitzTest Plane :=
  ⟨smoothPlaneLipschitzTest (torusSmoothingBump n) (torusLipschitzLift f),
    f.lipschitzConstant, by
      simpa only [torusLipschitzLift_lipschitzConstant] using
        lipschitzWith_smoothPlaneLipschitzTest
          (torusSmoothingBump n) (torusLipschitzLift f)⟩

@[simp] private theorem torusSmoothLift_lipschitzConstant
    (f : LipschitzTest (Torus basis)) (n : ℕ) :
    (torusSmoothLift f n).lipschitzConstant = f.lipschitzConstant :=
  rfl

private theorem torusSmoothLift_eq_of_coe_eq
    (f : LipschitzTest (Torus basis)) (n : ℕ) {p q : Plane}
    (h : (p : Torus basis) = (q : Torus basis)) :
    torusSmoothLift f n p = torusSmoothLift f n q := by
  change (∫ t, (torusSmoothingBump n).normed volume t •
      f ((p - t : Plane) : Torus basis)) =
    ∫ t, (torusSmoothingBump n).normed volume t •
      f ((q - t : Plane) : Torus basis)
  apply integral_congr_ae
  filter_upwards [] with t
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, h]

private noncomputable def torusSmoothFunction
    (f : LipschitzTest (Torus basis)) (n : ℕ) : Torus basis → ℝ :=
  Quotient.lift (torusSmoothLift f n)
    (fun _p _q h => torusSmoothLift_eq_of_coe_eq f n (Quotient.sound h))

@[simp] private theorem torusSmoothFunction_coe
    (f : LipschitzTest (Torus basis)) (n : ℕ) (p : Plane) :
    torusSmoothFunction f n (p : Torus basis) = torusSmoothLift f n p :=
  rfl

private theorem continuous_torusSmoothFunction
    (f : LipschitzTest (Torus basis)) (n : ℕ) :
    Continuous (torusSmoothFunction f n) := by
  apply (QuotientAddGroup.isQuotientMap_mk
    (lattice basis).toAddSubgroup).continuous_iff.mpr
  simpa only [Function.comp_def, torusSmoothFunction_coe] using
    (torusSmoothLift f n).lipschitzWith.continuous

/-- The explicit periodic mollification of a torus Lipschitz test. -/
noncomputable def torusSmoothApproximation
    (f : LipschitzTest (Torus basis)) (n : ℕ) : LipschitzTest (Torus basis) where
  toFun := torusSmoothFunction f n
  lipschitzConstant := f.lipschitzConstant
  lipschitzWith := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    by_cases hK : f.lipschitzConstant = 0
    · obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hLip := (torusSmoothLift f n).lipschitzWith.dist_le_mul p q
      simpa only [torusSmoothFunction_coe, torusSmoothLift_lipschitzConstant,
        hK, NNReal.coe_zero, zero_mul] using hLip
    · have hK' : 0 < (f.lipschitzConstant : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
      rw [show dist x y = ‖x - y‖ from dist_eq_norm _ _, mul_comm]
      apply (div_le_iff₀ hK').mp
      apply (QuotientAddGroup.le_norm_iff (x := x - y)).mpr
      intro v hv
      apply (div_le_iff₀ hK').mpr
      obtain ⟨p, hp⟩ := QuotientAddGroup.mk_surjective y
      have hpx : ((v + p : Plane) : Torus basis) = x := by
        rw [QuotientAddGroup.mk_add, hv, hp, sub_add_cancel]
      have hLip := (torusSmoothLift f n).lipschitzWith.dist_le_mul (v + p) p
      rw [← hpx, ← hp]
      simpa only [torusSmoothFunction_coe, torusSmoothLift_lipschitzConstant,
        dist_eq_norm, add_sub_cancel_right, mul_comm] using hLip

@[simp] theorem torusSmoothApproximation_coe
    (f : LipschitzTest (Torus basis)) (n : ℕ) (p : Plane) :
    torusSmoothApproximation f n (p : Torus basis) = torusSmoothLift f n p :=
  rfl

theorem contDiff_torusSmoothApproximation
    (f : LipschitzTest (Torus basis)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : Plane => torusSmoothApproximation f n (p : Torus basis)) := by
  change ContDiff ℝ ∞
    (smoothPlaneLipschitzTest (torusSmoothingBump n) (torusLipschitzLift f))
  exact (torusSmoothingBump n).hasCompactSupport_normed.contDiff_convolution_left _
    (torusSmoothingBump n).contDiff_normed
    (torusLipschitzLift f).lipschitzWith.continuous.locallyIntegrable

private theorem ae_tendsto_fderiv_torusSmoothLift
    (f : LipschitzTest (Torus basis)) :
    ∀ᵐ x ∂(volume : Measure Plane),
      Tendsto (fun n => fderiv ℝ (torusSmoothLift f n) x) atTop
        (𝓝 (fderiv ℝ (torusLipschitzLift f) x)) := by
  let F := torusLipschitzLift f
  have hd : LocallyIntegrable (fderiv ℝ F) volume :=
    (continuous_const (y := (F.lipschitzConstant : ℝ))).locallyIntegrable.mono
      (measurable_fderiv ℝ F).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_of_nonneg F.lipschitzConstant.coe_nonneg] using
          norm_fderiv_le_of_lipschitz (x₀ := x) ℝ F.lipschitzWith)
  have hR : Tendsto torusSmoothingRadius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall torusSmoothingRadius_pos⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hd 1] with x hx
  have hAvg := hx (fun _ : ℕ => x) torusSmoothingRadius hR
    (Eventually.of_forall fun n =>
      mem_closedBall_self (by linarith [torusSmoothingRadius_pos n]))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun n => 2 ^ Module.finrank ℝ Plane *
      ⨍ y in closedBall x (torusSmoothingRadius n),
        ‖fderiv ℝ F y - fderiv ℝ F x‖) (fun n => ?_) ?_
  · rw [dist_eq_norm]
    exact norm_fderiv_smoothPlaneLipschitzTest_sub_le_average
      (torusSmoothingBump n) (by
        dsimp [torusSmoothingBump]
        linarith [torusSmoothingRadius_pos n]) F x
  · simpa only [mul_zero] using
      hAvg.const_mul (2 ^ Module.finrank ℝ Plane)

/-- Every torus Lipschitz scalar test has smooth periodic approximants with
the same recorded Lipschitz constant, uniform convergence, and almost-everywhere
convergence of the derivatives of their periodic lifts. -/
theorem exists_smoothTorusLipschitzTest_approximation_aeDerivative
    (f : LipschitzTest (Torus basis)) :
    ∃ g : ℕ → LipschitzTest (Torus basis),
      (∀ n, ContDiff ℝ ∞ (fun p : Plane => g n (p : Torus basis))) ∧
      (∀ n, (g n).lipschitzConstant = f.lipschitzConstant) ∧
      (∀ᵐ q ∂latticeArea basis,
        Tendsto (fun n => testDerivative (g n) q) atTop
          (𝓝 (testDerivative f q))) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ n q, dist (g n q) (f q) ≤ ε n := by
  let g := torusSmoothApproximation f
  refine ⟨g, contDiff_torusSmoothApproximation f, fun _ => rfl, ?_, ?_⟩
  · filter_upwards [ae_torusFractionalLift_all_lattice_translates
      (basis := basis) (ae_tendsto_fderiv_torusSmoothLift f)] with q hq
    have h := hq (0 : lattice basis)
    change Tendsto (fun n => fderiv ℝ (torusSmoothLift f n)
      ((0 : Plane) + torusFractionalLift basis q)) atTop
      (𝓝 (fderiv ℝ (torusLipschitzLift f)
        ((0 : Plane) + torusFractionalLift basis q))) at h
    rw [zero_add] at h
    rw [← coe_torusFractionalLift basis q]
    simp only [g, testDerivative_coe, torusSmoothApproximation_coe]
    change Tendsto (fun n => fderiv ℝ (torusSmoothLift f n)
      (torusFractionalLift basis q)) atTop
      (𝓝 (fderiv ℝ (torusLipschitzLift f)
        (torusFractionalLift basis q)))
    exact h
  · refine ⟨fun n => (f.lipschitzConstant : ℝ) * torusSmoothingRadius n,
      fun n => mul_nonneg f.lipschitzConstant.coe_nonneg
        (torusSmoothingRadius_pos n).le, ?_, ?_⟩
    · simpa [torusSmoothingRadius] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
          (f.lipschitzConstant : ℝ)
    · intro n q
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
      simpa [g, torusSmoothApproximation, torusSmoothLift,
        torusSmoothingBump] using
        dist_smoothPlaneLipschitzTest_le
          (torusSmoothingBump n) (torusLipschitzLift f) p

end MinMax.FlatTorus
