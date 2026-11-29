import MinMax.FlatTorus.LoopMeasureEvaluation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Polar decomposition of plane-valued vector measures

The signed coordinate Radon–Nikodym derivatives assemble into a unit
density for the variation measure. This gives the sharp norm bound for
one-form evaluation.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X]

/-- A finite plane-valued vector measure has a measurable unit density
with respect to its variation. -/
theorem exists_planeVectorMeasure_polar (U : VectorMeasure X Plane) [IsFiniteMeasure U.variation] :
    ∃ g : X → Plane, Measurable g ∧ Integrable g U.variation ∧
      U.variation.withDensityᵥ g = U ∧ ∀ᵐ x ∂U.variation, ‖g x‖ = 1 := by
  let ν := U.variation
  let m (i : Fin 2) := vectorMeasureCoordinate U i
  let g (x : X) := WithLp.toLp 2 fun i => (m i).rnDeriv ν x
  have hg : Measurable g := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
    (Measurable.of_eval fun i => SignedMeasure.measurable_rnDeriv (m i) ν)
  have hgI : Integrable g ν := Integrable.of_eval_piLp fun i => SignedMeasure.integrable_rnDeriv (m i) ν
  have hm (i : Fin 2) : ν.withDensityᵥ (fun x => g x i) = m i := by
    apply SignedMeasure.withDensityᵥ_rnDeriv_eq
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
    exact (variation_vectorMeasureCoordinate_le U i).absolutelyContinuous
  have hD : ν.withDensityᵥ g = U := by
    apply VectorMeasure.ext
    intro s hs
    ext i
    rw [withDensityᵥ_apply hgI hs, eval_integral_piLp (fun i => (hgI.eval_piLp i).integrableOn),
      ← withDensityᵥ_apply (hgI.eval_piLp i) hs, hm i]
    exact vectorMeasureCoordinate_apply U i s
  have hν : ν.withDensity (fun x => ‖g x‖ₑ) = ν.withDensity 1 := by
    rw [← Measure.variation_withDensityᵥ hgI, hD, withDensity_one]
  have h1 := (withDensity_eq_iff_of_sigmaFinite hg.enorm.aemeasurable aemeasurable_const).mp hν
  refine ⟨g, hg, hgI, hD, ?_⟩
  filter_upwards [h1] with x hx
  change ‖g x‖ₑ = 1 at hx
  simpa only [toReal_enorm, ENNReal.toReal_one] using congrArg ENNReal.toReal hx

/-- Pairing a vector measure with a bounded measurable form agrees with
integrating the pointwise pairing against any measurable density. -/
theorem vectorMeasureOneFormEval_eq_integral_of_density {ν : Measure X}
    {U : VectorMeasure X Plane} {g : X → Plane} (hg : Measurable g) (hgI : Integrable g ν)
    (hU : ν.withDensityᵥ g = U) {ω : X → Plane →L[ℝ] ℝ} (hω : Measurable ω) {A : ℝ}
    (hA : ∀ x, ‖ω x‖ ≤ A) : vectorMeasureOneFormEval U ω = ∫ x, ω x (g x) ∂ν := by
  have hC (i : Fin 2) : ν.withDensityᵥ (fun x => g x i) = vectorMeasureCoordinate U i := by
    apply VectorMeasure.ext
    intro s hs
    rw [withDensityᵥ_apply (hgI.eval_piLp i) hs, vectorMeasureCoordinate_apply, ← hU,
      withDensityᵥ_apply hgI hs, eval_integral_piLp (fun j => (hgI.eval_piLp j).integrableOn)]
  have hM (i : Fin 2) : Measurable (fun x => ω x (coordinateVector i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).continuous.measurable.comp hω
  have hB (i : Fin 2) (x : X) : ‖ω x (coordinateVector i)‖ ≤ A :=
    ((ω x).le_opNorm (coordinateVector i)).trans (by simpa [coordinateVector] using hA x)
  have hInt (i : Fin 2) : Integrable (fun x => ω x (coordinateVector i) * g x i) ν :=
    (hgI.eval_piLp i).bdd_mul (hM i).aestronglyMeasurable (Eventually.of_forall (hB i))
  have he (i : Fin 2) : (∫ᵛ x, ω x (coordinateVector i) ∂<•vectorMeasureCoordinate U i) =
      ∫ x, ω x (coordinateVector i) * g x i ∂ν := by
    rw [← hC i]
    exact LatticePolygon.integral_signedDensity_of_bounded_measurable (hgI.eval_piLp i)
      ((PiLp.continuous_apply 2 _ i).measurable.comp hg) (hM i) (hB i)
  rw [vectorMeasureOneFormEval, he 0, he 1, ← integral_add (hInt 0) (hInt 1)]
  exact integral_congr_ae (Eventually.of_forall fun x => (oneForm_apply_eq_coordinate_sum (ω x) (g x)).symm)

/-- The operator norm bound on a one-form bounds its evaluation by that
constant times the total variation of the vector measure. -/
theorem abs_vectorMeasureOneFormEval_le (U : VectorMeasure X Plane) [IsFiniteMeasure U.variation]
    {ω : X → Plane →L[ℝ] ℝ} (hω : Measurable ω) {A : ℝ} (hA : ∀ x, ‖ω x‖ ≤ A) :
    |vectorMeasureOneFormEval U ω| ≤ A * U.variation.real univ := by
  obtain ⟨g, hg, hgI, hU, hgNorm⟩ := exists_planeVectorMeasure_polar U
  rw [vectorMeasureOneFormEval_eq_integral_of_density hg hgI hU hω hA, ← Real.norm_eq_abs, mul_comm A,
    ← smul_eq_mul, ← integral_const]
  apply norm_integral_le_of_norm_le (integrable_const _)
  filter_upwards [hgNorm] with x hx
  exact ((ω x).le_opNorm (g x)).trans (by rw [hx, mul_one]; exact hA x)

/-- A smooth regularization of the unit covector of a planar vector. -/
noncomputable def regularizedPlaneCovector (ε : ℝ) (v : Plane) : Plane →L[ℝ] ℝ :=
  (Real.sqrt (ε + ‖v‖ ^ 2))⁻¹ • innerSL ℝ v

theorem contDiff_regularizedPlaneCovector {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (regularizedPlaneCovector ε) := by
  have hPos (x : Plane) : 0 < ε + ‖x‖ ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg _)
  have hDen : ContDiff ℝ 1 (fun x : Plane => Real.sqrt (ε + ‖x‖ ^ 2)) :=
    (contDiff_const.add (contDiff_id.norm_sq (𝕜 := ℝ))).sqrt fun x => (hPos x).ne'
  exact (hDen.inv fun x => (Real.sqrt_pos.2 (hPos x)).ne').smul (innerSL ℝ).contDiff

theorem norm_regularizedPlaneCovector_le_one {ε : ℝ} (hε : 0 < ε) (v : Plane) :
    ‖regularizedPlaneCovector ε v‖ ≤ 1 := by
  have hDen : 0 < Real.sqrt (ε + ‖v‖ ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg hε (sq_nonneg _))
  rw [regularizedPlaneCovector, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_inv, abs_of_pos hDen,
    inv_mul_eq_div]
  exact (div_le_one hDen).2 (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left hε.le))

/-- Approximation of the polar density almost everywhere gives norm-one
test actions converging to the total variation. -/
theorem tendsto_oneFormEval_regularizedPlaneCovector (U : VectorMeasure X Plane)
    [IsFiniteMeasure U.variation] {g : X → Plane} (hg : Measurable g) (hgI : Integrable g U.variation)
    (hU : U.variation.withDensityᵥ g = U) (hgn : ∀ᵐ x ∂U.variation, ‖g x‖ = 1)
    {f : ℕ → X → Plane} (hf : ∀ n, Measurable (f n))
    (hF : ∀ᵐ x ∂U.variation, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n : ℕ => vectorMeasureOneFormEval U (fun x => regularizedPlaneCovector (1 / ((n : ℝ) + 1)) (f n x)))
      atTop (𝓝 (U.variation.real univ)) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ω (n : ℕ) (x : X) := regularizedPlaneCovector (ε n) (f n x)
  have hω (n : ℕ) : Measurable (ω n) := (contDiff_regularizedPlaneCovector (hε n)).continuous.measurable.comp (hf n)
  have hω₁ (n : ℕ) (x : X) : ‖ω n x‖ ≤ 1 := norm_regularizedPlaneCovector_le_one (hε n) _
  have hPoint : ∀ᵐ x ∂U.variation, Tendsto (fun n => ω n x (g x)) atTop (𝓝 1) := by
    filter_upwards [hF, hgn] with x hx hnx
    have hNorm : Tendsto (fun n => ‖f n x‖ ^ 2) atTop (𝓝 1) := by
      simpa only [hnx, one_pow] using hx.norm.pow 2
    have hAdd : Tendsto (fun n => ε n + ‖f n x‖ ^ 2) atTop (𝓝 1) := by
      simpa only [zero_add] using hεlim.add hNorm
    have hDen : Tendsto (fun n => Real.sqrt (ε n + ‖f n x‖ ^ 2)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hAdd
    have hInner : Tendsto (fun n => inner ℝ (f n x) (g x)) atTop (𝓝 1) := by
      have hc : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)) := tendsto_const_nhds
      simpa only [real_inner_self_eq_norm_sq, hnx, one_pow] using hx.inner (𝕜 := ℝ) hc
    change Tendsto (fun n => (Real.sqrt (ε n + ‖f n x‖ ^ 2))⁻¹ * inner ℝ (f n x) (g x)) atTop (𝓝 1)
    simpa only [inv_one, one_mul] using (hDen.inv₀ one_ne_zero).mul hInner
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun x => ω n x (g x)) U.variation :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hω n).aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have hDom (n : ℕ) : ∀ᵐ x ∂U.variation, ‖ω n x (g x)‖ ≤ (1 : ℝ) := by
    filter_upwards [hgn] with x hx
    exact ((ω n x).le_opNorm (g x)).trans (by rw [hx, mul_one]; exact hω₁ n x)
  have hlim := tendsto_integral_of_dominated_convergence (μ := U.variation) (fun _ => (1 : ℝ))
    hMeas (integrable_const _) hDom hPoint
  have hValue (n : ℕ) : vectorMeasureOneFormEval U (ω n) = ∫ x, ω n x (g x) ∂U.variation :=
    vectorMeasureOneFormEval_eq_integral_of_density hg hgI hU (hω n) (hω₁ n)
  change Tendsto (fun n => vectorMeasureOneFormEval U (ω n)) atTop (𝓝 (U.variation.real univ))
  simpa only [hValue, integral_const, smul_eq_mul, mul_one] using hlim

set_option maxHeartbeats 750000 in
/-- Bounded compactly supported smooth forms determine the variation of a
finite plane-valued measure on the plane. -/
theorem planeVectorMeasure_variation_le_of_smooth_tests (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] {B : ℝ}
    (hB : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∀ p, ‖ω p‖ ≤ 1) → |vectorMeasureOneFormEval U ω| ≤ B) : U.variation.real univ ≤ B := by
  let ν := U.variation
  obtain ⟨g, hg, hgI, hU, hgn⟩ := exists_planeVectorMeasure_polar U
  let G := (memLp_one_iff_integrable.mpr hgI).toLp g
  have hG : (⇑G : Plane → Plane) =ᵐ[ν] g := MemLp.coeFn_toLp _
  obtain ⟨v, hvSmooth, hv⟩ := mem_closure_iff_seq_limit.mp
    ((Lp.dense_hasCompactSupport_contDiff (E := Plane) (F := Plane) (μ := ν) (p := 1) (by simp)) G)
  choose f hf hfc hfd using hvSmooth
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hFA : ∀ᵐ x ∂ν, ∀ n, v (k n) x = f (k n) x := ae_all_iff.mpr fun n => hf (k n)
  have hF : ∀ᵐ x ∂ν, Tendsto (fun n => f (k n) x) atTop (𝓝 (g x)) := by
    filter_upwards [hk, hG, hFA] with x hx hxG hxF
    have hEq : (fun n => v (k n) x) = fun n => f (k n) x := funext hxF
    rwa [hEq, hxG] at hx
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let ω (n : ℕ) (x : Plane) := regularizedPlaneCovector (ε n) (f (k n) x)
  have hω (n : ℕ) : ContDiff ℝ 1 (ω n) := (contDiff_regularizedPlaneCovector (hε n)).comp
    ((hfd _).of_le (by simp))
  have hωS (n : ℕ) : HasCompactSupport (ω n) :=
    (hfc (k n)).comp_left (g := regularizedPlaneCovector (ε n)) (by simp [regularizedPlaneCovector])
  have hω₁ (n : ℕ) (x : Plane) : ‖ω n x‖ ≤ 1 := norm_regularizedPlaneCovector_le_one (hε n) _
  have hlim : Tendsto (fun n => vectorMeasureOneFormEval U (ω n)) atTop (𝓝 (U.variation.real univ)) :=
    tendsto_oneFormEval_regularizedPlaneCovector U hg hgI hU hgn
      (fun n => (hfd (k n)).continuous.measurable) hF
  exact le_of_tendsto hlim (Eventually.of_forall fun n =>
    (le_abs_self _).trans (hB (ω n) (hω n) (hωS n) (hω₁ n)))

/-- Compactly supported smooth one-forms separate finite vector measures on the plane. -/
theorem planeVectorMeasure_ext_of_smooth_tests {U V : VectorMeasure Plane Plane}
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (h : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      vectorMeasureOneFormEval U ω = vectorMeasureOneFormEval V ω) : U = V := by
  have : IsFiniteMeasure (-V).variation := by
    rw [VectorMeasure.variation_neg]
    infer_instance
  let : IsFiniteMeasure (U - V).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hMass : (U - V).variation.real univ ≤ 0 := by
    apply planeVectorMeasure_variation_le_of_smooth_tests
    intro ω hω hωS hω₁
    rw [sub_eq_add_neg, vectorMeasureOneFormEval_add U (-V) hω.continuous.measurable hω₁,
      vectorMeasureOneFormEval_neg, h ω hω hωS, add_neg_cancel, abs_zero]
  have hz : (U - V).variation univ = 0 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, ENNReal.ofReal_eq_zero]
    exact hMass
  exact sub_eq_zero.mp (VectorMeasure.variation_eq_zero.mp (Measure.measure_univ_eq_zero.mp hz))

/-- Variation is lower semicontinuous along weak convergence on smooth
compactly supported one-forms with convergent upper mass bounds. -/
theorem planeVectorMeasure_variation_le_of_weak_convergence
    (U : ℕ → VectorMeasure Plane Plane) (V : VectorMeasure Plane Plane)
    [∀ n, IsFiniteMeasure (U n).variation] [IsFiniteMeasure V.variation]
    {B : ℕ → ℝ} {b : ℝ} (hB : ∀ n, (U n).variation.real univ ≤ B n) (hLim : Tendsto B atTop (𝓝 b))
    (hWeak : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    V.variation.real univ ≤ b := by
  apply planeVectorMeasure_variation_le_of_smooth_tests V
  intro ω hω hωS hω₁
  apply le_of_tendsto_of_tendsto' (hWeak ω hω hωS).abs hLim
  intro n
  exact ((abs_vectorMeasureOneFormEval_le (U n) hω.continuous.measurable hω₁).trans_eq (one_mul _)).trans (hB n)

end MinMax.FlatTorus
