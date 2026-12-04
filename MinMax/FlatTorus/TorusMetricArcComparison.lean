import MinMax.FlatTorus.MetricCurrentArcRestriction
import MinMax.FlatTorus.PlanarMetricAreaCurrentStokes
import MinMax.FlatTorus.LoopMeasureEvaluation
import MinMax.FlatTorus.TorusMetricSmoothTests
import MinMax.FlatTorus.TorusArcSubdivision

/-! # Metric test actions and smooth one-form evaluation along torus arcs -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- On smooth coordinate tests, metric differentiation along a Lipschitz
torus path agrees almost everywhere with applying the smooth differential
to the velocity in the covering plane. -/
theorem ae_deriv_torusMetricPath_eq_testDerivative_velocity (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (π : C(Torus basis, ℝ)) (hπ : ContDiff ℝ 1 (fun p : Plane => π (p : Torus basis))) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      deriv (π ∘ extendUnitIntervalCurve γ) t =
        testDerivative π (γ.extend t) (planePathVelocity (liftTorusPath basis x γ hx) t) := by
  let F := liftTorusPath basis x γ hx
  let P (p : Plane) := π (p : Torus basis)
  have hProj (t : ℝ) : ((pathExtension F t : Plane) : Torus basis) = extendUnitIntervalCurve γ t :=
    congrFun (liftTorusPath_lifts basis x γ hx) (projIcc 0 1 zero_le_one t)
  have hFun : π ∘ extendUnitIntervalCurve γ = P ∘ pathExtension F := by
    funext t
    exact (congrArg (fun q : Torus basis => π q) (hProj t)).symm
  have hVel := ae_hasDerivAt_planePathVelocity (lipschitzWith_liftTorusPath basis x γ hx hγ)
  filter_upwards [hVel] with t ht
  have hd := ((hπ.differentiable one_ne_zero (pathExtension F t)).hasFDerivAt.comp_hasDerivAt t ht).deriv
  rw [hFun, hd, ← show ((pathExtension F t : Plane) : Torus basis) = γ.extend t from hProj t,
    testDerivative_coe]

/-- On smooth coordinate tests the metric action of a restricted Lipschitz
torus arc is the velocity integral over its selected measurable parameters. -/
theorem restrictedArcMetricOneCurrent_torus_action_eq_velocity
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : ℝ≥0} (hγ : LipschitzWith K γ) (S : Set ℝ) (hS : MeasurableSet S)
    (f π : LipschitzTest (Torus basis)) (hπ : ContDiff ℝ 1 (fun p : Plane => π (p : Torus basis))) :
    let πC : C(Torus basis, ℝ) := ⟨π, π.lipschitzWith.continuous⟩
    (restrictedArcMetricOneCurrent γ hγ S hS).action f π =
      ∫ t in Ioc (0 : ℝ) 1 ∩ S, f (γ.extend t) *
        testDerivative πC (γ.extend t) (planePathVelocity (liftTorusPath basis x γ hx) t) := by
  dsimp only
  rw [restrictedArcMetricOneCurrent_action]
  apply integral_congr_ae
  have h := ae_deriv_torusMetricPath_eq_testDerivative_velocity x γ hx hγ
    (⟨π, π.lipschitzWith.continuous⟩ : C(Torus basis, ℝ)) hπ
  filter_upwards [h.filter_mono (ae_mono (Measure.restrict_le_self (s := Ioc (0 : ℝ) 1 ∩ S)))] with t ht
  exact congrArg (f (γ.extend t) * ·) ht

/-- The metric action of a restricted torus arc is controlled by its actual
velocity, including at parameters where that velocity vanishes. -/
theorem abs_restrictedArcMetricOneCurrent_torus_action_le_velocity
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : ℝ≥0} (hγ : LipschitzWith K γ) (S : Set ℝ) (hS : MeasurableSet S)
    (f π : LipschitzTest (Torus basis)) :
    |(restrictedArcMetricOneCurrent γ hγ S hS).action f π| ≤
      (π.lipschitzConstant : ℝ) *
        ∫ t in Ioc (0 : ℝ) 1 ∩ S, |f (γ.extend t)| *
          ‖planePathVelocity (liftTorusPath basis x γ hx) t‖ := by
  let T := restrictedArcMetricOneCurrent γ hγ S hS
  let v := planePathVelocity (liftTorusPath basis x γ hx)
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1 ∩ S)
  let m := ∫ t, |f (γ.extend t)| * ‖v t‖ ∂μ
  have hv : Integrable v μ := by
    dsimp [μ]
    rw [inter_comm (Ioc (0 : ℝ) 1) S, ← Measure.restrict_restrict hS]
    exact (integrable_planePathVelocity (lipschitzWith_liftTorusPath basis x γ hx hγ)).restrict
  let fC : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  have hMass : Integrable (fun t => |f (γ.extend t)| * ‖v t‖) μ := by
    have hfc : AEStronglyMeasurable (fun t => |f (γ.extend t)|) μ :=
      (f.lipschitzWith.continuous.comp γ.extend.continuous).abs.aestronglyMeasurable
    have hBdd : ∀ᵐ t ∂μ, ‖|f (γ.extend t)|‖ ≤ ‖fC‖ :=
      Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
        exact fC.norm_coe_le_norm (γ.extend t)
    exact (hv.norm.mul_bdd hfc hBdd).congr (Eventually.of_forall fun t => mul_comm _ _)
  have hSmooth (ρ : LipschitzTest (Torus basis))
      (hρ : ContDiff ℝ 1 (fun p : Plane => ρ (p : Torus basis))) :
      |T.action f ρ| ≤ (ρ.lipschitzConstant : ℝ) * m := by
    rw [show T.action f ρ = _ from restrictedArcMetricOneCurrent_torus_action_eq_velocity x γ hx hγ S hS f ρ hρ]
    let ρC : C(Torus basis, ℝ) := ⟨ρ, ρ.lipschitzWith.continuous⟩
    have hρLip : LipschitzWith ρ.lipschitzConstant (fun p : Plane => ρ (p : Torus basis)) := by
      change LipschitzWith ρ.lipschitzConstant (ρ.toFun ∘ fun p : Plane => (p : Torus basis))
      simpa only [mul_one] using ρ.lipschitzWith.comp (lipschitzWith_torusProjection basis)
    have hD (q : Torus basis) : ‖testDerivative ρC q‖ ≤ (ρ.lipschitzConstant : ℝ) := by
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [testDerivative_coe]
      exact norm_fderiv_le_of_lipschitz ℝ hρLip
    rw [← Real.norm_eq_abs, show m = _ from rfl, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hMass.const_mul _) (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    have hAt := ((testDerivative ρC (γ.extend t)).le_opNorm (v t)).trans
      (mul_le_mul_of_nonneg_right (hD (γ.extend t)) (norm_nonneg _))
    calc
      |f (γ.extend t)| * ‖testDerivative ρC (γ.extend t) (v t)‖ ≤
          |f (γ.extend t)| * ((ρ.lipschitzConstant : ℝ) * ‖v t‖) :=
        mul_le_mul_of_nonneg_left hAt (abs_nonneg _)
      _ = _ := by ring
  have hAll (L : ℝ≥0) (hL : 0 < (L : ℝ)) (hLip : π.lipschitzConstant ≤ L) :
      |T.action f π| ≤ (L : ℝ) * m := by
    obtain ⟨g, hg, hBound, ε, _, hε, hNear⟩ :=
      exists_smoothTorusLipschitzTest_approximation_of_bound π L hL hLip
    have hPoint (q : Torus basis) : Tendsto (fun n => g n q) atTop (𝓝 (π q)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => hNear n q) hε)
    have hm : 0 ≤ m := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
    exact le_of_tendsto (T.coordinate_continuous f g π L hBound hPoint).abs
      (Eventually.of_forall fun n => (hSmooth (g n) ((hg n).of_le (by simp))).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hBound n) hm))
  let δ (n : ℕ) : ℝ≥0 := ⟨1 / (n + 1 : ℝ), by positivity⟩
  have hLim : Tendsto (fun n => ((π.lipschitzConstant : ℝ) + δ n) * m) atTop
      (𝓝 ((π.lipschitzConstant : ℝ) * m)) := by
    change Tendsto (fun n : ℕ => ((π.lipschitzConstant : ℝ) + 1 / (n + 1 : ℝ)) * m)
      atTop (𝓝 ((π.lipschitzConstant : ℝ) * m))
    simpa only [add_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add (π.lipschitzConstant : ℝ)).mul_const m)
  exact ge_of_tendsto hLim (Eventually.of_forall fun n =>
    hAll (π.lipschitzConstant + δ n) (by change 0 < (π.lipschitzConstant : ℝ) + 1 / (n + 1 : ℝ); positivity)
      (le_add_of_nonneg_right (by positivity)))

/-- A torus arc that is injective in its interior gives a metric current
on any measurable restriction of its trace. Its controlling measure is
the restriction of the arc vector measure's total variation. -/
noncomputable def restrictedTorusArcMetricOneCurrent (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hInj : InjOn γ {t : unitInterval | 0 < t.val ∧ t.val < 1})
    (B : Set (Torus basis)) (hB : MeasurableSet B) : MetricOneCurrent (Torus basis) := by
  let S := γ.extend ⁻¹' B
  have hS : MeasurableSet S := γ.extend.continuous.measurable hB
  let T := restrictedArcMetricOneCurrent γ hγ S hS
  let V := torusPathVectorMeasure x γ hx
  let _ : IsFiniteMeasure V.variation := isFiniteMeasure_variation_torusPathVectorMeasure x γ hx hγ
  refine { T with control := ⟨V.variation.restrict B, inferInstance⟩, mass_le := ?_ }
  intro f π
  change |T.action f π| ≤ (π.lipschitzConstant : ℝ) *
    ∫ q, |f q| ∂V.variation.restrict B
  have hMap := variation_torusPathVectorMeasure_eq_map_speed x γ hx hγ hInj
  let v := planePathVelocity (liftTorusPath basis x γ hx)
  rw [show V.variation = _ from hMap, restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_map γ.extend.continuous.measurable hB]
  change |T.action f π| ≤ (π.lipschitzConstant : ℝ) *
    ∫ q, |f q| ∂(((volume.restrict (Ioc (0 : ℝ) 1)).withDensity (fun t => ‖v t‖ₑ)).restrict S).map γ.extend
  rw [restrict_withDensity hS, Measure.restrict_restrict hS, inter_comm S,
    integral_map_of_stronglyMeasurable γ.extend.continuous.measurable
      f.lipschitzWith.continuous.abs.stronglyMeasurable]
  have hv0 := integrable_planePathVelocity (lipschitzWith_liftTorusPath basis x γ hx hγ)
  have hv : Integrable v (volume.restrict (Ioc (0 : ℝ) 1 ∩ S)) := by
    rw [inter_comm (Ioc (0 : ℝ) 1) S, ← Measure.restrict_restrict hS]
    exact hv0.restrict
  rw [integral_withDensity_eq_integral_toReal_smul₀ hv.aemeasurable.enorm
    (Eventually.of_forall fun _ => by simp) (fun t => |f (γ.extend t)|)]
  simp only [toReal_enorm, smul_eq_mul, mul_comm ‖v _‖]
  exact abs_restrictedArcMetricOneCurrent_torus_action_le_velocity x γ hx hγ S hS f π

end MinMax.FlatTorus
