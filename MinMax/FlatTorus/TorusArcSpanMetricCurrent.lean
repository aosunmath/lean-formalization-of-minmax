import MinMax.FlatTorus.TorusMetricArcComparison
import MinMax.FlatTorus.TorusArcIntegerWeightApproximation
import MinMax.FlatTorus.TorusVariationWeakLimits
import MinMax.FlatTorus.MetricCurrentFiniteSums

/-! # Intrinsic metric actions of oriented torus arc measures -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open MinMax.MetricCurrent
open scoped ContDiff NNReal

variable {basis : LatticeBasis}

/-- A torus metric one-current represents a vector measure if its action
on the indicated tests evaluates the measure on the classical one-form
formed by the coefficient times the smooth coordinate differential. -/
def RepresentsTorusVectorMeasure (T : MetricOneCurrent (Torus basis))
    (U : VectorMeasure (Torus basis) Plane) : Prop :=
  ∀ (f π : LipschitzTest (Torus basis))
    (hπ : ContDiff ℝ 2 (fun p : Plane => π (p : Torus basis))),
    T.action f π = vectorMeasureOneFormEval U
      (smoothBoundaryOneForm ⟨f, f.lipschitzWith.continuous⟩ ⟨π, π.lipschitzWith.continuous⟩ hπ)

theorem RepresentsTorusVectorMeasure.action_eq {T S : MetricOneCurrent (Torus basis)}
    {U : VectorMeasure (Torus basis) Plane}
    (hT : RepresentsTorusVectorMeasure T U) (hS : RepresentsTorusVectorMeasure S U) :
    T.action = S.action := by
  apply metricOneCurrent_action_eq_of_smooth_torus_tests
  intro f π _ hπ
  have hπ₂ : ContDiff ℝ 2 (fun p : Plane => π (p : Torus basis)) := hπ.of_le (by simp)
  exact (hT f π hπ₂).trans (hS f π hπ₂).symm

/-- The intrinsic action of an oriented embedded Lipschitz torus arc. -/
noncomputable def EmbeddedTorusArc.metricOneCurrent (P : EmbeddedTorusArc basis) :
    MetricOneCurrent (Torus basis) :=
  restrictedTorusArcMetricOneCurrent P.initialLift P.path P.projects P.lipschitz
    P.injective.injOn univ MeasurableSet.univ

theorem EmbeddedTorusArc.metricOneCurrent_represents (P : EmbeddedTorusArc basis) :
    RepresentsTorusVectorMeasure P.metricOneCurrent
      (torusPathVectorMeasure P.initialLift P.path P.projects) := by
  intro f π hπ
  have hπ₁ : ContDiff ℝ 1 (fun p : Plane => π (p : Torus basis)) := hπ.of_le (by norm_num)
  have hS : MeasurableSet (P.path.extend ⁻¹' (univ : Set (Torus basis))) :=
    P.path.extend.continuous.measurable MeasurableSet.univ
  change (restrictedArcMetricOneCurrent P.path P.lipschitz
    (P.path.extend ⁻¹' univ) hS).action f π = _
  rw [restrictedArcMetricOneCurrent_torus_action_eq_velocity P.initialLift P.path P.projects _ _ _ _ _ hπ₁,
    vectorMeasureOneFormEval_torusPath P.initialLift P.path P.projects P.lipschitz]
  simp only [preimage_univ, inter_univ]
  apply integral_congr_ae
  filter_upwards [] with t
  rfl

private theorem finiteVariation_of_mem_torusEmbeddedArcMeasures
    {U : VectorMeasure (Torus basis) Plane} (hU : U ∈ torusEmbeddedArcMeasures basis) :
    IsFiniteMeasure U.variation := by
  obtain ⟨R, hR⟩ := torusEmbeddedArcMeasures_le_integerRectifiable hU
  rw [← hR]
  infer_instance

/-- Every finite oriented combination of embedded arcs has a metric action
agreeing with its vector measure on classical smooth coordinate tests. -/
theorem exists_metricOneCurrent_of_mem_torusEmbeddedArcMeasures
    {U : VectorMeasure (Torus basis) Plane} (hU : U ∈ torusEmbeddedArcMeasures basis) :
    ∃ T : MetricOneCurrent (Torus basis), RepresentsTorusVectorMeasure T U := by
  apply AddSubgroup.closure_induction
    (p := fun V _ => ∃ T : MetricOneCurrent (Torus basis), RepresentsTorusVectorMeasure T V) ?_ ?_ ?_ ?_ hU
  · rintro _ ⟨P, rfl⟩
    exact ⟨P.metricOneCurrent, P.metricOneCurrent_represents⟩
  · exact ⟨MetricOneCurrent.zero, fun _ _ _ => (vectorMeasureOneFormEval_zero _).symm⟩
  · rintro V W hV hW ⟨T, hT⟩ ⟨S, hS⟩
    let _ := finiteVariation_of_mem_torusEmbeddedArcMeasures hV
    let _ := finiteVariation_of_mem_torusEmbeddedArcMeasures hW
    refine ⟨T.add S, ?_⟩
    intro f π hπ
    let η := smoothBoundaryOneForm ⟨f, f.lipschitzWith.continuous⟩ ⟨π, π.lipschitzWith.continuous⟩ hπ
    change T.action f π + S.action f π = vectorMeasureOneFormEval (V + W) η
    rw [hT f π hπ, hS f π hπ]
    exact (vectorMeasureOneFormEval_add V W η.continuous.measurable η.norm_coe_le_norm).symm
  · rintro V _ ⟨T, hT⟩
    refine ⟨T.smul (-1), ?_⟩
    intro f π hπ
    change -1 * T.action f π = _
    rw [neg_one_mul, hT f π hπ, vectorMeasureOneFormEval_neg]

/-- The metric action of a representing current is controlled by the total
variation of its vector measure. -/
theorem RepresentsTorusVectorMeasure.abs_action_le
    {T : MetricOneCurrent (Torus basis)} {U : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure U.variation] (hT : RepresentsTorusVectorMeasure T U)
    (f π : LipschitzTest (Torus basis)) :
    |T.action f π| ≤ (π.lipschitzConstant : ℝ) * ∫ q, |f q| ∂U.variation := by
  let m := ∫ q, |f q| ∂U.variation
  have hm : 0 ≤ m := integral_nonneg (fun _ => abs_nonneg _)
  have hSmooth (ρ : LipschitzTest (Torus basis))
      (hρ : ContDiff ℝ 2 (fun p : Plane => ρ (p : Torus basis))) :
      |T.action f ρ| ≤ (ρ.lipschitzConstant : ℝ) * m := by
    rw [hT f ρ hρ, show _ * m = ∫ q, (ρ.lipschitzConstant : ℝ) * |f q| ∂U.variation by
      rw [integral_const_mul]]
    let η : C(Torus basis, ℝ) :=
      ⟨fun q => (ρ.lipschitzConstant : ℝ) * |f q|, f.lipschitzWith.continuous.abs.const_mul _⟩
    apply abs_vectorMeasureOneFormEval_le_integral U η (fun q => mul_nonneg ρ.lipschitzConstant.coe_nonneg (abs_nonneg _))
    intro q
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
    change ‖f (p : Torus basis) • testDerivative (fun q : Torus basis => ρ q) (p : Torus basis)‖ ≤ _
    rw [testDerivative_coe, norm_smul, Real.norm_eq_abs, mul_comm]
    have hL := ρ.lipschitzWith.comp (lipschitzWith_torusProjection basis)
    have hV := norm_fderiv_le_of_lipschitz (x₀ := p) ℝ hL
    rw [mul_one] at hV
    exact mul_le_mul_of_nonneg_right hV (abs_nonneg _)
  have hAll (L : ℝ≥0) (hL : 0 < (L : ℝ)) (hLip : π.lipschitzConstant ≤ L) :
      |T.action f π| ≤ (L : ℝ) * m := by
    obtain ⟨g, hg, hBound, ε, _, hε, hNear⟩ :=
      exists_smoothTorusLipschitzTest_approximation_of_bound π L hL hLip
    have hPoint (q : Torus basis) : Tendsto (fun n => g n q) atTop (𝓝 (π q)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => hNear n q) hε)
    exact le_of_tendsto (T.coordinate_continuous f g π L hBound hPoint).abs
      (Eventually.of_forall fun n => (hSmooth (g n) ((hg n).of_le (by simp))).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hBound n) hm))
  let δ (n : ℕ) : ℝ≥0 := ⟨1 / (n + 1 : ℝ), by positivity⟩
  have hLim : Tendsto (fun n : ℕ => ((π.lipschitzConstant : ℝ) + 1 / (n + 1 : ℝ)) * m)
      atTop (𝓝 ((π.lipschitzConstant : ℝ) * m)) := by
    simpa only [add_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add (π.lipschitzConstant : ℝ)).mul_const m)
  exact ge_of_tendsto hLim (Eventually.of_forall fun n =>
    hAll (π.lipschitzConstant + δ n) (by change 0 < (π.lipschitzConstant : ℝ) + 1 / (n + 1 : ℝ); positivity)
      (le_add_of_nonneg_right (by positivity)))

/-- Each oriented arc measure has a metric current with the exact
variation measure as its control. -/
noncomputable def arcSpanMetricOneCurrent (U : torusEmbeddedArcMeasures basis) :
    MetricOneCurrent (Torus basis) := by
  let _ := finiteVariation_of_mem_torusEmbeddedArcMeasures U.property
  let T := (exists_metricOneCurrent_of_mem_torusEmbeddedArcMeasures U.property).choose
  exact { T with
    control := ⟨U.val.variation, inferInstance⟩
    mass_le := fun f π => (exists_metricOneCurrent_of_mem_torusEmbeddedArcMeasures U.property).choose_spec.abs_action_le f π }

theorem arcSpanMetricOneCurrent_represents (U : torusEmbeddedArcMeasures basis) :
    RepresentsTorusVectorMeasure (arcSpanMetricOneCurrent U) U.val := by
  intro f π hπ
  exact (exists_metricOneCurrent_of_mem_torusEmbeddedArcMeasures U.property).choose_spec f π hπ

end MinMax.FlatTorus
