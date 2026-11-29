import MinMax.FlatTorus.PlanarBoundaryKernel

/-!
# Planar curl primitives

Integrating a scalar test in the first coordinate gives a one-form with
that test as its curl. The primitive is defined on the whole plane.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set
open scoped Interval Topology

private noncomputable abbrev coordinateProjection (i : Fin 2) : Plane →L[ℝ] ℝ :=
  PiLp.proj _ _ i

private noncomputable def horizontalStretch (r : ℝ) : Plane →L[ℝ] Plane :=
  r • (coordinateProjection 0).smulRight (coordinateVector 0) +
    (coordinateProjection 1).smulRight (coordinateVector 1)

private noncomputable def planeOfCoordinates (x y : ℝ) : Plane :=
  x • coordinateVector 0 + y • coordinateVector 1

private theorem planeOfCoordinates_apply_zero (x y : ℝ) : planeOfCoordinates x y 0 = x := by
  simp [planeOfCoordinates, coordinateVector, PiLp.add_apply, PiLp.smul_apply]

private theorem planeOfCoordinates_apply_one (x y : ℝ) : planeOfCoordinates x y 1 = y := by
  simp [planeOfCoordinates, coordinateVector, PiLp.add_apply, PiLp.smul_apply]

private theorem planeOfCoordinates_self (p : Plane) : planeOfCoordinates (p 0) (p 1) = p := by
  ext i
  fin_cases i
  · exact planeOfCoordinates_apply_zero _ _
  · exact planeOfCoordinates_apply_one _ _

private theorem horizontalStretch_apply (r : ℝ) (p : Plane) :
    horizontalStretch r p = planeOfCoordinates (r * p 0) (p 1) := by
  simp only [horizontalStretch, planeOfCoordinates, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, mul_smul]

set_option maxHeartbeats 450000 in
private theorem hasContinuousDerivative_horizontalAverage {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (fun p : Plane => ∫ r in (0 : ℝ)..1, φ (horizontalStretch r p)) := by
  let F (p : Plane) (r : ℝ) := φ (horizontalStretch r p)
  let D (p : Plane) (r : ℝ) := (fderiv ℝ φ (horizontalStretch r p)).comp (horizontalStretch r)
  have hStretch : Continuous horizontalStretch :=
    (continuous_id.smul continuous_const).add continuous_const
  have hEval : Continuous (fun q : Plane × ℝ => horizontalStretch q.2 q.1) :=
    (hStretch.comp continuous_snd).clm_apply continuous_fst
  have hF : Continuous (Function.uncurry F) := hφ.continuous.comp hEval
  have hD : Continuous (Function.uncurry D) :=
    ((hφ.continuous_fderiv one_ne_zero).comp hEval).clm_comp (hStretch.comp continuous_snd)
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨fun p => ∫ r in (0 : ℝ)..1, D p r,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hD 0 1, fun p => ?_⟩
  obtain ⟨B, hB⟩ := ((isCompact_closedBall p 1).prod (isCompact_Icc (α := ℝ))).exists_bound_of_continuousOn
    hD.continuousOn (s := closedBall p 1 ×ˢ Icc 0 1)
  have hFr (x : Plane) : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
  have hDr (x : Plane) : Continuous (D x) := hD.comp (continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (μ := volume)
    (closedBall_mem_nhds _ zero_lt_one) (bound := fun _ => B)
  · exact Eventually.of_forall fun x => (hFr x).aestronglyMeasurable
  · exact (hFr p).intervalIntegrable _ _
  · exact (hDr p).aestronglyMeasurable
  · rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))] with r hr x hx
    exact hB (x, r) ⟨hx, Ioc_subset_Icc_self hr⟩
  · exact continuous_const.intervalIntegrable _ _
  · exact Eventually.of_forall fun r x _ =>
      ((hφ.differentiable one_ne_zero _).hasFDerivAt.comp x (horizontalStretch r).hasFDerivAt)

set_option maxHeartbeats 400000 in
/-- Every `C¹` scalar function on the plane is the curl of a `C¹` one-form. -/
theorem exists_planarForm_curl_eq {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∃ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω ∧ planarExteriorDerivativeCoefficient ω = φ := by
  let G (p : Plane) := p 0 * ∫ r in (0 : ℝ)..1, φ (horizontalStretch r p)
  have hG : ContDiff ℝ 1 G := (coordinateProjection 0).contDiff.mul (hasContinuousDerivative_horizontalAverage hφ)
  have hG_eq (p : Plane) : G p = ∫ t in (0 : ℝ)..(p 0), φ (planeOfCoordinates t (p 1)) := by
    unfold G
    simp_rw [horizontalStretch_apply]
    simp_rw [mul_comm _ (p 0)]
    simpa only [mul_zero, mul_one, smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_left (fun t => φ (planeOfCoordinates t (p 1))) (p 0) (a := 0) (b := 1))
  have hG₀ (p : Plane) : fderiv ℝ G p (coordinateVector 0) = φ p := by
    have hLine (t : ℝ) : HasDerivAt (fun x => planeOfCoordinates x (p 1)) (coordinateVector 0) t := by
      simpa only [planeOfCoordinates, id_eq, one_smul] using
        (((hasDerivAt_id t).smul_const (coordinateVector 0)).add_const ((p 1) • coordinateVector 1))
    have hLineCont : Continuous (fun x => planeOfCoordinates x (p 1)) :=
      continuous_iff_continuousAt.mpr fun t => (hLine t).continuousAt
    have hAt : HasFDerivAt G (fderiv ℝ G p) (planeOfCoordinates (p 0) (p 1)) := by
      simpa only [planeOfCoordinates_self] using (hG.differentiable one_ne_zero p).hasFDerivAt
    have hComp := hAt.comp_hasDerivAt (p 0) (hLine (p 0))
    have hFun : (fun x => G (planeOfCoordinates x (p 1))) =
        fun x => ∫ t in (0 : ℝ)..x, φ (planeOfCoordinates t (p 1)) := by
      ext x
      rw [hG_eq, planeOfCoordinates_apply_zero, planeOfCoordinates_apply_one]
    have hD := intervalIntegral.integral_hasDerivAt_right
      ((hφ.continuous.comp hLineCont).intervalIntegrable 0 (p 0))
      (hφ.continuous.comp hLineCont).stronglyMeasurable.stronglyMeasurableAtFilter
      (hφ.continuous.comp hLineCont).continuousAt
    change HasDerivAt (fun x => G (planeOfCoordinates x (p 1))) _ _ at hComp
    rw [hFun] at hComp
    simpa only [Function.comp_apply, planeOfCoordinates_self] using hComp.unique hD
  let ω (p : Plane) := G p • coordinateProjection 1
  refine ⟨ω, hG.smul contDiff_const, funext fun p => ?_⟩
  have hd : fderiv ℝ ω p = (fderiv ℝ G p).smulRight (coordinateProjection 1) :=
    ((hG.differentiable one_ne_zero p).hasFDerivAt.smul_const (coordinateProjection 1)).fderiv
  simp [planarExteriorDerivativeCoefficient, hd, hG₀, coordinateVector]

end MinMax.FlatTorus
