import MinMax.FlatTorus.TorusIntegralFlatSeminorm

/-! # Approximating arc classes in the integral-flat presentation seminorm -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped NNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A rectifiable presentation of a Lipschitz arc differs from its dyadic
segments by an integer filling whose area has the quadratic mesh bound. -/
theorem dist_torusIntegralFlatOne_arc_dyadic_le {a b : Torus basis} (γ : Path a b)
    (x : Plane) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (R : torusIntegerRectifiableOneMeasures basis) (hR : R.val = torusPathVectorMeasure x γ hx) (n : ℕ) :
    letI := torusIntegralFlatOneMetric basis
    dist (QuotientAddGroup.mk ((R, 0) : TorusIntegerFlatPresentation basis) : TorusIntegralFlatOneModTwo basis)
      (torusPolyhedralToIntegralFlatOne basis (torusPolyhedralOneChainModTwo basis (torusDyadicArcChain x γ hx n))) ≤
      (K : ℝ)^2 / (4 * (2 : ℝ)^n) := by
  let _ := torusIntegralFlatOneMetric basis
  obtain ⟨u, hu, hCost, hEval⟩ := exists_integral_torus_filling_of_arc_sub_dyadicPolygon x γ hx hγ n
  let f : torusIntegerAreaDensities basis := ⟨u, hu⟩
  let P := torusDyadicArcChain x γ hx n
  let Q := torusPolyhedralFlatPresentation P
  let V : TorusIntegerFlatPresentation basis := (R, 0)
  let F : TorusIntegerFlatPresentation basis := (0, f)
  let q := QuotientAddGroup.mk' (torusEvenFlatPresentationRelations basis)
  have hEq : q (V - Q) = q F := by
    apply torusIntegralFlatOne_mk_eq_of_eval_eq
    rw [map_sub]
    funext ω
    change (vectorMeasureOneFormEval R.val ω.val + areaDensityBoundary ω.val ω.property 0) -
        (vectorMeasureOneFormEval P.val ω.val + areaDensityBoundary ω.val ω.property 0) =
      vectorMeasureOneFormEval 0 ω.val + areaDensityBoundary ω.val ω.property u
    rw [map_zero, add_zero, add_zero, vectorMeasureOneFormEval_zero, zero_add, hR, hEval]
  rw [torusPolyhedralToIntegralFlatOne_mk, dist_eq_norm]
  change ‖q V - q Q‖ ≤ _
  rw [← map_sub, hEq]
  have hNorm := norm_torusIntegralFlatOne_mk_le F
  change ‖q F‖ ≤ (0 : VectorMeasure (Torus basis) Plane).variation.real univ + ‖u‖ at hNorm
  rw [VectorMeasure.variation_zero, measureReal_zero_apply, zero_add] at hNorm
  exact hNorm.trans hCost

/-- Dyadic segment chains of a Lipschitz arc converge to its rectifiable
presentation in the mass-defined flat seminorm. -/
theorem tendsto_torusIntegralFlatOne_dyadic {a b : Torus basis} (γ : Path a b)
    (x : Plane) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (R : torusIntegerRectifiableOneMeasures basis) (hR : R.val = torusPathVectorMeasure x γ hx) :
    letI := torusIntegralFlatOneMetric basis
    Tendsto (fun n => torusPolyhedralToIntegralFlatOne basis
      (torusPolyhedralOneChainModTwo basis (torusDyadicArcChain x γ hx n))) atTop
      (𝓝 (QuotientAddGroup.mk ((R, 0) : TorusIntegerFlatPresentation basis) : TorusIntegralFlatOneModTwo basis)) := by
  let _ := torusIntegralFlatOneMetric basis
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_dyadicArcFillingBound_zero K)
  rw [dist_comm]
  exact dist_torusIntegralFlatOne_arc_dyadic_le γ x hx hγ R hR n

end MinMax.FlatTorus
