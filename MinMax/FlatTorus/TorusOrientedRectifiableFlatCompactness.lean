import MinMax.FlatTorus.TorusOrientedRectifiableFlatNorm
import MinMax.FlatTorus.TorusRectifiableCycleCompactness

/-! # Integral flat convergence on mass-bounded rectifiable families -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- On oriented integer rectifiable torus chains with uniformly bounded mass
and fixed finite boundary, weak convergence on smooth forms implies convergence
in oriented integral flat norm. -/
theorem tendsto_orientedRectifiableFlatNorm_of_weak_fixed_endpoints
    (R : ℕ → TorusIntegerRectifiableOne basis) (S : TorusIntegerRectifiableOne basis)
    (d : Torus basis →₀ ℤ) (hEnd : ∀ n, HasTorusFiniteOrientedBoundary (R n).toVectorMeasure d)
    {B : ℝ} (hMass : ∀ n, (R n).toVectorMeasure.variation.real univ ≤ B)
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (R n).toVectorMeasure ω) atTop
        (𝓝 (vectorMeasureOneFormEval S.toVectorMeasure ω))) :
    Tendsto (fun n => torusOrientedRectifiableFlatNorm ((R n).toRectifiableMeasure - S.toRectifiableMeasure))
      atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨T, k, u, hk, _, _, hSubWeak, hU, hTrace, _⟩ :=
    exists_subseq_rectifiableChains_with_fixed_endpoints (fun n => R (r n)) d
      (fun n => hEnd (r n)) (fun n => hMass (r n))
  have hEq : T.toVectorMeasure = S.toVectorMeasure := by
    apply torusVectorMeasure_ext_of_smooth_tests
    intro ω hω
    exact tendsto_nhds_unique (hSubWeak ω) ((hWeak ω hω).comp (hr.comp hk.tendsto_atTop))
  have hBound (n : ℕ) : torusOrientedRectifiableFlatNorm
      ((R (r (k n))).toRectifiableMeasure - S.toRectifiableMeasure) ≤ ‖(u n).val‖ := by
    apply torusOrientedRectifiableFlatNorm_le_cost
    refine ⟨0, u n, fun ω => ?_, ?_⟩
    · change vectorMeasureOneFormEval ((R (r (k n))).toVectorMeasure - S.toVectorMeasure) ω.val =
        vectorMeasureOneFormEval 0 ω.val + areaDensityBoundary ω.val ω.property (u n).val
      rw [vectorMeasureOneFormEval_sub, vectorMeasureOneFormEval_zero, zero_add, hTrace n ω, hEq]
    · change ‖(u n).val‖ = (0 : VectorMeasure (Torus basis) Plane).variation.real univ + ‖(u n).val‖
      rw [VectorMeasure.variation_zero, measureReal_zero_apply, zero_add]
  exact ⟨k, squeeze_zero (fun n => torusOrientedRectifiableFlatNorm_nonneg _) hBound (by
    simpa only [norm_zero] using hU.norm)⟩

/-- An oriented integral flat limit also gives an ambient mod-two flat limit. -/
theorem tendsto_modTwoClass_of_orientedRectifiableFlatNorm
    (R : ℕ → TorusIntegerRectifiableOne basis) (S : TorusIntegerRectifiableOne basis)
    (hFlat : Tendsto (fun n => torusOrientedRectifiableFlatNorm ((R n).toRectifiableMeasure - S.toRectifiableMeasure))
      atTop (𝓝 0)) : Tendsto (fun n => (R n).modTwoClass) atTop (𝓝 S.modTwoClass) := by
  have hDist (n : ℕ) : dist (R n).modTwoClass S.modTwoClass ≤
      torusOrientedRectifiableFlatNorm ((R n).toRectifiableMeasure - S.toRectifiableMeasure) := by
    rw [dist_eq_norm, ← torusIntegerRectifiableOneReduction_of_presentation (R n),
      ← torusIntegerRectifiableOneReduction_of_presentation S, ← map_sub]
    exact norm_torusIntegerRectifiableOneReduction_le_orientedFlatNorm _
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hDist hFlat)

end MinMax.FlatTorus
