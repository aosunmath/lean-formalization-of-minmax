import MinMax.FlatTorus.MetricCurrentIsometricChart
import MinMax.FlatTorus.QuotientRectifiableMetricCurrent
import MinMax.FlatTorus.TorusMetricCurrentFaithful

/-! # Faithfulness of relative metric tests on a regular chart -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set
open MinMax.MetricCurrent
open scoped NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- For rectifiable torus representatives concentrated in one isometric
sheet separated from the mirror, equality on intrinsic relative tests
determines their vector measures on that sheet. -/
theorem restrict_vectorMeasure_eq_of_quotientMetricCurrent_relative_tests
    (R S : TorusIntegerRectifiableOne basis) {U : Set (Torus basis)} (hU : IsOpen U)
    (hR : ∀ᵐ x ∂R.toVectorMeasure.variation, x ∈ U)
    (hS : ∀ᵐ x ∂S.toVectorMeasure.variation, x ∈ U) {δ : ℝ} (hδ : 0 < δ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let q := torusOrbitProjection G basis
    Isometry (fun x : U => q x.val) →
      (∀ x ∈ U, ∀ y ∈ A.quotientMirrorLocus, δ ≤ dist (q x) y) →
      (∀ f π : LipschitzTest (TorusOrbit G basis),
        (∀ x ∈ A.quotientMirrorLocus, f x = 0) →
        (A.quotientRectifiableMetricOneCurrent R).action f π =
          (A.quotientRectifiableMetricOneCurrent S).action f π) →
      R.toVectorMeasure.restrict U = S.toVectorMeasure.restrict U := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  dsimp only
  intro hIso hGap hEq
  have hDis : Disjoint (q '' U) A.quotientMirrorLocus := by
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hy
    have := hGap x hx (q x) hy
    rw [dist_self] at this
    exact hδ.not_ge this
  apply R.metricOneCurrent_represents.restrict_vectorMeasure_eq S.metricOneCurrent_represents hU
  intro f π hf
  let F : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  let L : ℝ≥0 := ⟨‖F‖ / δ, div_nonneg (norm_nonneg _) hδ.le⟩
  have hCross (x : Torus basis) (hx : x ∈ U) (y : TorusOrbit G basis) (hy : y ∈ A.quotientMirrorLocus) :
      |f x| ≤ (L : ℝ) * dist (q x) y := by
    calc
      |f x| ≤ ‖F‖ := by
        change |F x| ≤ ‖F‖
        simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm x
      _ = (L : ℝ) * δ := (div_mul_cancel₀ ‖F‖ hδ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hGap x hx y hy) L.coe_nonneg
  obtain ⟨b, hbM, hb⟩ := f.exists_relativeExtension_along_isometry hIso hDis hCross
  obtain ⟨ρ, _, hρ⟩ := π.exists_lipschitzExtension_along_isometry hIso
  have hCtrlR : ∀ᵐ x ∂(R.metricOneCurrent.control : Measure (Torus basis)), x ∈ U := by
    simpa only [R.metricOneCurrent_control] using hR
  have hCtrlS : ∀ᵐ x ∂(S.metricOneCurrent.control : Measure (Torus basis)), x ∈ U := by
    simpa only [S.metricOneCurrent_control] using hS
  have hTestR := R.metricOneCurrent.pushforward_action_eq_of_eqOn A.lipschitzWith_orbitProjection
    hU hCtrlR f π b ρ hf hb hρ
  have hTestS := S.metricOneCurrent.pushforward_action_eq_of_eqOn A.lipschitzWith_orbitProjection
    hU hCtrlS f π b ρ hf hb hρ
  exact hTestR.symm.trans ((hEq b ρ hbM).trans hTestS)

end MinMax.FlatTorus.AffineTorusAction
