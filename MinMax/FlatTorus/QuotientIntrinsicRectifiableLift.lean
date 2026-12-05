import MinMax.FlatTorus.QuotientIntrinsicArcAtlasAssembly
import MinMax.FlatTorus.QuotientPlanarDirectionalTests
import MinMax.FlatTorus.QuotientRectifiableControl

/-! # A sharp relative lift from a compact atlas of planar arc patches -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Metric Set unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem exists_pos_ball_between_of_isCompact_subset {X : Type*} [MetricSpace X]
    {E : Set X} (hE : IsCompact E) {x : X} {r : ℝ} (hr : 0 < r) (hSub : E ⊆ ball x r) :
    ∃ s, 0 < s ∧ s < r ∧ E ⊆ ball x s := by
  by_cases h : E.Nonempty
  · obtain ⟨z, hz, hMax⟩ := hE.exists_isMaxOn h (continuous_id.dist continuous_const).continuousOn
    have hDist : dist z x < r := hSub hz
    refine ⟨(dist z x + r) / 2, by linarith [dist_nonneg (x := z) (y := x)], by linarith, ?_⟩
    intro y hy
    have hNear : dist y x ≤ dist z x := hMax hy
    exact mem_ball.mpr (by linarith)
  · exact ⟨r / 2, half_pos hr, half_lt_self hr, fun _ hx => (h ⟨_, hx⟩).elim⟩

/-- Once compact bi-Lipschitz patches in regular planar charts cover the
control almost everywhere, an intrinsic integer-rectifiable current has a
relative torus lift with variation bounded by the original regular control. -/
theorem exists_relative_rectifiable_lift_of_integerRectifiable_of_planar_arc_atlas
    {J : Type*} [Countable J]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let q := torusOrbitProjection G basis
    let p (x : Plane) := q (x : Torus basis)
    ∀ (T : MetricOneCurrent (TorusOrbit G basis)), T.IsIntegerRectifiable →
    ∀ (γ : J → C(I, TorusOrbit G basis)) (K : J → ℝ≥0) (_hγ : ∀ i, LipschitzWith (K i) (γ i)),
    (∀ i, Injective (γ i)) → (∀ i, range (γ i) ⊆ A.regularOrbitLocus) →
    ∀ (P : J → Set I) (m : J → ℝ), (∀ i, IsCompact (P i)) → (∀ i, 0 < m i) →
    (∀ i a, a ∈ P i → ∀ b, b ∈ P i → m i * dist a b ≤ dist (γ i a) (γ i b)) →
    (∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)), y ∈ A.regularOrbitLocus → y ∈ ⋃ i, γ i '' P i) →
    (∀ i, ∃ (x : Plane) (r : ℝ) (e : ball x r ≃ᵢ ball (p x) r),
      0 < r ∧ (∀ z, (e z).val = p z.val) ∧
      Isometry (fun z : ball (x : Torus basis) r => q z.val) ∧
      γ i '' P i ⊆ ball (p x) r ∧ ball (p x) r ⊆ A.regularOrbitLocus) →
    ∃ R : TorusIntegerRectifiableOne basis,
      R.toVectorMeasure.variation univ ≤ (T.control : Measure (TorusOrbit G basis)) A.regularOrbitLocus ∧
      (∀ f π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest f →
        T.action f π = (A.quotientRectifiableMetricOneCurrent R).action f π) ∧
      ∀ π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest π →
        T.action (LipschitzTest.const 1) π =
          (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro q p T hT γ K hγ hInj hArcRegular P m hP hm hBi hCover hCharts
  let _ : NullSingletonClass (μH[1] : Measure (TorusOrbit G basis)) :=
    Measure.nullSingletonClass_hausdorff _ (by norm_num)
  have hAtoms : NullSingletonClass (T.control : Measure (TorusOrbit G basis)) :=
    ⟨fun y => hT.1.1 (measure_singleton y)⟩
  apply A.exists_rectifiable_lift_of_integer_countable_compact_patches_of_local_mass hEffective T hT.2 hAtoms
    γ K hγ hInj hArcRegular P m hP hm hBi hCover
  intro i D hD hDSub R hR hAction
  obtain ⟨x, r, e, hr, he, hTorIso, hPatch, hRegular⟩ := hCharts i
  obtain ⟨s, hs, hsr, hSub⟩ := exists_pos_ball_between_of_isCompact_subset
    ((hP i).image (γ i).continuous) hr hPatch
  exact A.exists_rectifiable_improvement_in_planar_chart x hs hsr e he hTorIso hRegular
    T D hD (hDSub.trans hSub) R hR hAction

end MinMax.FlatTorus.AffineTorusAction
