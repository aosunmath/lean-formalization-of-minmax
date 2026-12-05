import MinMax.FlatTorus.QuotientIntrinsicArcAtlasAssembly
import MinMax.FlatTorus.QuotientPlanarDirectionalTests
import MinMax.FlatTorus.QuotientRectifiableControl
import MinMax.FlatTorus.QuotientRegularIndependentArcAtlas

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

/-- Every independently given integer-rectifiable current on the orbit
quotient admits a signed relative torus lift with no greater regular mass. -/
theorem exists_relative_rectifiable_lift_of_integerRectifiable
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : MetricOneCurrent (TorusOrbit G basis)), T.IsIntegerRectifiable →
    ∃ R : TorusIntegerRectifiableOne basis,
      R.toVectorMeasure.variation univ ≤ (T.control : Measure (TorusOrbit G basis)) A.regularOrbitLocus ∧
      (∀ f π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest f →
        T.action f π = (A.quotientRectifiableMetricOneCurrent R).action f π) ∧
      ∀ π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest π →
        T.action (LipschitzTest.const 1) π =
          (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T hT
  obtain ⟨φ, D, K, hφ, hCarrier⟩ := hT.1.2
  let E := A.regularOrbitLocus ∩ ⋃ n, φ n '' D n
  have hE : (μH[1] : Measure (TorusOrbit G basis)) (E \ ⋃ n, φ n '' D n) = 0 := by
    rw [sdiff_eq_empty.mpr (show E ⊆ ⋃ n, φ n '' D n from inter_subset_right), measure_empty]
  obtain ⟨ι, hι, x, y, r, e, _, γ, Q, hr, hCenter, he, hTorIso, _, _, hLip, hInj, hIn,
      hCompact, hPatchNull, hInv, hArcNull⟩ :=
    A.exists_countable_regular_quotient_arc_patch_atlas E φ D K hφ inter_subset_left hE
  have hy : y = fun i => torusOrbitProjection G basis (x i : Torus basis) :=
    funext fun i => (hCenter i).symm
  subst y
  let _ : Countable ι := hι
  choose L hL using hLip
  choose C hC using hInv
  let J := ι × ℕ
  let Γ (j : J) := γ j.1
  let P (j : J) := Q j.1 j.2
  let m (j : J) : ℝ := ((C j.1 j.2 : ℝ) + 1)⁻¹
  have hm (j : J) : 0 < m j := inv_pos.mpr (by positivity)
  have hBi (j : J) (a : I) (ha : a ∈ P j) (b : I) (hb : b ∈ P j) :
      m j * dist a b ≤ dist (Γ j a) (Γ j b) := by
    have h := (hC j.1 j.2).dist_le_mul (Γ j a) (mem_image_of_mem _ ha)
      (Γ j b) (mem_image_of_mem _ hb)
    rw [leftInverse_invFun (hInj j.1) a, leftInverse_invFun (hInj j.1) b] at h
    have h' : dist a b ≤ ((C j.1 j.2 : ℝ) + 1) * dist (Γ j a) (Γ j b) :=
      h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
    calc
      m j * dist a b = dist a b / ((C j.1 j.2 : ℝ) + 1) := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ dist (Γ j a) (Γ j b) := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hMiss : (μH[1] : Measure (TorusOrbit G basis)) (E \ ⋃ j : J, Γ j '' P j) = 0 := by
    apply measure_mono_null _ (measure_union_null hArcNull (measure_iUnion_null hPatchNull))
    rintro y ⟨hyE, hyPatch⟩
    by_cases hyArc : y ∈ ⋃ i, range (γ i)
    · right
      obtain ⟨i, hi⟩ := mem_iUnion.mp hyArc
      refine mem_iUnion.mpr ⟨i, hi, ?_⟩
      intro hy
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact hyPatch (mem_iUnion.mpr ⟨(i, n), hn⟩)
    · exact Or.inl ⟨hyE, hyArc⟩
  have hAEMiss : ∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)),
      y ∉ E \ ⋃ j : J, Γ j '' P j :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hT.1.1 hMiss)
  have hCover : ∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)),
      y ∈ A.regularOrbitLocus → y ∈ ⋃ j : J, Γ j '' P j := by
    filter_upwards [hCarrier, hAEMiss] with y hy hMissy hRegular
    by_contra h
    exact hMissy ⟨⟨hRegular, hy⟩, h⟩
  exact A.exists_relative_rectifiable_lift_of_integerRectifiable_of_planar_arc_atlas
    hEffective T hT Γ (fun j => L j.1) (fun j => hL j.1) (fun j => hInj j.1)
    (fun j => (hIn j.1).1.trans (hIn j.1).2) P m (fun j => hCompact j.1 j.2) hm hBi hCover
    (fun j => ⟨x j.1, r j.1, e j.1, hr j.1, he j.1, hTorIso j.1,
      (image_subset_range _ _).trans (hIn j.1).1, (hIn j.1).2⟩)

end MinMax.FlatTorus.AffineTorusAction
