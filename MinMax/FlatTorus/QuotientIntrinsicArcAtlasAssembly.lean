import MinMax.FlatTorus.MetricCurrentIntegerCoordinateBorel
import MinMax.FlatTorus.QuotientIntrinsicArcBorelCoordinate
import MinMax.FlatTorus.QuotientIntrinsicChartCurrentAssembly
import MinMax.FlatTorus.QuotientIntrinsicRegularPart
import MinMax.FlatTorus.QuotientRectifiableMetricClasses
import MinMax.FlatTorus.TorusRectifiableBorelRestriction

/-! # Assembling intrinsic arc lifts with a local sharp mass estimate -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A small-mass local representative on each atlas piece produces a global
relative lift with total variation bounded by the control of the regular locus.
The interval coordinate weights are extracted from open-set integrality. -/
theorem exists_rectifiable_lift_of_integer_atlas_of_local_mass
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : MetricOneCurrent (TorusOrbit G basis)), T.HasIntegerIntervalCoordinates →
    NullSingletonClass (T.control : Measure (TorusOrbit G basis)) →
    ∀ (D : ℕ → Set (TorusOrbit G basis)) (hD : ∀ n, MeasurableSet (D n)),
    Pairwise (Disjoint on D) →
    (∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)), y ∈ A.regularOrbitLocus ↔ y ∈ ⋃ n, D n) →
    ∀ (γ : ℕ → C(I, TorusOrbit G basis)) (K : ℕ → ℝ≥0) (_hγ : ∀ n, LipschitzWith (K n) (γ n)),
    (∀ n, Injective (γ n)) → (∀ n t, t ∈ Ioo (0 : I) 1 → γ n t ∈ A.regularOrbitLocus) →
    ∀ (S : ℕ → Set I) (m : ℕ → ℝ), (∀ n, MeasurableSet (S n)) → (∀ n, 0 < m n) →
    (∀ n s, s ∈ S n → ∀ t ∈ S n, m n * dist s t ≤ dist (γ n s) (γ n t)) →
    (∀ n, D n = γ n '' S n) →
    (∀ n (R : TorusIntegerRectifiableOne basis), R.carrier ⊆ (torusOrbitProjection G basis) ⁻¹' D n →
      (T.restrictBorel (D n) (hD n)).action = (A.quotientRectifiableMetricOneCurrent R).action →
      ∃ Q : TorusIntegerRectifiableOne basis,
        Q.carrier ⊆ (torusOrbitProjection G basis) ⁻¹' D n ∧
        Q.toVectorMeasure.variation univ ≤ (T.control : Measure (TorusOrbit G basis)) (D n) ∧
        (A.quotientRectifiableMetricOneCurrent Q).action = (A.quotientRectifiableMetricOneCurrent R).action) →
    ∃ R : TorusIntegerRectifiableOne basis,
      R.toVectorMeasure.variation univ ≤ (T.control : Measure (TorusOrbit G basis)) A.regularOrbitLocus ∧
      (∀ f π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest f →
        T.action f π = (A.quotientRectifiableMetricOneCurrent R).action f π) ∧
      ∀ π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest π →
        T.action (LipschitzTest.const 1) π =
          (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T hT hAtoms D hD hDis hCover γ K hγ hInj hReg S m hS hm hBi hImage hImprove
  let μ := (T.control : Measure (TorusOrbit G basis))
  let q := torusOrbitProjection G basis
  have hSupport (n : ℕ) :
      ∀ᵐ y ∂((T.restrictBorel (D n) (hD n)).control : Measure (TorusOrbit G basis)), y ∈ γ n '' S n := by
    rw [MetricOneCurrent.restrictBorel_control, FiniteMeasure.restrict_measure_eq, ← hImage n]
    exact ae_restrict_mem (hD n)
  have hLocal (n : ℕ) : ∃ R : TorusIntegerRectifiableOne basis,
      R.carrier ⊆ q ⁻¹' D n ∧
      (∀ x ∈ R.carrier, R.multiplicity x ≠ 0) ∧
      R.toVectorMeasure.variation univ ≤ μ (D n) ∧
      (T.restrictBorel (D n) (hD n)).action = (A.quotientRectifiableMetricOneCurrent R).action := by
    obtain ⟨_, R, hR, _, _, hAction⟩ := A.exists_rectifiable_lift_of_integer_Borel_arc_coordinate
      (T.restrictBorel (D n) (hD n)) (γ n) (K n) (hγ n) (hInj n) (hReg n) (S n) (hS n)
      (m n) (hm n) (hBi n) (hSupport n) (fun β hβ _ => hT.exists_borel_weight β hβ (D n) (hD n))
    rw [← hImage n] at hR
    obtain ⟨Q, hQ, hMass, hSame⟩ := hImprove n R hR hAction
    obtain ⟨W, hW, hNZ, hVec⟩ := Q.exists_with_nonzero_multiplicity_on Q.carrier
      Q.measurableSet_carrier Q.toVectorMeasure_restrict_carrier
    have hWQ : W.toRectifiableMeasure = Q.toRectifiableMeasure := Subtype.ext hVec
    have hWA := congrArg A.quotientRectifiableToMetricAction hWQ
    simp only [A.quotientRectifiableToMetricAction_of_presentation] at hWA
    exact ⟨W, hW.trans hQ, hNZ, by rw [hVec]; exact hMass, hAction.trans (hSame.symm.trans hWA.symm)⟩
  choose R hR hNZ hMass hAction using hLocal
  have hRDis : Pairwise (Disjoint on fun n => (R n).carrier) := by
    intro n m hnm
    exact ((hDis hnm).preimage q).mono (hR n) (hR m)
  have hTotal : (∑' n, (R n).toVectorMeasure.variation univ) ≤ μ A.regularOrbitLocus := by
    calc
      _ ≤ ∑' n, μ (D n) := ENNReal.tsum_le_tsum hMass
      _ = μ (⋃ n, D n) := (measure_iUnion hDis hD).symm
      _ = _ := measure_congr (hCover.mono fun _ h => propext h.symm)
  obtain ⟨W, hW, hRelative, hBoundary⟩ := A.exists_projectedCurrent_of_rectifiable_Borel_chart_lifts
    hEffective T hAtoms D hD hDis hCover R hRDis hNZ
    (hTotal.trans_lt (measure_lt_top μ _)) (fun n f π => congrFun (congrFun (hAction n) f) π)
  exact ⟨W, hW.trans_le hTotal, hRelative, hBoundary⟩

/-- Compact bi-Lipschitz patches of regular arcs can overlap. Partition their
images into disjoint Borel sets before applying the local lifting estimates. -/
theorem exists_rectifiable_lift_of_integer_compact_patches_of_local_mass
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : MetricOneCurrent (TorusOrbit G basis)), T.HasIntegerIntervalCoordinates →
    NullSingletonClass (T.control : Measure (TorusOrbit G basis)) →
    ∀ (γ : ℕ → C(I, TorusOrbit G basis)) (K : ℕ → ℝ≥0) (_hγ : ∀ n, LipschitzWith (K n) (γ n)),
    (∀ n, Injective (γ n)) → (∀ n, range (γ n) ⊆ A.regularOrbitLocus) →
    ∀ (P : ℕ → Set I) (m : ℕ → ℝ), (∀ n, IsCompact (P n)) → (∀ n, 0 < m n) →
    (∀ n s, s ∈ P n → ∀ t ∈ P n, m n * dist s t ≤ dist (γ n s) (γ n t)) →
    (∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)), y ∈ A.regularOrbitLocus → y ∈ ⋃ n, γ n '' P n) →
    (∀ n (D : Set (TorusOrbit G basis)) (hD : MeasurableSet D), D ⊆ γ n '' P n →
      ∀ R : TorusIntegerRectifiableOne basis, R.carrier ⊆ (torusOrbitProjection G basis) ⁻¹' D →
      (T.restrictBorel D hD).action = (A.quotientRectifiableMetricOneCurrent R).action →
      ∃ Q : TorusIntegerRectifiableOne basis,
        Q.carrier ⊆ (torusOrbitProjection G basis) ⁻¹' D ∧
        Q.toVectorMeasure.variation univ ≤ (T.control : Measure (TorusOrbit G basis)) D ∧
        (A.quotientRectifiableMetricOneCurrent Q).action = (A.quotientRectifiableMetricOneCurrent R).action) →
    ∃ R : TorusIntegerRectifiableOne basis,
      R.toVectorMeasure.variation univ ≤ (T.control : Measure (TorusOrbit G basis)) A.regularOrbitLocus ∧
      (∀ f π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest f →
        T.action f π = (A.quotientRectifiableMetricOneCurrent R).action f π) ∧
      ∀ π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest π →
        T.action (LipschitzTest.const 1) π =
          (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T hT hAtoms γ K hγ hInj hRegular P m hCompact hm hBi hCover hImprove
  let U (n : ℕ) := γ n '' P n
  let D := disjointed U
  have hU (n : ℕ) : MeasurableSet (U n) :=
    ((hCompact n).image (γ n).continuous).isClosed.measurableSet
  have hD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed hU n
  have hDis : Pairwise (Disjoint on D) := disjoint_disjointed U
  have hSub (n : ℕ) : D n ⊆ U n := disjointed_subset U n
  let S (n : ℕ) := (γ n ⁻¹' D n) ∩ P n
  have hS (n : ℕ) : MeasurableSet (S n) :=
    ((hD n).preimage (γ n).continuous.measurable).inter (hCompact n).isClosed.measurableSet
  have hImage (n : ℕ) : D n = γ n '' S n := by
    apply subset_antisymm
    · intro y hy
      obtain ⟨t, ht, rfl⟩ := hSub n hy
      exact ⟨t, ⟨hy, ht⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ht.1
  have hCover' : ∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)),
      y ∈ A.regularOrbitLocus ↔ y ∈ ⋃ n, D n := by
    change ∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)),
      y ∈ A.regularOrbitLocus ↔ y ∈ ⋃ n, disjointed U n
    rw [iUnion_disjointed]
    filter_upwards [hCover] with y hy
    refine ⟨hy, fun h => ?_⟩
    obtain ⟨n, t, _, rfl⟩ := mem_iUnion.mp h
    exact hRegular n (mem_range_self t)
  exact A.exists_rectifiable_lift_of_integer_atlas_of_local_mass hEffective T hT hAtoms D hD hDis hCover'
    γ K hγ hInj (fun n t _ => hRegular n (mem_range_self t)) S m hS hm
    (fun n s hs t ht => hBi n s hs.2 t ht.2) hImage
    (fun n R hR hAction => hImprove n (D n) (hD n) (hSub n) R hR hAction)

/-- If the original control gives zero mass to the regular locus, the
relative action and relative scalar boundary are both zero. -/
theorem exists_zero_rectifiable_lift_of_no_regular_control
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ T : MetricOneCurrent (TorusOrbit G basis),
      (T.control : Measure (TorusOrbit G basis)) A.regularOrbitLocus = 0 →
      ∃ R : TorusIntegerRectifiableOne basis, R.toVectorMeasure.variation univ = 0 ∧
        (∀ f π, A.IsRelativeCoefficientTest f →
          T.action f π = (A.quotientRectifiableMetricOneCurrent R).action f π) ∧
        ∀ π, A.IsRelativeCoefficientTest π →
          T.action (LipschitzTest.const 1) π =
            (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T hZero
  have hAE : ∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)), y ∉ A.regularOrbitLocus :=
    ae_iff.mpr (by simpa using hZero)
  have hActionZero := T.restrictBorel_action_eq_zero_of_ae_notMem
    A.isOpen_regularOrbitLocus.measurableSet hAE
  obtain ⟨R, hR⟩ := (0 : torusIntegerRectifiableOneMeasures basis).property
  have hRMeasure : R.toRectifiableMeasure = 0 := Subtype.ext hR
  have hRAction := congrArg A.quotientRectifiableToMetricAction hRMeasure
  rw [A.quotientRectifiableToMetricAction_of_presentation, map_zero] at hRAction
  have hRel := A.intrinsicCurrent_regular_part_relative_actions hEffective T
  refine ⟨R, ?_, fun f π hf => ?_, fun π hπ => ?_⟩
  · have hRZero : R.toVectorMeasure = 0 := hR
    simp [hRZero]
  · rw [hRel.1 f π hf, hActionZero, hRAction]
  · rw [hRel.2 π hπ, hActionZero, hRAction]

/-- A countable compact patch atlas can be enumerated for relative assembly.
If the index type is empty, its coverage hypothesis gives zero regular control. -/
theorem exists_rectifiable_lift_of_integer_countable_compact_patches_of_local_mass
    {J : Type*} [Countable J]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : MetricOneCurrent (TorusOrbit G basis)), T.HasIntegerIntervalCoordinates →
    NullSingletonClass (T.control : Measure (TorusOrbit G basis)) →
    ∀ (γ : J → C(I, TorusOrbit G basis)) (K : J → ℝ≥0) (_hγ : ∀ n, LipschitzWith (K n) (γ n)),
    (∀ n, Injective (γ n)) → (∀ n, range (γ n) ⊆ A.regularOrbitLocus) →
    ∀ (P : J → Set I) (m : J → ℝ), (∀ n, IsCompact (P n)) → (∀ n, 0 < m n) →
    (∀ n s, s ∈ P n → ∀ t ∈ P n, m n * dist s t ≤ dist (γ n s) (γ n t)) →
    (∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)), y ∈ A.regularOrbitLocus → y ∈ ⋃ n, γ n '' P n) →
    (∀ n (D : Set (TorusOrbit G basis)) (hD : MeasurableSet D), D ⊆ γ n '' P n →
      ∀ R : TorusIntegerRectifiableOne basis, R.carrier ⊆ (torusOrbitProjection G basis) ⁻¹' D →
      (T.restrictBorel D hD).action = (A.quotientRectifiableMetricOneCurrent R).action →
      ∃ Q : TorusIntegerRectifiableOne basis,
        Q.carrier ⊆ (torusOrbitProjection G basis) ⁻¹' D ∧
        Q.toVectorMeasure.variation univ ≤ (T.control : Measure (TorusOrbit G basis)) D ∧
        (A.quotientRectifiableMetricOneCurrent Q).action = (A.quotientRectifiableMetricOneCurrent R).action) →
    ∃ R : TorusIntegerRectifiableOne basis,
      R.toVectorMeasure.variation univ ≤ (T.control : Measure (TorusOrbit G basis)) A.regularOrbitLocus ∧
      (∀ f π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest f →
        T.action f π = (A.quotientRectifiableMetricOneCurrent R).action f π) ∧
      ∀ π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest π →
        T.action (LipschitzTest.const 1) π =
          (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T hT hAtom γ K hγ hInj hRegular P m hCompact hm hBi hCover hImprove
  cases isEmpty_or_nonempty J with
  | inl hEmpty =>
      let _ := hEmpty
      have hAe : ∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)), y ∉ A.regularOrbitLocus := by
        simpa only [iUnion_of_empty, mem_empty_iff_false] using hCover
      have hZero : (T.control : Measure (TorusOrbit G basis)) A.regularOrbitLocus = 0 := by
        simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hAe
      obtain ⟨R, hR, hAction, hBoundary⟩ :=
        A.exists_zero_rectifiable_lift_of_no_regular_control hEffective T hZero
      exact ⟨R, (hR.trans hZero.symm).le, hAction, hBoundary⟩
  | inr hNonempty =>
      let _ := hNonempty
      obtain ⟨e, he⟩ := exists_surjective_nat J
      have hCover' : ∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)),
          y ∈ A.regularOrbitLocus → y ∈ ⋃ n, γ (e n) '' P (e n) := by
        filter_upwards [hCover] with y hy hReg
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hy hReg)
        obtain ⟨n, rfl⟩ := he j
        exact mem_iUnion.mpr ⟨n, hj⟩
      exact A.exists_rectifiable_lift_of_integer_compact_patches_of_local_mass hEffective T hT hAtom
        (γ ∘ e) (K ∘ e) (fun n => hγ (e n)) (fun n => hInj (e n)) (fun n => hRegular (e n)) (P ∘ e) (m ∘ e)
        (fun n => hCompact (e n)) (fun n => hm (e n)) (fun n => hBi (e n)) hCover' (fun n => hImprove (e n))

end MinMax.FlatTorus.AffineTorusAction
