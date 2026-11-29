import MinMax.FlatTorus.PlanarSimpleLoopDecomposition
import MinMax.FlatTorus.MeasuredArcInessential

/-!
# Continuity of canonical loop-family fillings

Weak convergence of the torus boundary measures and convergence of the
representing lengths identify all subsequential filling limits. Exact
preservation of variation gives the carrier of the projected components.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

private theorem SupportedLoopFamily.variation_compl_eq_zero_of_represents {H : Set (Torus basis)}
    {D : SupportedLoopFamily H} {V : VectorMeasure (Torus basis) Plane} (hD : D.Represents V)
    (hH : MeasurableSet H) : V.variation Hᶜ = 0 := by
  apply le_antisymm (D.variation_le_sum_of_represents hD Hᶜ |>.trans_eq ?_) bot_le
  rw [Measure.sum_apply _ hH.compl]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  rw [SupportedLoopFamily.loopMeasure, variation_torusPathVectorMeasure_eq_hausdorffMeasure
    (D.initialLift j) (D.loop j) (D.initialLift_coe j) (D.lipschitz j) (D.simple j),
    Measure.restrict_apply hH.compl]
  have he : Hᶜ ∩ range (D.loop j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun q hq => hq.1 (D.supported j hq.2)
  rw [he, measure_empty]

set_option maxHeartbeats 950000 in
private theorem tendsto_familyFilling_of_weak_tendsto_of_carrier {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) (U : ℕ → VectorMeasure (Torus basis) Plane)
    (hD : ∀ n, (D n).Represents (U n)) (hH : ∀ n, (μH[1] : Measure (Torus basis)) (H n) < ∞)
    (hI : ∀ n, ArcInessential (H n)) {S : Set (Torus basis)} (hS : MeasurableSet S)
    (D₀ : SupportedLoopFamily S) (A : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure A.variation]
    (hD₀ : D₀.Represents A) (hSFinite : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : ArcInessential S)
    (hCarrier : ∀ (J : Type) [Countable J] (F : J → C(I, Plane)) (K : J → ℝ≥0),
      (∀ j, LipschitzWith (K j) (F j) ∧ InjOn (F j) {t : I | 0 < t.val ∧ t.val < 1}) →
      (∀ j, (planePathVectorMeasure (F j)).variation ((fun p : Plane => (p : Torus basis)) ⁻¹' S)ᶜ = 0) →
      ∃ S' : Set (Torus basis), S ⊆ S' ∧ (μH[1] : Measure (Torus basis)) S' < ∞ ∧ ArcInessential S' ∧
        ∀ j, range (fun t : I => (F j t : Torus basis)) ⊆ S')
    (hLen : Tendsto (fun n => (D n).totalLength) atTop (𝓝 (A.variation.real univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval A ω))) :
    Tendsto (fun n => (D n).filling (hH n) (hI n)) atTop (𝓝 (D₀.filling hSFinite hSI)) := by
  obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto _ hLen).bddAbove
  let B := C.toNNReal
  have hBound (n : ℕ) : (D n).totalLength ≤ (B : ℝ) :=
    (hC (mem_range_self n)).trans (Real.le_coe_toNNReal C)
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨v, W, G, k, _, hW, hWProj, hWVar, _, hStrong, hG, hGLen, hGSum⟩ :=
    exists_subseq_planarBoundary_with_closedLoops (fun n => D (r n)) (fun n => U (r n))
      (fun n => hD (r n)) (fun n => hH (r n)) (fun n => hI (r n)) (fun n => hBound (r n))
      A (hLen.comp hr) (fun ω hω => (hWeak ω hω).comp hr)
  let π (p : Plane) : Torus basis := p
  have hπ : Continuous π := QuotientAddGroup.continuous_mk
  have hMass : A.variation univ = W.variation univ := by
    rw [hWVar, Measure.map_apply hπ.measurable MeasurableSet.univ, preimage_univ]
  let : IsFiniteMeasure W.variation := ⟨hMass ▸ measure_lt_top A.variation univ⟩
  let R := latticeFundamentalRadius basis + (B : ℝ)
  have hR : 0 ≤ R := add_nonneg (latticeFundamentalRadius_nonneg basis) B.coe_nonneg
  obtain ⟨J, hJ, F, K, hF, hFLen, hFSum⟩ := exists_mass_additive_simplePlanarLoopFamily
    (isCompact_closedBall (0 : Plane) R) ⟨0, mem_closedBall_self hR⟩ G (fun j => (hG j).1)
    (fun j => (hG j).2.1) (fun j => (hG j).2.2) W hGLen hGSum
  let := hJ
  have hSum := variation_eq_sum_of_simplePlanarLoopRepresentation F (fun j => (hF j).1)
    (fun j => (hF j).2.2.2) W hFLen hFSum
  have hZero : W.variation (π ⁻¹' S)ᶜ = 0 := by
    have he := SupportedLoopFamily.variation_compl_eq_zero_of_represents hD₀ hS
    rwa [hWVar, Measure.map_apply hπ.measurable hS.compl, preimage_compl] at he
  have hSummed : (∑' j, (planePathVectorMeasure (F j)).variation (π ⁻¹' S)ᶜ) = 0 := by
    simpa only [hSum, Measure.sum_apply _ (hS.preimage hπ.measurable).compl] using hZero
  obtain ⟨S', hSS', hS'Finite, hS'I, hFSupp⟩ := hCarrier J F K (fun j => ⟨(hF j).1, (hF j).2.2.2⟩)
    (fun j => bot_unique ((ENNReal.le_tsum j).trans_eq hSummed))
  have hSummable : Summable fun j => (eVariationOn (F j) univ).toReal :=
    ENNReal.summable_toReal (hFLen.trans_ne (measure_ne_top W.variation univ))
  obtain ⟨E, hE, he⟩ := projectPlanarDensity_eq_familyFilling_of_loop_representation hW F
    (fun j => (hF j).1) (fun j => (hF j).2.1) (fun j => (hF j).2.2.2) hSummable hFSum hS'Finite hS'I hFSupp
  have hEq : projectPlanarDensityL1 basis v = D₀.filling hSFinite hSI := by
    rw [he, SupportedLoopFamily.filling_eq_of_represents (hWProj ▸ hE)
      (SupportedLoopFamily.represents_of_subset hD₀ hSS') hS'Finite hS'I,
      D₀.filling_of_subset hSS' hSFinite hS'Finite hSI hS'I]
  exact ⟨k, hEq ▸ hStrong⟩

/-- Canonical loop-family fillings converge in `L¹` when their boundaries
converge weakly on smooth one-forms, their lengths converge to the limit
mass, and the common carrier for the limiting representation is closed. -/
theorem tendsto_familyFilling_of_weak_tendsto_closedCarrier {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) (U : ℕ → VectorMeasure (Torus basis) Plane)
    (hD : ∀ n, (D n).Represents (U n)) (hH : ∀ n, (μH[1] : Measure (Torus basis)) (H n) < ∞)
    (hI : ∀ n, ArcInessential (H n)) {S : Set (Torus basis)} (hS : IsClosed S)
    (D₀ : SupportedLoopFamily S) (A : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure A.variation]
    (hD₀ : D₀.Represents A) (hSFinite : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : ArcInessential S)
    (hLen : Tendsto (fun n => (D n).totalLength) atTop (𝓝 (A.variation.real univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval A ω))) :
    Tendsto (fun n => (D n).filling (hH n) (hI n)) atTop (𝓝 (D₀.filling hSFinite hSI)) := by
  refine tendsto_familyFilling_of_weak_tendsto_of_carrier D U hD hH hI hS.measurableSet D₀ A
    hD₀ hSFinite hSI (fun J _ F K hF hz => ?_) hLen hWeak
  have hp : IsClosed ((fun p : Plane => (p : Torus basis)) ⁻¹' S) := hS.preimage QuotientAddGroup.continuous_mk
  refine ⟨S, Subset.rfl, hSFinite, hSI, fun j => ?_⟩
  have hRange := range_subset_of_variation_planePathVectorMeasure_compl_eq_zero (hF j).1 (hF j).2 hp (hz j)
  rintro _ ⟨t, rfl⟩
  exact hRange (mem_range_self t)

/-- The same continuity holds for measurable inessential carriers, because
the projected simple-loop images enlarge the carrier only by a length-null set. -/
theorem tendsto_familyFilling_of_weak_tendsto_measuredCarrier {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) (U : ℕ → VectorMeasure (Torus basis) Plane)
    (hD : ∀ n, (D n).Represents (U n)) (hH : ∀ n, (μH[1] : Measure (Torus basis)) (H n) < ∞)
    (hI : ∀ n, ArcInessential (H n)) {S : Set (Torus basis)} (hS : MeasurableSet S)
    (D₀ : SupportedLoopFamily S) (A : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure A.variation]
    (hD₀ : D₀.Represents A) (hSFinite : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : MeasuredArcInessential S)
    (hLen : Tendsto (fun n => (D n).totalLength) atTop (𝓝 (A.variation.real univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval A ω))) :
    Tendsto (fun n => (D n).filling (hH n) (hI n)) atTop (𝓝 (D₀.filling hSFinite hSI.arcInessential)) := by
  refine tendsto_familyFilling_of_weak_tendsto_of_carrier D U hD hH hI hS D₀ A
    hD₀ hSFinite hSI.arcInessential (fun J _ F K hF hz => ?_) hLen hWeak
  let π (p : Plane) : Torus basis := p
  have hp : Measurable π := QuotientAddGroup.continuous_mk.measurable
  let E (j : J) : Set (Torus basis) := range (fun t : I => π (F j t))
  have hNull (j : J) : (μH[1] : Measure (Torus basis)) (E j \ S) = 0 := by
    let T := range (F j) \ π ⁻¹' S
    have he : E j \ S = π '' T := by
      ext q
      constructor
      · rintro ⟨⟨t, rfl⟩, ht⟩
        exact ⟨F j t, ⟨mem_range_self t, ht⟩, rfl⟩
      · rintro ⟨p, ⟨⟨t, rfl⟩, ht⟩, rfl⟩
        exact ⟨mem_range_self t, ht⟩
    have hT : (μH[1] : Measure Plane) T = 0 := by
      have h := hz j
      rwa [variation_planePathVectorMeasure_eq_hausdorffMeasure (hF j).1 (hF j).2,
        Measure.restrict_apply (hS.preimage hp).compl, inter_comm] at h
    have hLe : (μH[1] : Measure (Torus basis)) (π '' T) ≤ (μH[1] : Measure Plane) T := by
      simpa [π] using (lipschitzWith_torusProjection basis).hausdorffMeasure_image_le (d := 1) zero_le_one T
    rw [he]
    exact bot_unique (hLe.trans_eq hT)
  let S' := S ∪ ⋃ j, E j
  have hSub : S ⊆ S' := subset_union_left
  have hEq : S' =ᵐ[(μH[1] : Measure (Torus basis))] S := by
    apply ae_eq_set.mpr
    refine ⟨?_, by simp [sdiff_eq_empty.mpr hSub]⟩
    apply measure_mono_null (t := ⋃ j, E j \ S) _ (measure_iUnion_null hNull)
    rintro q ⟨hq, hqS⟩
    rcases hq with hq | hq
    · exact (hqS hq).elim
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨j, hj, hqS⟩
  refine ⟨S', hSub, ?_, hSI.arcInessential_of_ae_eq hEq, ?_⟩
  · rwa [measure_congr hEq]
  · exact fun j => (subset_iUnion E j).trans subset_union_right

end MinMax.FlatTorus
