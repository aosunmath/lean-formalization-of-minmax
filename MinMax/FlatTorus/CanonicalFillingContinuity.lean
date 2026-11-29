import MinMax.FlatTorus.PlanarSimpleLoopDecomposition

/-!
# Continuity of canonical loop-family fillings

Weak convergence of the torus boundary measures and convergence of the
representing lengths identify all subsequential filling limits. For a
closed arc-inessential limit carrier, no cancellation under projection
puts every simple component into that carrier.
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
    have he := SupportedLoopFamily.variation_compl_eq_zero_of_represents hD₀ hS.measurableSet
    rwa [hWVar, Measure.map_apply hπ.measurable hS.measurableSet.compl, preimage_compl] at he
  have hFSupp (j : J) : range (fun t : I => (F j t : Torus basis)) ⊆ S := by
    have hSummed : (∑' j, (planePathVectorMeasure (F j)).variation (π ⁻¹' S)ᶜ) = 0 := by
      simpa only [hSum, Measure.sum_apply _ (hS.preimage hπ).measurableSet.compl] using hZero
    have hz : (planePathVectorMeasure (F j)).variation (π ⁻¹' S)ᶜ = 0 :=
      bot_unique ((ENNReal.le_tsum j).trans_eq hSummed)
    have hRange := range_subset_of_variation_planePathVectorMeasure_compl_eq_zero
      (hF j).1 (hF j).2.2.2 (hS.preimage hπ) hz
    rintro _ ⟨t, rfl⟩
    exact hRange (mem_range_self t)
  have hSummable : Summable fun j => (eVariationOn (F j) univ).toReal :=
    ENNReal.summable_toReal (hFLen.trans_ne (measure_ne_top W.variation univ))
  obtain ⟨E, hE, he⟩ := projectPlanarDensity_eq_familyFilling_of_loop_representation hW F
    (fun j => (hF j).1) (fun j => (hF j).2.1) (fun j => (hF j).2.2.2) hSummable hFSum hSFinite hSI hFSupp
  have hEq : projectPlanarDensityL1 basis v = D₀.filling hSFinite hSI :=
    he.trans (SupportedLoopFamily.filling_eq_of_represents (hWProj ▸ hE) hD₀ hSFinite hSI)
  exact ⟨k, hEq ▸ hStrong⟩

end MinMax.FlatTorus
