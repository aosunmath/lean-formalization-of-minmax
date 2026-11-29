import MinMax.FlatTorus.PlaneGraphVariationAdditivity

/-!
# A graph cannot carry overlapping aligned simple paths in an indicator boundary

Each simple path contributes one copy of base length on its portion of
the graph. The bound for an indicator boundary rules out two copies.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal NNReal

set_option maxHeartbeats 1600000 in
/-- Two simple Lipschitz paths aligned with a bounded indicator boundary
have length-null overlap on any common Lipschitz graph. -/
theorem hausdorffMeasure_eq_zero_of_aligned_path_overlap_on_graph
    (u : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane)
    (hW : HasPlanarDensityBoundary u W) (f : Plane → ℝ) (hf : Measurable f)
    (hLo : ∀ p, 0 ≤ f p) (hHi : ∀ p, f p ≤ 1) (hu : u =ᵐ[volume] f)
    (F₁ F₂ : C(I, Plane)) {K₁ K₂ : ℝ≥0} (hF₁ : LipschitzWith K₁ F₁) (hF₂ : LipschitzWith K₂ F₂)
    (hInj₁ : InjOn (pathExtension F₁) (Ioo (0 : ℝ) 1))
    (hInj₂ : InjOn (pathExtension F₂) (Ioo (0 : ℝ) 1))
    (ν₁ ν₂ : Measure Plane) (hLe : ν₁ + ν₂ ≤ W.variation) (v : Plane → Plane)
    (hv : Integrable v W.variation)
    (i : Fin 2) (g : ℝ → ℝ) {L : ℝ≥0} (hg : LipschitzWith L g)
    (A : Set Plane) (hA : MeasurableSet A)
    (hPol : (W.variation.withDensityᵥ v).restrict A = W.restrict A)
    (hPol₁ : (ν₁.withDensityᵥ v).restrict A = (planePathVectorMeasure F₁).restrict A)
    (hPol₂ : (ν₂.withDensityᵥ v).restrict A = (planePathVectorMeasure F₂).restrict A)
    (hGraph : ∀ p ∈ A, p (1 - i) = g (p i))
    (hA₁ : A ⊆ pathExtension F₁ '' Ioo (0 : ℝ) 1)
    (hA₂ : A ⊆ pathExtension F₂ '' Ioo (0 : ℝ) 1) :
    (μH[1] : Measure Plane) A = 0 := by
  let e (x : ℝ) : Plane := WithLp.toLp 2 fun j => if j = i then x else g x
  let ℓ : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  let π (p : Plane) := p i
  have hπ : Measurable π := ℓ.continuous.measurable
  have heπ (x : ℝ) : π (e x) = x := by simp [e, π]
  have hπe (p : Plane) (hp : p ∈ A) : e (π p) = p := by
    ext j
    by_cases hj : j = i
    · subst j
      exact heπ (π p)
    · have hj' : j = 1 - i := by fin_cases i <;> fin_cases j <;> simp_all
      change (if j = i then p i else g (p i)) = p j
      rw [ite_eq_right hj, hj', hGraph p hp]
  have heLip : ∃ C : ℝ≥0, LipschitzWith C e := by
    let L' := max 1 L
    have hL' : LipschitzWith L' (fun x : ℝ => fun j : Fin 2 => if j = i then x else g x) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      apply (dist_pi_le_iff (mul_nonneg L'.coe_nonneg dist_nonneg)).mpr
      intro j
      by_cases hj : j = i
      · simp only [ite_eq_left hj]
        exact le_mul_of_one_le_left dist_nonneg (le_max_left 1 L)
      · simp only [ite_eq_right hj]
        exact (hg.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_right 1 L) dist_nonneg)
    exact ⟨_, (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 2 => ℝ)).comp hL'⟩
  obtain ⟨C, hLip⟩ := heLip
  let T := π '' A
  have hT : MeasurableSet T := by
    have hEq : T = e ⁻¹' A := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        change e (π p) ∈ A
        rw [hπe p hp]
        exact hp
      · intro hx
        exact ⟨e x, hx, heπ x⟩
    rw [hEq]
    exact hA.preimage hLip.continuous.measurable
  have hFinite : (volume : Measure ℝ) T ≠ ∞ := by
    let p := pathExtension F₁
    have hCont : Continuous (π ∘ p) := ℓ.continuous.comp (lipschitzWith_pathExtension hF₁).continuous
    have hCompact : IsCompact ((π ∘ p) '' Icc (0 : ℝ) 1) := isCompact_Icc.image hCont
    apply ne_top_of_le_ne_top (hCompact.measure_ne_top (μ := (volume : Measure ℝ)))
    apply measure_mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hA₁ hx
    exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  let G := {p : Plane | p (1 - i) = g (p i)}
  have hAG : A ⊆ G := hGraph
  let ℓ' : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) (1 - i)
  have hG : MeasurableSet G := (isClosed_eq ℓ'.continuous (hg.continuous.comp ℓ.continuous)).measurableSet
  have hTotal : (((vectorMeasureCoordinate W i).restrict A).map π).variation ≤ volume := by
    have hVG := variation_map_restrict_planeGraph (vectorMeasureCoordinate W i) i g
      hg.continuous.measurable G hG (fun _ h => h)
    have hVA := variation_map_restrict_planeGraph (vectorMeasureCoordinate W i) i g
      hg.continuous.measurable A hA hGraph
    have hGFlux := variation_map_restrict_planeGraph_le_volume_of_boundary u W hW f hf hLo hHi hu i g hg.continuous
    change (((vectorMeasureCoordinate W i).restrict G).map π).variation ≤ volume at hGFlux
    change (((vectorMeasureCoordinate W i).restrict A).map π).variation =
      (((vectorMeasureCoordinate W i).variation).restrict A).map π at hVA
    change (((vectorMeasureCoordinate W i).restrict G).map π).variation =
      (((vectorMeasureCoordinate W i).variation).restrict G).map π at hVG
    rw [hVA]
    exact (Measure.map_mono (Measure.restrict_mono_set _ hAG) hπ).trans (hVG.symm.trans_le hGFlux)
  have hAligned := add_variation_projected_planeGraph_coordinate_le W.variation ν₁ ν₂ hLe v hv i g
    hg.continuous.measurable A hA hGraph
  have hCoordEq {S T : VectorMeasure Plane Plane} (h : S.restrict A = T.restrict A) :
      (vectorMeasureCoordinate S i).restrict A = (vectorMeasureCoordinate T i).restrict A := by
    apply VectorMeasure.ext
    intro E hE
    have hEval := congrArg (fun V : VectorMeasure Plane Plane => V E i) h
    simpa only [VectorMeasure.restrict_apply _ hA hE, vectorMeasureCoordinate_apply] using hEval
  dsimp only at hAligned
  rw [hCoordEq hPol, hCoordEq hPol₁, hCoordEq hPol₂,
    variation_projected_simplePlanePath_coordinate_on_graph F₁ hF₁ hInj₁ i g A hA hGraph,
    variation_projected_simplePlanePath_coordinate_on_graph F₂ hF₂ hInj₂ i g A hA hGraph,
    inter_eq_self_of_subset_left hA₁, inter_eq_self_of_subset_left hA₂] at hAligned
  have hTwo : (volume : Measure ℝ).restrict T + volume.restrict T ≤ volume := hAligned.trans hTotal
  have hTwo' : (volume : Measure ℝ) T + volume T ≤ volume T := by
    simpa only [Measure.add_apply, Measure.restrict_apply hT, inter_self] using hTwo T
  have hZero : (volume : Measure ℝ) T = 0 := nonpos_iff_eq_zero.mp
    ((ENNReal.add_le_add_iff_left hFinite).mp (by simpa only [add_zero] using hTwo'))
  have hImage : e '' T = A := by
    ext p
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      rw [hπe y hy]
      exact hy
    · intro hp
      exact ⟨π p, mem_image_of_mem π hp, hπe p hp⟩
  have h := hLip.hausdorffMeasure_image_le (d := 1) zero_le_one T
  rw [hImage, hausdorffMeasure_real, hZero, mul_zero] at h
  exact le_antisymm h bot_le

end MinMax.FlatTorus
