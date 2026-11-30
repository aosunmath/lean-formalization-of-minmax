import MinMax.FlatTorus.TorusPrefixRestrictionBounds

/-!
# Transferring a fixed box trace estimate to torus squares

A smooth cutoff lifts an indicator to an injective planar sheet with a
controlled norm and boundary mass. The box trace estimate then transfers
to the projected square.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set
open scoped ENNReal

private abbrev π (basis : LatticeBasis) (p : Plane) : Torus basis := p

/-- A fixed planar trace estimate for a measurable set in one small
covering sheet gives a torus indicator restriction estimate. The sheet
radius is uniform in the center, cut set, and original filling. -/
theorem exists_uniform_torusIndicatorRestrictionBound_of_planar_trace (basis : LatticeBasis) :
    ∃ R > 0, ∀ (o : Plane) (S : Set Plane) (hS : MeasurableSet S), S ⊆ ball o R →
      (∀ Q : ℝ, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        ∀ (v : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane),
          ∀ [IsFiniteMeasure W.variation], HasPlanarDensityBoundary v W →
            (∀ᵐ p ∂(volume : Measure Plane), 0 ≤ v p ∧ v p ≤ 1) →
            (∀ᵐ p ∂(volume : Measure Plane), p ∉ closedBall (0 : Plane) Q → v p = 0) →
            ∃ Z : VectorMeasure Plane Plane, IsFiniteMeasure Z.variation ∧
              HasPlanarDensityBoundary (densitySplice S hS 0 v) Z ∧
              Z.variation.real univ ≤ A * W.variation.real univ + B * ‖v‖) →
      HasTorusIndicatorRestrictionBound (π basis '' S) (measurableSet_image_torusProjection hS) := by
  obtain ⟨R₀, hR₀, hInj⟩ := exists_uniform_torusProjection_injOn_ball basis
  let R := R₀ / 4
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR, fun o S hS hSmall hTrace => ?_⟩
  let χ : ContDiffBump o := ⟨R, R₀ / 3, hR, by dsimp [R]; linarith⟩
  let V := ball o R₀
  let Q := ‖o‖ + χ.rOut
  have hχSupp : tsupport (χ : Plane → ℝ) ⊆ V := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by change R₀ / 3 < R₀; linarith)
  have hRle : R ≤ R₀ := by dsimp [R]; linarith
  have hSheet : S ⊆ V := hSmall.trans (ball_subset_ball hRle)
  have hNormBall : closedBall o χ.rOut ⊆ closedBall (0 : Plane) Q := by
    intro p hp
    rw [mem_closedBall, dist_zero_right]
    have h := dist_triangle p o (0 : Plane)
    rw [dist_zero_right p, dist_zero_right o] at h
    exact h.trans (by dsimp [Q]; linarith [mem_closedBall.mp hp])
  have hSupportBall : S ⊆ closedBall (0 : Plane) Q := hSmall.trans
    ((ball_subset_closedBall : ball o R ⊆ closedBall o R).trans
      ((closedBall_subset_closedBall χ.rIn_lt_rOut.le).trans hNormBall))
  obtain ⟨L, hL⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  let C := 2 * max L 0
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨A, B, hA, hB, hCut⟩ := hTrace Q
  refine ⟨A, A * C + B, hA, add_nonneg (mul_nonneg hA hC) hB, fun u => ?_⟩
  obtain ⟨U, hUfin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff u.val.val).mp u.property
  let _ := hUfin
  obtain ⟨f, hf, hfBound, hEq, hfNonneg⟩ := exists_bounded_torusIndicator_representative u.val
  obtain ⟨v, W, hv, hWfin, hW, hVnorm, hWmass⟩ := exists_planarDensityBoundary_of_cutoff_torus_lift_le
    u.val.val f hf hfBound hEq U hU V isOpen_ball measure_ball_lt_top.ne (hInj o)
    χ (χ.contDiff (n := 1)) hχSupp (fun p => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one) L hL
  let _ := hWfin
  have hvRange : ∀ᵐ p ∂(volume : Measure Plane), 0 ≤ v p ∧ v p ≤ 1 := by
    filter_upwards [hv] with p hp
    rw [hp]
    have h := (Real.norm_of_nonneg (hfNonneg (π basis p))) ▸ hfBound (π basis p)
    exact ⟨mul_nonneg χ.nonneg (hfNonneg _),
      (mul_le_mul_of_nonneg_left h χ.nonneg).trans (by simpa using χ.le_one (x := p))⟩
  have hvSupport : ∀ᵐ p ∂(volume : Measure Plane), p ∉ closedBall (0 : Plane) Q → v p = 0 := by
    filter_upwards [hv] with p hp hOut
    have hFar : χ.rOut ≤ dist p o := by
      by_contra! h
      exact hOut (hNormBall (ball_subset_closedBall h))
    rw [hp, χ.zero_of_le_dist hFar, zero_mul]
  obtain ⟨Z, hZfin, hZ, hZmass⟩ := hCut v W hW hvRange hvSupport
  let _ := hZfin
  have hvAgree : ∀ᵐ p ∂(volume : Measure Plane), p ∈ S → v p = f (π basis p) := by
    filter_upwards [hv] with p hp hMem
    have hχOne : χ p = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall (hSmall hMem))
    rw [hp, hχOne, one_mul]
  have hProjected := torusAreaDensityPerimeter_restrict_le_of_planar S hS
    (measurableSet_image_torusProjection hS) ((hInj o).mono hSheet) hSupportBall
    u.val.val v f hEq hvAgree Z hZ
  refine hProjected.trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top Z.variation univ)]
  apply ENNReal.ofReal_le_ofReal
  rw [torusAreaDensityPerimeter_eq_variation_univ u.val.val U hU]
  change Z.variation.real univ ≤ A * U.variation.real univ + (A * C + B) * ‖u.val.val‖
  calc
    _ ≤ A * W.variation.real univ + B * ‖v‖ := hZmass
    _ ≤ A * (U.variation.real univ + C * ‖u.val.val‖) + B * ‖u.val.val‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hWmass hA) (mul_le_mul_of_nonneg_left hVnorm hB)
    _ = _ := by ring

/-- A fixed nonnegative planar box restriction bound gives fixed bounds
for the projected squares of sufficiently small side on the torus. -/
theorem exists_uniform_torusSquareRestrictionBound_of_planar_trace
    (basis : LatticeBasis)
    (hTrace : ∀ (o : Plane) (r : ℝ), 0 < r → ∀ Q : ℝ,
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        ∀ (v : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane),
        ∀ [IsFiniteMeasure W.variation], HasPlanarDensityBoundary v W →
          (∀ᵐ p ∂(volume : Measure Plane), 0 ≤ v p ∧ v p ≤ 1) →
          (∀ᵐ p ∂(volume : Measure Plane), p ∉ closedBall (0 : Plane) Q → v p = 0) →
          ∃ Z : VectorMeasure Plane Plane, IsFiniteMeasure Z.variation ∧
            HasPlanarDensityBoundary (densitySplice (planarOpenBox (o 0) (o 0 + r) (o 1) (o 1 + r))
              (measurableSet_planarOpenBox _ _ _ _) 0 v) Z ∧
            Z.variation.real univ ≤ A * W.variation.real univ + B * ‖v‖) :
    ∃ R > 0, ∀ (o : Plane) (r : ℝ), 0 < r → 2 * r < R →
      HasTorusIndicatorRestrictionBound (π basis '' planarDyadicSquare o r)
        (measurableSet_image_torusProjection (measurableSet_planarDyadicSquare _ _)) := by
  obtain ⟨R, hR, hTransfer⟩ := exists_uniform_torusIndicatorRestrictionBound_of_planar_trace basis
  refine ⟨R, hR, fun o r hr hSmall => ?_⟩
  exact hTransfer o _ (measurableSet_planarDyadicSquare o r)
    ((planarDyadicSquare_subset_closedBall o r).trans (closedBall_subset_ball hSmall)) (fun Q => by
      obtain ⟨A, B, hA, hB, hCut⟩ := hTrace o r hr Q
      refine ⟨A, B, hA, hB, fun v W _ hW hvRange hvSupport => ?_⟩
      simpa only [densitySplice_planarDyadicSquare_eq_planarOpenBox o r v]
        using hCut v W hW hvRange hvSupport)

end MinMax.FlatTorus
