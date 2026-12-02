import MinMax.FlatTorus.TorusArcChartTransition
import MinMax.FlatTorus.TorusArcParameterSpeed
import MinMax.VolumeSpectrum.CompactDerivativeOrderPatches

/-! # Compact arc parameter patches with lower distance bounds -/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Distances along a lifted Lipschitz arc agree with intrinsic torus
distances for sufficiently close parameters. -/
theorem exists_dist_liftTorusPath_eq_of_small_parameter_dist
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) :
    let F := liftTorusPath basis x γ hx
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : I, dist u v ≤ δ → dist (γ u) (γ v) = dist (F u) (F v) := by
  intro F
  obtain ⟨R, hR, hIso⟩ := exists_torusProjection_edist_eq_of_lt basis
  let D := (K : ℝ) + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  let δ := R / D
  have hδ : 0 < δ := div_pos hR hD
  refine ⟨δ, hδ, fun u v huv => ?_⟩
  have hShort : dist (F u) (F v) < R := by
    calc
      dist (F u) (F v) ≤ (K : ℝ) * dist u v :=
        (lipschitzWith_liftTorusPath basis x γ hx hγ).dist_le_mul u v
      _ ≤ (K : ℝ) * δ := mul_le_mul_of_nonneg_left huv K.coe_nonneg
      _ < D * δ := mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hδ
      _ = R := by dsimp only [δ]; field_simp
  have h := hIso (F u) (F v) hShort
  change edist ((liftTorusPath basis x γ hx u : Plane) : Torus basis)
    ((liftTorusPath basis x γ hx v : Plane) : Torus basis) = edist (F u) (F v) at h
  rw [congrFun (liftTorusPath_lifts basis x γ hx) u, congrFun (liftTorusPath_lifts basis x γ hx) v] at h
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using congrArg ENNReal.toReal h

/-- A full-variation cover in one arc parameter gives a full-length cover
of its trace by the images of the parameter patches. -/
theorem hausdorffMeasure_range_sdiff_iUnion_arcImages_eq_zero
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    (P : ℕ → Set I) (hP : ∀ i, MeasurableSet (P i))
    (hCover : torusArcParameterVariation x γ hx (⋃ i, P i)ᶜ = 0) :
    (μH[1] : Measure (Torus basis)) (range γ \ ⋃ i, γ '' P i) = 0 := by
  let S := range γ \ ⋃ i, γ '' P i
  let e := (γ.continuous.isClosedEmbedding hInj).measurableEmbedding
  have hS : MeasurableSet S := e.measurableSet_range.diff
    (MeasurableSet.iUnion fun i => e.measurableSet_image' (hP i))
  have hPre : γ ⁻¹' S = (⋃ i, P i)ᶜ := by
    change γ ⁻¹' (range γ \ ⋃ i, γ '' P i) = _
    rw [preimage_sdiff, preimage_range, preimage_iUnion]
    simp only [preimage_image_eq _ hInj, ← compl_eq_univ_sdiff]
  have h := torusArcParameterVariation_preimage_eq_hausdorff x γ hx hγ hInj hS sdiff_subset
  rw [hPre, hCover] at h
  exact h.symm

/-- Compact lower-distance patches for the coordinate functions of a lift
give compact torus patches, once they cover every nonzero velocity. -/
theorem exists_compact_torusArc_patches_of_coordinate_distance_cover
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    (Q : Fin 2 → ℕ → Set ℝ) (hQ : ∀ i n, IsCompact (Q i n)) {δ : ℝ}
    (hMesh : ∀ i n, ∀ u ∈ Q i n, ∀ v ∈ Q i n, dist u v ≤ δ)
    (hIso : ∀ u v : I, dist u v ≤ δ →
      dist (γ u) (γ v) = dist (liftTorusPath basis x γ hx u) (liftTorusPath basis x γ hx v))
    (hLower : ∀ i n, ∃ m : ℝ, 0 < m ∧ ∀ u ∈ Q i n, ∀ v ∈ Q i n,
      m * dist u v ≤ dist ((pathExtension (liftTorusPath basis x γ hx) u) i)
        ((pathExtension (liftTorusPath basis x γ hx) v) i))
    (hCover : ∀ t ∈ Ioo (0 : ℝ) 1, planePathVelocity (liftTorusPath basis x γ hx) t ≠ 0 →
      ∃ i n, t ∈ Q i n) :
    ∃ P : ℕ → Set I, (∀ n, IsCompact (P n)) ∧
      torusArcParameterVariation x γ hx (⋃ n, P n)ᶜ = 0 ∧
      ∀ n, ∃ m : ℝ, 0 < m ∧ ∀ u ∈ P n, ∀ v ∈ P n, m * dist u v ≤ dist (γ u) (γ v) := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin 2 × ℕ)
  let F := liftTorusPath basis x γ hx
  let P (n : ℕ) : Set I := Subtype.val ⁻¹' Q (e n).1 (e n).2
  have hP (n : ℕ) : IsCompact (P n) := ((hQ _ _).isClosed.preimage continuous_subtype_val).isCompact
  refine ⟨P, hP, ?_, ?_⟩
  · apply torusArcParameterVariation_compl_eq_zero_of_velocity_covered x γ hx hγ hInj
      (MeasurableSet.iUnion fun n => (hP n).isClosed.measurableSet)
    intro t ht hNonzero
    obtain ⟨i, n, hn⟩ := hCover t ht hNonzero
    obtain ⟨j, hj⟩ := he (i, n)
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    change ((projIcc 0 1 zero_le_one t : I) : ℝ) ∈ Q (e j).1 (e j).2
    rwa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht), hj]
  · intro n
    obtain ⟨m, hm, hBound⟩ := hLower (e n).1 (e n).2
    refine ⟨m, hm, fun u hu v hv => ?_⟩
    have hDist : dist u v ≤ δ := hMesh _ _ (u : ℝ) hu (v : ℝ) hv
    have hLift (w : I) : pathExtension F (w : ℝ) = F w :=
      congrArg F (projIcc_of_mem zero_le_one w.property)
    have h := hBound (u : ℝ) hu (v : ℝ) hv
    change m * dist u v ≤ dist ((pathExtension F (u : ℝ)) (e n).1)
      ((pathExtension F (v : ℝ)) (e n).1) at h
    rw [hLift, hLift] at h
    rw [hIso u v hDist]
    refine h.trans ?_
    simpa only [dist_eq_norm, PiLp.sub_apply] using PiLp.norm_apply_le (F u - F v) (e n).1

/-- Countably many compact bi-Lipschitz parameter patches carry all the
variation of an embedded torus arc. -/
theorem exists_compact_biLipschitz_torusArc_patches
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ) :
    ∃ P : ℕ → Set I, (∀ n, IsCompact (P n)) ∧
      torusArcParameterVariation x γ hx (⋃ n, P n)ᶜ = 0 ∧
      ∀ n, ∃ m : ℝ, 0 < m ∧ ∀ u ∈ P n, ∀ v ∈ P n, m * dist u v ≤ dist (γ u) (γ v) := by
  let F := liftTorusPath basis x γ hx
  let f (i : Fin 2) (t : ℝ) := pathExtension F t i
  obtain ⟨δ, hδ, hIso⟩ := exists_dist_liftTorusPath_eq_of_small_parameter_dist x γ hx hγ
  obtain ⟨e, he⟩ := exists_surjective_nat SignedSlopePatchIndex
  let Q (i : Fin 2) (n : ℕ) := signedSlopePatch (f i) δ (e n)
  let coordinate (i : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have hCont (i : Fin 2) : Continuous (f i) :=
    (coordinate i).continuous.comp
      (lipschitzWith_pathExtension (lipschitzWith_liftTorusPath basis x γ hx hγ)).continuous
  have hQ (i : Fin 2) (n : ℕ) : IsCompact (Q i n) := isCompact_signedSlopePatch (hCont i) δ (e n)
  refine exists_compact_torusArc_patches_of_coordinate_distance_cover x γ hx hγ hInj Q hQ
    (fun i n u hu v hv => (dist_le_diam_of_mem (hQ i n).isBounded hu hv).trans
      (diam_signedSlopePatch_le hδ.le (e n))) hIso ?_ ?_
  · intro i n
    exact ⟨signedSlopeConstant (e n), signedSlopeConstant_pos _, fun _ hu _ hv => signedSlopePatch_dist_le _ hu hv⟩
  · intro t ht hNonzero
    have hCoord : ∃ i : Fin 2, deriv (f i) t ≠ 0 := by
      by_contra! h
      apply hNonzero
      ext i
      exact h i
    obtain ⟨i, hi⟩ := hCoord
    obtain ⟨m, hm⟩ := mem_signedSlopePatch_of_deriv_ne_zero hδ (Ioo_subset_Icc_self ht) hi
    obtain ⟨n, hn⟩ := he m
    exact ⟨i, n, by simpa only [Q, hn] using hm⟩

end MinMax.FlatTorus
