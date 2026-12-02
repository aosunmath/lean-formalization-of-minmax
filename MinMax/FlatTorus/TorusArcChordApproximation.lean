import MinMax.FlatTorus.TorusRectifiableArcCells
import MinMax.FlatTorus.TorusReferenceFilling
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # Flat error between an embedded arc and its endpoint chord -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology UniformSpace unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The flat distance to the projected chord of a lift of a Lipschitz arc
is bounded by one quarter of the squared arc length. -/
theorem dist_torusArcGeneratedInAmbientCompletion_chord_le (x : Plane)
    {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0}
    (hγ : LipschitzWith K γ) (U : torusArcGeneratedOneChains basis)
    (hU : U.val = torusPathVectorMeasure x γ hx) :
    dist (torusArcGeneratedInAmbientCompletion basis U)
      (torusPolyhedralOneChainModTwo basis
        (torusPolyhedralSegment basis x (liftTorusPath basis x γ hx 1)) : TorusAmbientFlatChains basis) ≤
      (eVariationOn γ univ).toReal ^ 2 / 4 := by
  let Q := torusPolyhedralSegment basis x (liftTorusPath basis x γ hx 1)
  let F (P : torusPolyhedralOneChains basis) : TorusAmbientFlatChains basis :=
    torusPolyhedralOneChainModTwo basis P
  let C : ℝ := (eVariationOn γ univ).toReal ^ 2 / 4
  obtain ⟨P, u, hP, hu, huInt, hTrace⟩ := hasTorusAmbientArcApproximation_torusArcGeneratedInAmbientCompletion U
  rw [hU] at hTrace
  obtain ⟨v, hvInt, hv, hBd⟩ := exists_integralDensity_torusPath_sub_chord x γ hx hγ
  have hChord (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property v =
      vectorMeasureOneFormEval (torusPathVectorMeasure x γ hx) ω.val -
        vectorMeasureOneFormEval Q.val ω.val := by
    change (∫ q, v q * exteriorDerivativeCoefficient ω.val q ∂latticeArea basis) = _
    rw [hBd ω.val ω.property]
    change _ - _ = _ - vectorMeasureOneFormEval
      (torusSegmentVectorMeasure basis x (liftTorusPath basis x γ hx 1)) ω.val
    rw [vectorMeasureOneFormEval_torusSegment]
    rfl
  change dist (torusArcGeneratedInAmbientCompletion basis U) (F Q) ≤ C
  have hLim : Tendsto (fun n => ‖u n‖ + C) atTop (𝓝 C) := by
    have hNorm : Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hu
    simpa only [zero_add] using hNorm.add (tendsto_const_nhds (x := C))
  apply le_of_tendsto_of_tendsto' (hP.dist (tendsto_const_nhds (x := F Q))) hLim
  intro n
  exact (dist_polyhedral_approximation_le _ (P n) Q (u n) v (huInt n) hvInt
    (hTrace n) hChord).trans (add_le_add_right hv _)

/-- The flat error of replacing a subarc by its lifted chord is quadratic
in the length of its parameter interval. -/
theorem dist_torusSubarcInAmbientCompletion_chord_le (x : Plane)
    {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0}
    (hγ : LipschitzWith K γ) (s t : I) :
    let F := liftTorusPath basis x γ hx
    ∀ U : torusArcGeneratedOneChains basis,
      U.val = torusPathVectorMeasure (F s) (torusPathSubarc γ s t)
        (congrFun (liftTorusPath_lifts basis x γ hx) s) →
      dist (torusArcGeneratedInAmbientCompletion basis U)
        (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis (F s) (F t)) :
          TorusAmbientFlatChains basis) ≤ ((K : ℝ) * dist s t) ^ 2 / 4 := by
  intro F U hU
  let η := torusPathSubarc γ s t
  let hSource := congrFun (liftTorusPath_lifts basis x γ hx) s
  have hη : LipschitzWith (K * nndist s t) η :=
    hγ.comp (lipschitzWith_arcIntervalParameter s t)
  have h := dist_torusArcGeneratedInAmbientCompletion_chord_le (F s) η hSource hη U hU
  have hEnd : liftTorusPath basis (F s) η hSource 1 = F t := by
    rw [show η = torusPathSubarc γ s t from rfl, liftTorusPath_torusPathSubarc x γ hx s t]
    change F (arcIntervalParameter s t 1) = F t
    simp [arcIntervalParameter]
  rw [hEnd] at h
  have hLength₀ : eVariationOn η univ ≤ ((K * nndist s t : ℝ≥0) : ℝ≥0∞) := by
    rw [← eVariationOn_liftTorusPath basis (F s) η hSource, ← eVariationOn_pathExtension]
    have hLift := lipschitzWith_liftTorusPath basis (F s) η hSource hη
    simpa only [sub_zero, ENNReal.ofReal_one, mul_one] using
      eVariationOn_Icc_le_of_lipschitz (lipschitzWith_pathExtension hLift) 0 1
  have hLength : (eVariationOn η univ).toReal ≤ (K : ℝ) * dist s t := by
    simpa only [ENNReal.coe_toReal, NNReal.coe_mul, coe_nndist] using
      ENNReal.toReal_mono ENNReal.coe_ne_top hLength₀
  exact h.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ ENNReal.toReal_nonneg hLength 2) (by norm_num))

/-- Short lifted segments with the same ordered torus endpoints determine
the same oriented polyhedral chain. The shortness threshold is uniform. -/
theorem exists_eq_torusPolyhedralSegment_of_same_endpoints (basis : LatticeBasis) :
    ∃ r : ℝ, 0 < r ∧ ∀ {a b c d : Plane}, (a : Torus basis) = (c : Torus basis) →
      (b : Torus basis) = (d : Torus basis) → dist a b < r → dist c d < r →
      torusPolyhedralSegment basis a b = torusPolyhedralSegment basis c d := by
  obtain ⟨R, hR, hLocal⟩ := exists_torusProjection_edist_eq_of_lt basis
  refine ⟨R / 2, half_pos hR, fun {a b c d} hStart hEnd hab hcd => ?_⟩
  have hProjections : ((b - a : Plane) : Torus basis) = ((d - c : Plane) : Torus basis) := by
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, hStart, hEnd]
  have hDist : dist (b - a) (d - c) < R := by
    have hab' : ‖b - a‖ < R / 2 := by rwa [← dist_eq_norm, dist_comm]
    have hcd' : ‖d - c‖ < R / 2 := by rwa [← dist_eq_norm, dist_comm]
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hDisplacement : b - a = d - c := by
    have h := hLocal (b - a) (d - c) hDist
    rw [hProjections, edist_self] at h
    exact edist_eq_zero.mp h.symm
  let z : lattice basis := ⟨a - c, QuotientAddGroup.eq_iff_sub_mem.mp hStart⟩
  have h₁ : c + (z : Plane) = a := by
    change c + (a - c) = a
    abel
  have h₂ : d + (z : Plane) = b := by
    change d + (a - c) = b
    calc
      d + (a - c) = (d - c) + a := by abel
      _ = (b - a) + a := by rw [hDisplacement]
      _ = b := sub_add_cancel _ _
  simpa only [h₁, h₂] using torusPolyhedralSegment_add_lattice (basis := basis) c d z

/-- A finite disjoint family of subarcs can be replaced by the sum of
its chords, with flat error at most the sum of the individual bounds. -/
theorem exists_torusArcGenerated_restrict_disjoint_Ioo_close_chords
    {J : Type*} [Fintype J] (x : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    (l r : J → I) (hOrder : ∀ j, l j ≤ r j)
    (hDis : Pairwise (Disjoint on fun j => Ioo (l j) (r j))) :
    let F := liftTorusPath basis x γ hx
    ∃ U : torusArcGeneratedOneChains basis,
      U.val = (torusPathVectorMeasure x γ hx).restrict (γ '' (⋃ j, Ioo (l j) (r j))) ∧
      dist (torusArcGeneratedInAmbientCompletion basis U)
        (∑ j, (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis (F (l j)) (F (r j))) :
          TorusAmbientFlatChains basis)) ≤ ∑ j, ((K : ℝ) * dist (l j) (r j)) ^ 2 / 4 := by
  classical
  intro F
  let V := torusPathVectorMeasure x γ hx
  let A := torusArcGeneratedInAmbientCompletion basis
  let P (j : J) : TorusAmbientFlatChains basis :=
    torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis (F (l j)) (F (r j)))
  have hEach (j : J) : ∃ W : torusArcGeneratedOneChains basis,
      W.val = V.restrict (γ '' Ioo (l j) (r j)) ∧
      dist (A W) (P j) ≤ ((K : ℝ) * dist (l j) (r j)) ^ 2 / 4 := by
    rcases (hOrder j).eq_or_lt with he | hlt
    · have hZero : torusPolyhedralSegment basis (F (l j)) (F (l j)) = 0 :=
        Subtype.ext (torusSegmentVectorMeasure_self _)
      exact ⟨0, by simp [← he], by simp [P, ← he, hZero, Completion.coe_zero]⟩
    · obtain ⟨W, hW, _⟩ := exists_torusArcGenerated_restrict_image_Icc x γ hx hγ hInj hlt
      refine ⟨W, hW.trans (restrict_torusPathVectorMeasure_image_Icc_eq_image_Ioo x γ hx hγ hInj _ _), ?_⟩
      exact dist_torusSubarcInAmbientCompletion_chord_le x γ hx hγ (l j) (r j) W
        (hW.trans (restrict_torusPathVectorMeasure_image_Icc x γ hx hγ hInj _ _ hlt.le))
  choose W hW hDist using hEach
  refine ⟨∑ j, W j, ?_, ?_⟩
  · rw [restrict_torusPathVectorMeasure_image_iUnion_Ioo_eq_sum x γ hx hInj l r hDis]
    exact (map_sum (torusArcGeneratedOneChains basis).subtype W Finset.univ).trans
      (Finset.sum_congr rfl fun j _ => hW j)
  · change dist (A (∑ j, W j)) (∑ j, P j) ≤ _
    rw [map_sum A, dist_eq_norm, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← dist_eq_norm]
    exact hDist j

/-- If disjoint parameter intervals have mesh at most `δ`, the flat error
of the chord replacement is at most `K² δ / 4`. -/
theorem exists_torusArcGenerated_restrict_disjoint_Ioo_close_chords_of_mesh
    {J : Type*} [Fintype J] (x : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    (l r : J → I) (hOrder : ∀ j, l j ≤ r j)
    (hDis : Pairwise (Disjoint on fun j => Ioo (l j) (r j)))
    {δ : ℝ} (hδ : 0 ≤ δ) (hMesh : ∀ j, dist (l j) (r j) ≤ δ) :
    let F := liftTorusPath basis x γ hx
    ∃ U : torusArcGeneratedOneChains basis,
      U.val = (torusPathVectorMeasure x γ hx).restrict (γ '' (⋃ j, Ioo (l j) (r j))) ∧
      dist (torusArcGeneratedInAmbientCompletion basis U)
        (∑ j, (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis (F (l j)) (F (r j))) :
          TorusAmbientFlatChains basis)) ≤ (K : ℝ) ^ 2 * δ / 4 := by
  intro F
  obtain ⟨U, hU, h⟩ := exists_torusArcGenerated_restrict_disjoint_Ioo_close_chords x γ hx hγ hInj l r hOrder hDis
  refine ⟨U, hU, h.trans ?_⟩
  have hLen (j : J) : (volume : Measure I).real (Ioo (l j) (r j)) = dist (l j) (r j) := by
    have h₀ : ((l j : I) : ℝ) ≤ (r j : I) := hOrder j
    rw [measureReal_def, unitInterval.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h₀),
      Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₀)]
    ring
  have hTotal : ∑ j, dist (l j) (r j) ≤ 1 := by
    simp_rw [← hLen]
    rw [← measureReal_iUnion_fintype hDis (fun _ => measurableSet_Ioo)]
    exact measureReal_le_one
  calc
    (∑ j, ((K : ℝ) * dist (l j) (r j)) ^ 2 / 4)
        ≤ ∑ j, ((K : ℝ) ^ 2 * δ / 4) * dist (l j) (r j) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        ((K : ℝ) * dist (l j) (r j)) ^ 2 / 4 =
            ((K : ℝ) ^ 2 / 4) * (dist (l j) (r j) * dist (l j) (r j)) := by ring
        _ ≤ ((K : ℝ) ^ 2 / 4) * (δ * dist (l j) (r j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hMesh j) dist_nonneg) (by positivity)
        _ = _ := by ring
    _ = ((K : ℝ) ^ 2 * δ / 4) * ∑ j, dist (l j) (r j) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((K : ℝ) ^ 2 * δ / 4) * 1 := mul_le_mul_of_nonneg_left hTotal (by positivity)
    _ = _ := mul_one _

end MinMax.FlatTorus
