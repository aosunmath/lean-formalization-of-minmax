import MinMax.FlatTorus.TorusFourierAveraging

/-!
# Strict approximation by torus Fourier densities

A positive Fourier kernel approximates a localized averaging kernel.
The averaging estimate gives the strong `L¹` approximation, and the
boundary comparison gives the sharp mass bound. Lower semicontinuity
then gives convergence of boundary masses.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology

variable {basis : LatticeBasis}

set_option maxHeartbeats 1200000 in
/-- A torus density of finite boundary mass is approximated in `L¹`
by a Fourier density whose boundary mass is no greater. -/
theorem exists_fourierDensity_norm_sub_lt_of_finiteBoundary
    (u : Lp ℝ 1 (latticeProbability basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω =
      vectorMeasureOneFormEval U ω.val) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : LatticePolygon basis) (f : P.continuousRealFourierSpace)
      (V : VectorMeasure (Torus basis) Plane), IsFiniteMeasure V.variation ∧
      ‖ContinuousMap.toLp 1 (latticeProbability basis) ℝ f.val - u‖ < ε ∧
      (∀ ω : SmoothTorusOneForm basis,
        densityBoundaryTrace basis (ContinuousMap.toLp 1 (latticeProbability basis) ℝ f.val) ω =
          vectorMeasureOneFormEval V ω.val) ∧ V.variation.real univ ≤ U.variation.real univ := by
  let μ := latticeProbability basis
  let L : C(Torus basis, ℝ) →L[ℝ] Lp ℝ 1 μ := ContinuousMap.toLp 1 μ ℝ
  have hL : ‖L‖ ≤ 1 := by
    simpa [L, measureUnivNNReal] using
      (ContinuousMap.toLp_norm_le (p := 1) (𝕜 := ℝ) (E := ℝ) μ)
  let B := U.variation.real univ
  have hB : 0 ≤ B := measureReal_nonneg
  have hVar : TorusVariationBound u B := by
    apply torusVariationBound_of_densityBoundaryTrace hB
    intro ω
    rw [hU ω, Real.norm_eq_abs, mul_comm]
    exact abs_vectorMeasureOneFormEval_le U ω.val.continuous.measurable ω.val.norm_coe_le_norm
  let r := ε / (2 * (B + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨κ, hκ₀, hκ₁, hκr⟩ := exists_torus_averaging_kernel (basis := basis) r hr
  have hClose : ‖L (torusAverage κ u) - u‖ ≤ B * r := norm_torusAverage_sub_le κ hκ₀ hκ₁ hκr u hB hVar
  have hBr : B * r ≤ ε / 2 := by
    have he : (B + 1) * r = ε / 2 := by dsimp [r]; field_simp
    exact (mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 1) hr.le).trans_eq he
  let δ := ε / (2 * (‖u‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨P, K, hK, hK₀, hK₁⟩ := exists_normalized_fourierKernel_norm_sub_lt κ hκ₀ hκ₁ hδ
  let f : P.continuousRealFourierSpace :=
    ⟨torusAverage K.val u, P.torusAverage_mem_continuousRealFourierSpace K u⟩
  obtain ⟨V, hVFin, hV, hM⟩ := exists_torusAverage_boundary_mass_le K.val hK₀ hK₁ u U hU
  refine ⟨P, f, V, hVFin, ?_, hV, hM⟩
  have hDiff : ‖L f.val - L (torusAverage κ u)‖ < ε / 2 := by
    rw [← map_sub]
    calc
      _ ≤ ‖L‖ * ‖f.val - torusAverage κ u‖ := L.le_opNorm _
      _ ≤ 1 * ‖f.val - torusAverage κ u‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ ≤ ‖u‖ * ‖K.val - κ‖ := by
        rw [one_mul]
        exact norm_torusAverage_sub_kernel_le K.val κ u
      _ ≤ (‖u‖ + 1) * ‖K.val - κ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖u‖ + 1) * δ := mul_lt_mul_of_pos_left hK (by positivity)
      _ = ε / 2 := by dsimp [δ]; field_simp
  have hTri : ‖L f.val - u‖ ≤ ‖L f.val - L (torusAverage κ u)‖ + ‖L (torusAverage κ u) - u‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
    exact dist_triangle _ _ _
  exact hTri.trans_lt (by linarith only [hDiff, hClose, hBr])

set_option maxHeartbeats 1400000 in
/-- A finite-boundary density with a prescribed constant tangent term is
approximated in `L¹` by a Fourier density without changing that term or
increasing the mass of the whole measure. -/
theorem exists_fourierDensity_norm_sub_lt_of_finiteBoundary_fixedTangent
    (u : Lp ℝ 1 (latticeProbability basis)) (z : Plane)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      densityBoundaryTrace basis u ω +
          (∫ q, ω.val q z ∂latticeProbability basis) =
        vectorMeasureOneFormEval U ω.val)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : LatticePolygon basis) (f : P.continuousRealFourierSpace)
      (V : VectorMeasure (Torus basis) Plane), IsFiniteMeasure V.variation ∧
      ‖ContinuousMap.toLp 1 (latticeProbability basis) ℝ f.val - u‖ < ε ∧
      (∀ ω : SmoothTorusOneForm basis,
        densityBoundaryTrace basis
            (ContinuousMap.toLp 1 (latticeProbability basis) ℝ f.val) ω +
            (∫ q, ω.val q z ∂latticeProbability basis) =
          vectorMeasureOneFormEval V ω.val) ∧
      V.variation.real univ ≤ U.variation.real univ := by
  let μ := latticeProbability basis
  let L : C(Torus basis, ℝ) →L[ℝ] Lp ℝ 1 μ := ContinuousMap.toLp 1 μ ℝ
  have hL : ‖L‖ ≤ 1 := by
    simpa [L, measureUnivNNReal] using
      (ContinuousMap.toLp_norm_le (p := 1) (𝕜 := ℝ) (E := ℝ) μ)
  let B := U.variation.real univ
  have hB : 0 ≤ B := measureReal_nonneg
  have hWhole (ω : SmoothTorusOneForm basis) :
      ‖densityBoundaryTrace basis u ω + (∫ q, ω.val q z ∂μ)‖ ≤ B * ‖ω.val‖ := by
    rw [hU ω, Real.norm_eq_abs, mul_comm]
    exact abs_vectorMeasureOneFormEval_le U ω.val.continuous.measurable ω.val.norm_coe_le_norm
  let Bz := B + ‖z‖
  have hBz : 0 ≤ Bz := add_nonneg hB (norm_nonneg z)
  have hPure (ω : SmoothTorusOneForm basis) :
      ‖densityBoundaryTrace basis u ω‖ ≤ Bz * ‖ω.val‖ := by
    have hConst := norm_integral_oneForm_apply_le ω.val z
    calc
      ‖densityBoundaryTrace basis u ω‖ =
          ‖(densityBoundaryTrace basis u ω + (∫ q, ω.val q z ∂μ)) -
            (∫ q, ω.val q z ∂μ)‖ := by ring_nf
      _ ≤ ‖densityBoundaryTrace basis u ω + (∫ q, ω.val q z ∂μ)‖ +
          ‖∫ q, ω.val q z ∂μ‖ := norm_sub_le _ _
      _ ≤ B * ‖ω.val‖ + ‖z‖ * ‖ω.val‖ := add_le_add (hWhole ω) hConst
      _ = Bz * ‖ω.val‖ := by dsimp [Bz]; ring
  have hVar : TorusVariationBound u Bz :=
    torusVariationBound_of_densityBoundaryTrace hBz hPure
  let r := ε / (2 * (Bz + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨κ, hκ₀, hκ₁, hκr⟩ := exists_torus_averaging_kernel (basis := basis) r hr
  have hClose : ‖L (torusAverage κ u) - u‖ ≤ Bz * r :=
    norm_torusAverage_sub_le κ hκ₀ hκ₁ hκr u hBz hVar
  have hBr : Bz * r ≤ ε / 2 := by
    have he : (Bz + 1) * r = ε / 2 := by dsimp [r]; field_simp
    exact (mul_le_mul_of_nonneg_right (by linarith : Bz ≤ Bz + 1) hr.le).trans_eq he
  let δ := ε / (2 * (‖u‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨P, K, hK, hK₀, hK₁⟩ :=
    exists_normalized_fourierKernel_norm_sub_lt κ hκ₀ hκ₁ hδ
  let f : P.continuousRealFourierSpace :=
    ⟨torusAverage K.val u, P.torusAverage_mem_continuousRealFourierSpace K u⟩
  obtain ⟨V, hVFin, hV, hM⟩ :=
    exists_torusAverage_fixedTangent_mass_le K.val hK₀ hK₁ u z U hU
  refine ⟨P, f, V, hVFin, ?_, hV, hM⟩
  have hDiff : ‖L f.val - L (torusAverage κ u)‖ < ε / 2 := by
    rw [← map_sub]
    calc
      _ ≤ ‖L‖ * ‖f.val - torusAverage κ u‖ := L.le_opNorm _
      _ ≤ 1 * ‖f.val - torusAverage κ u‖ :=
        mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ ≤ ‖u‖ * ‖K.val - κ‖ := by
        rw [one_mul]
        exact norm_torusAverage_sub_kernel_le K.val κ u
      _ ≤ (‖u‖ + 1) * ‖K.val - κ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖u‖ + 1) * δ := mul_lt_mul_of_pos_left hK (by positivity)
      _ = ε / 2 := by dsimp [δ]; field_simp
  have hTri : ‖L f.val - u‖ ≤
      ‖L f.val - L (torusAverage κ u)‖ + ‖L (torusAverage κ u) - u‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
    exact dist_triangle _ _ _
  exact hTri.trans_lt (by linarith only [hDiff, hClose, hBr])

set_option maxHeartbeats 1200000 in
/-- Fourier densities approximate a finite-boundary density strictly,
with strong `L¹` convergence and convergence of boundary masses. -/
theorem exists_seq_strict_fourierDensityApproximation
    (u : Lp ℝ 1 (latticeProbability basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω =
      vectorMeasureOneFormEval U ω.val) :
    ∃ (P : ℕ → LatticePolygon basis) (f : ∀ n, (P n).continuousRealFourierSpace)
      (V : ℕ → VectorMeasure (Torus basis) Plane),
      (∀ n, IsFiniteMeasure (V n).variation) ∧
      Tendsto (fun n => ContinuousMap.toLp 1 (latticeProbability basis) ℝ (f n).val) atTop (𝓝 u) ∧
      (∀ n (ω : SmoothTorusOneForm basis),
        densityBoundaryTrace basis (ContinuousMap.toLp 1 (latticeProbability basis) ℝ (f n).val) ω =
          vectorMeasureOneFormEval (V n) ω.val) ∧
      (∀ n, (V n).variation.real univ ≤ U.variation.real univ) ∧
      Tendsto (fun n => (V n).variation.real univ) atTop (𝓝 (U.variation.real univ)) := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose P f V hFin hClose hBd hM using fun n =>
    exists_fourierDensity_norm_sub_lt_of_finiteBoundary u U hU (hε n)
  let _ (n : ℕ) : IsFiniteMeasure (V n).variation := hFin n
  let w (n : ℕ) := ContinuousMap.toLp 1 (latticeProbability basis) ℝ (f n).val
  have hStrong : Tendsto w atTop (𝓝 u) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_eq_norm]; exact (hClose n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hWeak (ω : SmoothTorusOneForm basis) :
      Tendsto (fun n => vectorMeasureOneFormEval (V n) ω.val) atTop (𝓝 (vectorMeasureOneFormEval U ω.val)) := by
    have hC : Continuous (fun v => densityBoundaryTrace basis v ω) :=
      (continuous_apply ω).comp (densityBoundaryTrace basis).continuous
    have h := (hC.tendsto u).comp hStrong
    change Tendsto (fun n => densityBoundaryTrace basis (w n) ω) atTop (𝓝 (densityBoundaryTrace basis u ω)) at h
    simpa only [w, hBd, hU] using h
  exact ⟨P, f, V, hFin, hStrong, hBd, hM,
    tendsto_torusVectorMeasure_mass_of_weak_of_upper V U hM tendsto_const_nhds
      (fun ω hω => hWeak ⟨ω, hω⟩)⟩

set_option maxHeartbeats 1400000 in
/-- Fourier densities strictly approximate a finite vector measure while
preserving a prescribed constant tangent term. -/
theorem exists_seq_strict_fourierDensityApproximation_fixedTangent
    (u : Lp ℝ 1 (latticeProbability basis)) (z : Plane)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      densityBoundaryTrace basis u ω +
          (∫ q, ω.val q z ∂latticeProbability basis) =
        vectorMeasureOneFormEval U ω.val) :
    ∃ (P : ℕ → LatticePolygon basis) (f : ∀ n, (P n).continuousRealFourierSpace)
      (V : ℕ → VectorMeasure (Torus basis) Plane),
      (∀ n, IsFiniteMeasure (V n).variation) ∧
      Tendsto (fun n => ContinuousMap.toLp 1 (latticeProbability basis) ℝ (f n).val)
        atTop (𝓝 u) ∧
      (∀ n (ω : SmoothTorusOneForm basis),
        densityBoundaryTrace basis
            (ContinuousMap.toLp 1 (latticeProbability basis) ℝ (f n).val) ω +
            (∫ q, ω.val q z ∂latticeProbability basis) =
          vectorMeasureOneFormEval (V n) ω.val) ∧
      (∀ n, (V n).variation.real univ ≤ U.variation.real univ) ∧
      Tendsto (fun n => (V n).variation.real univ) atTop
        (𝓝 (U.variation.real univ)) := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose P f V hFin hClose hBd hM using fun n =>
    exists_fourierDensity_norm_sub_lt_of_finiteBoundary_fixedTangent u z U hU (hε n)
  let _ (n : ℕ) : IsFiniteMeasure (V n).variation := hFin n
  let w (n : ℕ) := ContinuousMap.toLp 1 (latticeProbability basis) ℝ (f n).val
  have hStrong : Tendsto w atTop (𝓝 u) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
      rw [dist_eq_norm]
      exact (hClose n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hWeak (ω : SmoothTorusOneForm basis) :
      Tendsto (fun n => vectorMeasureOneFormEval (V n) ω.val) atTop
        (𝓝 (vectorMeasureOneFormEval U ω.val)) := by
    have hC : Continuous (fun v => densityBoundaryTrace basis v ω) :=
      (continuous_apply ω).comp (densityBoundaryTrace basis).continuous
    have h := (hC.tendsto u).comp hStrong
    change Tendsto (fun n => densityBoundaryTrace basis (w n) ω) atTop
      (𝓝 (densityBoundaryTrace basis u ω)) at h
    simpa only [w, hBd, hU] using
      h.add_const (∫ q, ω.val q z ∂latticeProbability basis)
  exact ⟨P, f, V, hFin, hStrong, hBd, hM,
    tendsto_torusVectorMeasure_mass_of_weak_of_upper V U hM tendsto_const_nhds
      (fun ω hω => hWeak ⟨ω, hω⟩)⟩

end MinMax.FlatTorus
