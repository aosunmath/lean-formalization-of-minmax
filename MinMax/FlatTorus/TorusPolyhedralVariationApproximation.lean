import MinMax.FlatTorus.AffinePolyhedralApproximation
import MinMax.FlatTorus.TorusVariationWeakLimits

/-! # Weak convergence of strict polyhedral boundary approximations -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- A perimeter-controlled sequence of polyhedral densities converging in
`L¹` has a subsequence whose variation measures converge weakly to the
variation of the limiting density boundary. -/
theorem exists_subseq_polyhedralBoundary_variation_weak
    {f : Lp ℝ 1 (latticeArea basis)} (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f =
      vectorMeasureOneFormEval U ω.val)
    (u : ℕ → torusPolyhedralDensities basis) (hL : Tendsto (fun n => (u n).val) atTop (𝓝 f))
    (hP : ∀ n, torusAreaDensityPerimeter (u n).val ≤ torusAreaDensityPerimeter f) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => torusVariationFiniteMeasure (torusPolyhedralBoundary basis (u (k n))).val)
        atTop (𝓝 (torusVariationFiniteMeasure U)) := by
  let V (n : ℕ) := (torusPolyhedralBoundary basis (u n)).val
  let _ (n : ℕ) : IsFiniteMeasure (V n).variation := inferInstanceAs
    (IsFiniteMeasure (torusPolyhedralBoundary basis (u n)).val.variation)
  have hMass (n : ℕ) : (V n).variation univ ≤ U.variation univ := by
    rw [← torusAreaDensityPerimeter_eq_variation_univ f U hU,
      ← torusAreaDensityPerimeter_eq_variation_univ (u n).val (V n) (torusPolyhedralBoundary_apply (u n))]
    exact hP n
  let C := (U.variation univ).toNNReal
  have hC : (C : ℝ≥0∞) = U.variation univ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  obtain ⟨ν, k, hk, hν⟩ := exists_subseq_torusVectorMeasure_variation_weak V
    (show ∀ n, (V n).variation univ ≤ (C : ℝ≥0∞) from fun n => hC.symm ▸ hMass n)
  have hWeak (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
      Tendsto (fun n => vectorMeasureOneFormEval (V (k n)) ω) atTop (𝓝 (vectorMeasureOneFormEval U ω)) := by
    have h := ((areaDensityBoundary ω hω).continuous.tendsto f).comp (hL.comp hk.tendsto_atTop)
    change Tendsto (fun n => areaDensityBoundary ω hω (u (k n)).val) atTop (𝓝 (areaDensityBoundary ω hω f)) at h
    have hEq (n : ℕ) : areaDensityBoundary ω hω (u (k n)).val = vectorMeasureOneFormEval (V (k n)) ω :=
      torusPolyhedralBoundary_apply (u (k n)) ⟨ω, hω⟩
    simpa only [hU ⟨ω, hω⟩, hEq] using h
  have hMeasure := torusVectorMeasure_variation_le_weak_limit_of_smooth_tests (fun n => V (k n)) U ν
    (B := U.variation.real univ) (fun n => ENNReal.toReal_mono (measure_ne_top _ _) (hMass (k n))) hν hWeak
  have hνMass : ν.mass ≤ C := by
    apply le_of_tendsto' hν.mass
    intro n
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_mass, coe_torusVariationFiniteMeasure, hC]
    exact hMass (k n)
  have hUpper : (ν : Measure (Torus basis)) univ ≤ U.variation univ := by
    rw [← FiniteMeasure.ennreal_mass, ← hC]
    exact ENNReal.coe_le_coe.mpr hνMass
  have he : ν = torusVariationFiniteMeasure U := by
    apply Subtype.ext
    exact (Measure.eq_of_le_of_measure_univ_eq hMeasure ((hMeasure univ).antisymm hUpper)).symm
  exact ⟨k, hk, he ▸ hν⟩

/-- Every finite-perimeter indicator has polyhedral indicator
approximations whose boundary variation measures converge weakly. -/
theorem exists_polyhedralIndicator_strict_approximation
    (f : IndicatorFilling (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) :
    ∃ u : ℕ → torusPolyhedralDensities basis,
      (∀ n, ∀ᵐ q ∂latticeArea basis, (u n).val q = 0 ∨ (u n).val q = 1) ∧
      Tendsto (fun n => (u n).val) atTop (𝓝 f.val) ∧
      (∀ n, torusAreaDensityPerimeter (u n).val ≤ torusAreaDensityPerimeter f.val) ∧
      Tendsto (fun n => torusVariationFiniteMeasure (torusPolyhedralBoundary basis (u n)).val)
        atTop (𝓝 (torusVariationFiniteMeasure U)) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hFin : torusAreaDensityPerimeter f.val ≠ ∞ :=
    (torusAreaDensityPerimeter_ne_top_iff _).mpr ⟨U, inferInstance, hU⟩
  choose v hClose hPer using fun n => exists_torusPolyhedralIndicator_approximation f hFin (hε n)
  let u (n : ℕ) : torusPolyhedralDensities basis := ⟨densityParity (v n).val, densityParity_mem_torusPolyhedralDensities (v n)⟩
  have hL : Tendsto (fun n => (u n).val) atTop (𝓝 f.val) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_comm, dist_eq_norm]; exact (hClose n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk, hν⟩ := exists_subseq_polyhedralBoundary_variation_weak U hU u hL hPer
  refine ⟨u ∘ k, fun n => ?_, hL.comp hk.tendsto_atTop, fun n => hPer (k n), hν⟩
  exact (densityParityFilling (v (k n)).val (ae_integer_of_mem_torusPolyhedralDensities (v (k n)).property)).property

/-- Affine-invariant finite-perimeter indicators have polyhedral
approximants preserving invariance and converging weakly in boundary mass. -/
theorem AffineTorusAction.exists_invariantPolyhedralIndicator_strict_approximation
    {G : Type*} [Group G] [Fintype G] (A : AffineTorusAction G basis)
    (f : IndicatorFilling (latticeArea basis)) (hInv : ∀ g : G, A.transportIndicatorFilling g f = f)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) :
    ∃ v : ℕ → IndicatorFilling (latticeArea basis),
      ∃ hPoly : ∀ n, (v n).val ∈ torusPolyhedralDensities basis,
        (∀ n g, A.transportIndicatorFilling g (v n) = v n) ∧
        Tendsto (fun n => (v n).val) atTop (𝓝 f.val) ∧
        (∀ n, torusAreaDensityPerimeter (v n).val ≤ torusAreaDensityPerimeter f.val) ∧
        Tendsto (fun n => torusVariationFiniteMeasure (torusPolyhedralBoundary basis ⟨(v n).val, hPoly n⟩).val)
          atTop (𝓝 (torusVariationFiniteMeasure U)) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose v hPoly hInvV hClose hPer using fun n => A.exists_invariantPolyhedralIndicator_approximation f hInv (hε n)
  let u (n : ℕ) : torusPolyhedralDensities basis := ⟨(v n).val, hPoly n⟩
  have hL : Tendsto (fun n => (u n).val) atTop (𝓝 f.val) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_comm, dist_eq_norm]; exact (hClose n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk, hν⟩ := exists_subseq_polyhedralBoundary_variation_weak U hU u hL hPer
  exact ⟨v ∘ k, fun n => hPoly (k n), fun n => hInvV (k n), hL.comp hk.tendsto_atTop, fun n => hPer (k n), hν⟩

end MinMax.FlatTorus
