import MinMax.FlatTorus.TorusAffineHeight
import MinMax.FlatTorus.TorusAreaNormalization
import MinMax.FlatTorus.TorusStrictFourierApproximation

/-!
# Strict approximation in a torus winding class

The sawtooth identity rewrites a finite boundary relative to the lattice
reference as a density boundary plus a constant tangent term. The
fixed-tangent smoothing theorem then applies with the sharp mass bound.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology

variable {basis : LatticeBasis}

private theorem areaProbabilityDensity_toLp (f : C(Torus basis, ℝ)) :
    areaProbabilityDensity basis (ContinuousMap.toLp 1 (latticeArea basis) ℝ f) =
      ContinuousMap.toLp 1 (latticeProbability basis) ℝ f := by
  apply Lp.ext
  exact (coeFn_areaProbabilityDensity _).trans
    (((ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (latticeArea basis) f).filter_mono
      (ae_latticeArea_eq_probability basis).ge).trans
      (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (latticeProbability basis) f).symm)

private theorem densityBoundaryTrace_smul (c : ℝ) (u : Lp ℝ 1 (latticeProbability basis))
    (ω : SmoothTorusOneForm basis) : densityBoundaryTrace basis (c • u) ω = c * densityBoundaryTrace basis u ω := by
  let μ := latticeProbability basis
  let d := exteriorDerivativeCoefficient ω.val
  change (∫ q, (c • u) q * d q ∂μ) = c * ∫ q, u q * d q ∂μ
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c u] with q hq
  rw [hq, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Smooth Fourier densities approximate a finite vector measure in the
specified winding class with weak convergence and convergence of masses. -/
theorem exists_seq_strict_fourierDensityApproximation_winding
    (z : lattice basis) (u : Lp ℝ 1 (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u + latticeReferenceEval (z : Plane) ω.val =
        vectorMeasureOneFormEval U ω.val) :
    let v := u + latticeSawtoothDensity basis (z : Plane)
    ∃ (P : ℕ → LatticePolygon basis) (f : ∀ n, (P n).continuousRealFourierSpace)
      (V : ℕ → VectorMeasure (Torus basis) Plane),
      (∀ n, IsFiniteMeasure (V n).variation) ∧
      Tendsto (fun n => ContinuousMap.toLp 1 (latticeArea basis) ℝ (f n).val) atTop (𝓝 v) ∧
      (∀ n (ω : SmoothTorusOneForm basis),
        areaDensityBoundary ω.val ω.property (ContinuousMap.toLp 1 (latticeArea basis) ℝ (f n).val) +
            (∫ q, ω.val q (z : Plane) ∂latticeProbability basis) = vectorMeasureOneFormEval (V n) ω.val) ∧
      (∀ ω : SmoothTorusOneForm basis,
        Tendsto (fun n => vectorMeasureOneFormEval (V n) ω.val) atTop (𝓝 (vectorMeasureOneFormEval U ω.val))) ∧
      (∀ n, (V n).variation.real univ ≤ U.variation.real univ) ∧
      Tendsto (fun n => (V n).variation.real univ) atTop (𝓝 (U.variation.real univ)) := by
  intro v
  let c := |signedLatticeArea basis|
  have hc : c ≠ 0 := abs_ne_zero.mpr (signedLatticeArea_ne_zero basis)
  let w := c • areaProbabilityDensity basis v
  have hV (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property v +
      (∫ q, ω.val q (z : Plane) ∂latticeProbability basis) = vectorMeasureOneFormEval U ω.val := by
    have h := hU ω
    rw [latticeReferenceEval_eq_mean_add_areaDensityBoundary (z : Plane) ω.val ω.property] at h
    change areaDensityBoundary ω.val ω.property (u + latticeSawtoothDensity basis (z : Plane)) + _ = _
    rw [map_add]
    linarith only [h]
  have hW (ω : SmoothTorusOneForm basis) : densityBoundaryTrace basis w ω +
      (∫ q, ω.val q (z : Plane) ∂latticeProbability basis) = vectorMeasureOneFormEval U ω.val := by
    simpa only [w, densityBoundaryTrace_smul, areaDensityBoundary_eq_normalized] using hV ω
  obtain ⟨P, g, V, hFin, hStrong, hTrace, hMass, hMassLimit⟩ :=
    exists_seq_strict_fourierDensityApproximation_fixedTangent w (z : Plane) U hW
  let f (n : ℕ) : (P n).continuousRealFourierSpace := c⁻¹ • g n
  let G (n : ℕ) := ContinuousMap.toLp 1 (latticeProbability basis) ℝ (g n).val
  let F (n : ℕ) := ContinuousMap.toLp 1 (latticeArea basis) ℝ (f n).val
  have hFG (n : ℕ) : areaProbabilityDensity basis (F n) = c⁻¹ • G n := by
    rw [show areaProbabilityDensity basis (F n) =
      ContinuousMap.toLp 1 (latticeProbability basis) ℝ (f n).val from areaProbabilityDensity_toLp _]
    exact (ContinuousMap.toLp 1 (latticeProbability basis) ℝ).map_smul c⁻¹ (g n).val
  have hInv : c⁻¹ • w = areaProbabilityDensity basis v := by
    change c⁻¹ • (c • areaProbabilityDensity basis v) = _
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hLim : Tendsto F atTop (𝓝 v) := by
    have h := ((lipschitzWith_probabilityAreaDensity basis).continuous.tendsto (c⁻¹ • w)).comp
      (tendsto_const_nhds.smul hStrong : Tendsto (fun n => c⁻¹ • G n) atTop (𝓝 (c⁻¹ • w)))
    change Tendsto (fun n => probabilityAreaDensity (c⁻¹ • G n)) atTop (𝓝 (probabilityAreaDensity (c⁻¹ • w))) at h
    simpa only [hInv, ← hFG, probabilityAreaDensity_areaProbabilityDensity] using h
  have hBd (n : ℕ) (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property (F n) +
      (∫ q, ω.val q (z : Plane) ∂latticeProbability basis) = vectorMeasureOneFormEval (V n) ω.val := by
    rw [areaDensityBoundary_eq_normalized, hFG, densityBoundaryTrace_smul, ← mul_assoc,
      mul_inv_cancel₀ hc, one_mul]
    exact hTrace n ω
  refine ⟨P, f, V, hFin, hLim, hBd, fun ω => ?_, hMass, hMassLimit⟩
  have h := ((areaDensityBoundary ω.val ω.property).continuous.tendsto v).comp hLim
  simpa only [Function.comp_apply, hBd, hV] using
    h.add_const (∫ q, ω.val q (z : Plane) ∂latticeProbability basis)

end MinMax.FlatTorus
