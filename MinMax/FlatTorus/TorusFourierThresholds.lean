import MinMax.FlatTorus.FourierDensitySweepout
import MinMax.FlatTorus.TorusFourierApproximation
import MinMax.FlatTorus.TorusThresholdCoarea

/-!
# Coarea for finite torus Fourier densities

Subtracting a real level keeps the same frequency polygon. The explicit
Fourier boundary provides the measure required by the threshold coarea
theorem at every level.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

theorem LatticePolygon.const_mem_continuousRealFourierSpace
    (P : LatticePolygon basis) (t : ℝ) :
    ContinuousMap.const (Torus basis) t ∈ P.continuousRealFourierSpace := by
  apply (P.mem_continuousRealFourierSpace_iff _).mpr
  have hz : (torusCharacter basis (0 : lattice basis) : Torus basis → ℂ) ∈ P.fourierSpace :=
    Submodule.subset_span ⟨⟨0, P.zero_mem_carrier⟩, rfl⟩
  have h := P.fourierSpace.smul_mem (t : ℂ) hz
  convert h using 2
  simp [torusCharacter_index_zero, smul_eq_mul]

/-- The Fourier function that is negative exactly when the original
function is above the specified level. -/
noncomputable def LatticePolygon.fourierThreshold (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (t : ℝ) : P.continuousRealFourierSpace :=
  ⟨ContinuousMap.const (Torus basis) t - f.val, P.continuousRealFourierSpace.sub_mem
    (P.const_mem_continuousRealFourierSpace t) f.property⟩

theorem LatticePolygon.coeFn_negativeFilling_fourierThreshold (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (t : ℝ) :
    let μ := latticeProbability basis
    (⇑(negativeFilling μ (P.fourierThreshold f t).val) : Torus basis → ℝ) =ᵐ[μ]
      fun x => thresholdIndicator (f.val x) t := by
  intro μ
  let g := (P.fourierThreshold f t).val
  filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := μ)
    (hs := measurableSet_negativeSet g) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with x hx
  change negativeFilling μ g x = thresholdIndicator (f.val x) t
  rw [show negativeFilling μ g x = _ from hx]
  have hNeg : x ∈ negativeSet g ↔ t < f.val x := by
    change t - f.val x < 0 ↔ _
    exact sub_lt_zero
  by_cases h : t < f.val x <;> simp [thresholdIndicator, hNeg, h]

/-- Normalized vector-measure boundary of a Fourier superlevel indicator. -/
noncomputable def LatticePolygon.fourierThresholdBoundary (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (t : ℝ) : VectorMeasure (Torus basis) Plane :=
  |signedLatticeArea basis|⁻¹ • P.fourierBoundaryVectorMeasure (P.fourierThreshold f t)

instance (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) (t : ℝ) :
    IsFiniteMeasure (P.fourierThresholdBoundary f t).variation := by
  unfold LatticePolygon.fourierThresholdBoundary
  rw [VectorMeasure.variation_smul, P.variation_fourierBoundaryVectorMeasure]
  infer_instance

private theorem areaProbabilityDensity_negativeFilling (g : C(Torus basis, ℝ)) :
    areaProbabilityDensity basis (negativeFilling (latticeArea basis) g) =
      negativeFilling (latticeProbability basis) g := by
  apply Lp.ext
  have hA : (⇑(negativeFilling (latticeArea basis) g) : Torus basis → ℝ) =ᵐ[latticeArea basis]
      (negativeSet g).indicator 1 :=
    indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := latticeArea basis)
      (hs := measurableSet_negativeSet g) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
  have hP : (⇑(negativeFilling (latticeProbability basis) g) : Torus basis → ℝ) =ᵐ[latticeProbability basis]
      (negativeSet g).indicator 1 :=
    indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := latticeProbability basis)
      (hs := measurableSet_negativeSet g) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
  exact (coeFn_areaProbabilityDensity _).trans
    ((hA.filter_mono (ae_latticeArea_eq_probability basis).ge).trans hP.symm)

theorem LatticePolygon.densityBoundaryTrace_fourierThreshold (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (t : ℝ) (ω : SmoothTorusOneForm basis) :
    densityBoundaryTrace basis (negativeFilling (latticeProbability basis) (P.fourierThreshold f t).val) ω =
      vectorMeasureOneFormEval (P.fourierThresholdBoundary f t) ω.val := by
  rw [← areaProbabilityDensity_negativeFilling]
  exact densityBoundaryTrace_of_flatArea _ _ (P.areaDensityBoundary_negativeFilling (P.fourierThreshold f t)) ω

/-- The integrated mass of the Fourier superlevel boundaries is bounded
by the mass of the Fourier density's distributional boundary. -/
theorem LatticePolygon.fourierThreshold_coarea (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      densityBoundaryTrace basis (ContinuousMap.toLp 1 (latticeProbability basis) ℝ f.val) ω =
        vectorMeasureOneFormEval U ω.val) :
    Measurable (fun t => (P.fourierThresholdBoundary f t).variation univ) ∧
      (∫⁻ t, (P.fourierThresholdBoundary f t).variation univ) ≤ U.variation univ := by
  exact torusCoarea_of_thresholdBoundaries f.val.continuous.measurable
    (ContinuousMap.toLp 1 (latticeProbability basis) ℝ f.val)
    (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (latticeProbability basis) f.val) U hU
    (fun t => negativeFilling (latticeProbability basis) (P.fourierThreshold f t).val)
    (P.coeFn_negativeFilling_fourierThreshold f) (P.fourierThresholdBoundary f)
    (P.densityBoundaryTrace_fourierThreshold f)

end MinMax.FlatTorus
