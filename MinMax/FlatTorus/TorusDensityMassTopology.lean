import MinMax.FlatTorus.TorusDensityMassDistance
import MinMax.FlatTorus.TorusParityFlatComparison

/-!
# Mass convergence controls the density filling topology

The symmetric-difference mass bounds the distance between the two
complement classes and the difference in scalar boundary mass.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The mass of the symmetric-difference boundary bounds the filling distance
modulo complements, with the torus Poincaré constant. -/
theorem torusFillingDistance_le_mass_symmetricDifferenceBoundary
    (f g : IndicatorFilling (latticeArea basis)) (D : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure D.variation]
    (hD : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (densityParity (f.val - g.val)) =
      vectorMeasureOneFormEval D ω.val) :
    torusFillingDistance f g ≤ torusFillingPoincareConstant basis * D.variation.real univ := by
  let μ := latticeArea basis
  let d := densityParity (f.val - g.val)
  have hInt : ∀ᵐ q ∂μ, ∃ k : ℤ, (f.val - g.val) q = k := by
    filter_upwards [f.property, g.property, Lp.coeFn_sub f.val g.val] with q hf hg hq
    rw [hq, Pi.sub_apply]
    rcases hf with h | h <;> rcases hg with h' | h'
    · exact ⟨0, by simp [h, h']⟩
    · exact ⟨-1, by simp [h, h']⟩
    · exact ⟨1, by simp [h, h']⟩
    · exact ⟨0, by simp [h, h']⟩
  have hD01 : ∀ᵐ q ∂μ, d q = 0 ∨ d q = 1 := ae_densityParity_eq_zero_or_one _ hInt
  have hDInt : ∀ᵐ q ∂μ, ∃ k : ℤ, d q = k := by
    filter_upwards [hD01] with q h
    rcases h with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  have hDParity : densityParity d = d := by
    apply Lp.ext
    filter_upwards [coeFn_densityParity d, hD01] with q hq h01
    rw [hq]
    rcases h01 with h | h
    · rw [h, densityParityValue_zero]
    · rw [h]
      simpa using densityParityValue_intCast 1
  have hZero : ∀ᵐ q ∂μ, ∃ k : ℤ, (0 : Lp ℝ 1 μ) q = k := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ)] with q hq
    exact ⟨0, by simpa using hq⟩
  have h := torusFillingDistance_le_flat_decomposition f g d 0 D hDInt hZero hDParity (fun ω => by
    rw [map_zero, add_zero]
    exact hD ω)
  simpa only [norm_zero, add_zero] using h

/-- Vanishing symmetric-difference mass gives convergence both in the
complement quotient and in the scalar mass. -/
theorem tendsto_indicatorClass_and_mass_of_symmetricDifferenceMass
    (f : ℕ → IndicatorFilling (latticeArea basis)) (g : IndicatorFilling (latticeArea basis))
    (U D : ℕ → VectorMeasure (Torus basis) Plane) (V : VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] [∀ n, IsFiniteMeasure (D n).variation] [IsFiniteMeasure V.variation]
    (hU : ∀ n (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f n).val =
      vectorMeasureOneFormEval (U n) ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
      vectorMeasureOneFormEval V ω.val)
    (hD : ∀ n (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (densityParity ((f n).val - g.val)) =
      vectorMeasureOneFormEval (D n) ω.val)
    (hMass : Tendsto (fun n => (D n).variation.real univ) atTop (𝓝 0)) :
    Tendsto (fun n => IndicatorFilling.project (latticeArea basis) (f n)) atTop
      (𝓝 (IndicatorFilling.project (latticeArea basis) g)) ∧
    Tendsto (fun n => (U n).variation.real univ) atTop (𝓝 (V.variation.real univ)) := by
  constructor
  · apply tendsto_indicatorClass_iff_fillingDistance.mpr
    apply squeeze_zero (fun n => by simp [torusFillingDistance])
      (fun n => torusFillingDistance_le_mass_symmetricDifferenceBoundary (f n) g (D n) (hD n))
    simpa only [mul_zero] using hMass.const_mul (torusFillingPoincareConstant basis)
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) ?_ hMass
    intro n
    rw [Real.dist_eq]
    exact abs_mass_sub_le_mass_symmetricDifferenceBoundary (f n) g (U n) V (D n) (hU n) hV (hD n)

end MinMax.FlatTorus
