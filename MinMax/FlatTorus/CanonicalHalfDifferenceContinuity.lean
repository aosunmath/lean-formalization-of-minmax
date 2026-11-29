import MinMax.FlatTorus.CanonicalFillingContinuity
import MinMax.FlatTorus.TorusHalfDifferenceContinuity
import MinMax.FlatTorus.TorusVectorMeasureCompactness

/-!
# Continuity of the canonical signed area of half-differences

For pairs sharing variation, the half-difference masses converge
under strict convergence of the original representatives. The
canonical filling theorem can then be applied on inessential carriers.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

set_option maxHeartbeats 1100000 in
/-- Canonical half-difference fillings and their signed areas converge
when the representatives converge weakly and share convergent variation mass. -/
theorem tendsto_canonicalHalfDifference_of_shared_variations
    (U V : ℕ → VectorMeasure (Torus basis) Plane) (A B : VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] [∀ n, IsFiniteMeasure (V n).variation]
    [IsFiniteMeasure A.variation] [IsFiniteMeasure B.variation]
    (hPair : ∀ n, (U n).variation = (V n).variation) (hAB : A.variation = B.variation)
    (hMass : Tendsto (fun n => (U n).variation.real univ) atTop (𝓝 (A.variation.real univ)))
    (hU : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval A ω)))
    (hV : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (V n) ω) atTop (𝓝 (vectorMeasureOneFormEval B ω)))
    {H : ℕ → Set (Torus basis)} (D : ∀ n, SupportedLoopFamily (H n))
    (hD : ∀ n, (D n).Represents ((1 / 2 : ℝ) • (U n - V n)))
    (hAdd : ∀ n, (D n).totalLength = ((1 / 2 : ℝ) • (U n - V n)).variation.real univ)
    (hH : ∀ n, (μH[1] : Measure (Torus basis)) (H n) < ∞) (hI : ∀ n, ArcInessential (H n))
    {S : Set (Torus basis)} (hS : MeasurableSet S) (hSFinite : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S) (D₀ : SupportedLoopFamily S)
    (hD₀ : D₀.Represents ((1 / 2 : ℝ) • (A - B))) :
    Tendsto (fun n => (D n).filling (hH n) (hI n)) atTop (𝓝 (D₀.filling hSFinite hSI.arcInessential)) ∧
    Tendsto (fun n => canonicalLoopFamilyArea (hH n) (hI n) ⟨D n, hD n⟩) atTop
      (𝓝 (canonicalLoopFamilyArea hSFinite hSI.arcInessential ⟨D₀, hD₀⟩)) := by
  obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto _ hMass).bddAbove
  have hBound (n : ℕ) : (U n).variation.real univ ≤ C := hC (mem_range_self n)
  have hBoundV (n : ℕ) : (V n).variation.real univ ≤ C := by rw [← hPair n]; exact hBound n
  have hUall := tendsto_torusVectorMeasure_eval_of_smooth_tests U A hBound hU
  have hVall := tendsto_torusVectorMeasure_eval_of_smooth_tests V B hBoundV hV
  let Z (n : ℕ) := (1 / 2 : ℝ) • (U n - V n)
  let Z₀ := (1 / 2 : ℝ) • (A - B)
  let _ : IsFiniteMeasure (A - B).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  let _ : IsFiniteMeasure Z₀.variation := inferInstanceAs (IsFiniteMeasure ((1 / 2 : ℝ) • (A - B)).variation)
  have hLen : Tendsto (fun n => (D n).totalLength) atTop (𝓝 (Z₀.variation.real univ)) := by
    simp only [hAdd]
    exact tendsto_halfDifference_mass_of_shared_variations U V A B hPair hAB hMass hUall hVall
  have hWeak (ω : ContinuousOneForm basis) :
      Tendsto (fun n => vectorMeasureOneFormEval (Z n) ω) atTop (𝓝 (vectorMeasureOneFormEval Z₀ ω)) := by
    simp only [Z, Z₀, vectorMeasureOneFormEval_smul, vectorMeasureOneFormEval_sub]
    exact tendsto_const_nhds.mul ((hUall ω).sub (hVall ω))
  have hF := tendsto_familyFilling_of_weak_tendsto_measuredCarrier D Z hD hH hI hS D₀ Z₀
    hD₀ hSFinite hSI hLen (fun ω _ => hWeak ω)
  refine ⟨hF, ?_⟩
  have hArea := ((L1.continuous_integral (μ := latticeArea basis) (E := ℝ)).tendsto _).comp hF
  have h := hArea.div_const |signedLatticeArea basis|
  simp only [canonicalLoopFamilyArea, canonicalLoopFamilyFilling_eq _ _ _ (hD _),
    canonicalLoopFamilyFilling_eq _ _ _ hD₀, ← L1.integral_eq_integral]
  exact h

end MinMax.FlatTorus
