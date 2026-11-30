import MinMax.FlatTorus.TorusIndicatorPerimeter
import MinMax.FlatTorus.TorusParityFlatComparison

/-!
# Compact perimeter sublevels on the flat torus

Uniform perimeter bounds give compactness in the filling topology, both
for the oriented indicators and for their classes modulo complements.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The a.e. indicator constraint is closed in L¹. -/
theorem isClosed_indicatorDensities {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsClosed {u : Lp ℝ 1 μ | ∀ᵐ x ∂μ, u x = 0 ∨ u x = 1} := by
  simpa only [mem_union, mem_singleton_iff] using
    isClosed_ae_mem_of_closed μ
      (isClosed_singleton.union isClosed_singleton : IsClosed ({0} ∪ {1} : Set ℝ))

/-- Torus indicator densities with perimeter bounded by a finite constant
form a compact subset of L¹. -/
theorem isCompact_torusIndicatorDensities_perimeter_le {B : ℝ} (hB : 0 ≤ B) :
    IsCompact {u : Lp ℝ 1 (latticeArea basis) |
      (∀ᵐ x ∂latticeArea basis, u x = 0 ∨ u x = 1) ∧
      torusAreaDensityPerimeter u ≤ ENNReal.ofReal B} := by
  let a := |signedLatticeArea basis|
  have ha : 0 < a := abs_pos.mpr (signedLatticeArea_ne_zero basis)
  have hClosed := (isClosed_indicatorDensities (latticeArea basis)).inter
    ((lowerSemicontinuous_torusAreaDensityPerimeter (basis := basis)).isClosed_preimage
      (ENNReal.ofReal B))
  have hCompact := (isCompact_closure_of_torusVariationBound (basis := basis)
    1 (B / a) zero_le_one (div_nonneg hB ha.le)).image
      (lipschitzWith_probabilityAreaDensity basis).continuous
  apply hCompact.of_isClosed_subset hClosed
  rintro u ⟨hu, hP⟩
  change torusAreaDensityPerimeter u ≤ ENNReal.ofReal B at hP
  let v := areaProbabilityDensity basis u
  refine ⟨v, subset_closure ⟨?_, ?_⟩, probabilityAreaDensity_areaProbabilityDensity u⟩
  · have hA : ∀ᵐ x ∂latticeProbability basis, u x = 0 ∨ u x = 1 := by
      exact (Measure.absolutelyContinuous_smul (μ := latticeProbability basis)
        (ENNReal.ofReal_ne_zero_iff.mpr ha)).ae_le hu
    have hBound : ∀ᵐ x ∂latticeProbability basis, ‖v x‖ ≤ (1 : ℝ) := by
      filter_upwards [coeFn_areaProbabilityDensity u, hA] with x hx h
      rw [show v x = u x from hx]
      rcases h with h | h <;> simp [h]
    rw [L1.norm_eq_integral_norm]
    exact (integral_mono_ae (L1.integrable_coeFn v).norm (integrable_const 1) hBound).trans_eq
      (by simp)
  · have hFin : torusAreaDensityPerimeter u ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hP
    obtain ⟨U, hUfin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff u).mp hFin
    let := hUfin
    have hMass : U.variation.real univ ≤ B := by
      rw [torusAreaDensityPerimeter_eq_variation_univ u U hU] at hP
      simpa only [Measure.real_def, ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono
        ENNReal.ofReal_ne_top hP
    intro ψ hψ w
    exact (torusVariationBound_areaProbabilityDensity U hU ψ hψ w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hMass ha.le) (norm_nonneg w)) (norm_nonneg ψ))

/-- Bounded-perimeter oriented fillings form a compact subspace of all indicators. -/
theorem isCompact_torusIndicatorFillings_perimeter_le {B : ℝ} (hB : 0 ≤ B) :
    IsCompact {f : IndicatorFilling (latticeArea basis) |
      torusAreaDensityPerimeter f.val ≤ ENNReal.ofReal B} := by
  apply IsInducing.subtypeVal.isCompact_iff.mpr
  convert isCompact_torusIndicatorDensities_perimeter_le (basis := basis) hB using 1
  ext u
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f.property, hf⟩
  · rintro ⟨hu, hP⟩
    exact ⟨⟨u, hu⟩, hP, rfl⟩

/-- Torus filling classes with bounded perimeter form a compact sublevel
in the flat topology. -/
theorem isCompact_torusIndicatorClasses_perimeter_le {B : ℝ} (hB : 0 ≤ B) :
    IsCompact {c : IndicatorFilling.ComplementQuotient (latticeArea basis) |
      torusIndicatorClassPerimeter c ≤ ENNReal.ofReal B} := by
  have hProj : Continuous (IndicatorFilling.project (latticeArea basis)) :=
    continuous_quotient_mk'
  convert (isCompact_torusIndicatorFillings_perimeter_le (basis := basis) hB).image hProj using 1
  ext c
  induction c using Quotient.inductionOn with
  | _ f =>
    constructor
    · intro hf
      exact ⟨f, hf, rfl⟩
    · rintro ⟨g, hg, he⟩
      rw [← he]
      exact hg

end MinMax.FlatTorus
