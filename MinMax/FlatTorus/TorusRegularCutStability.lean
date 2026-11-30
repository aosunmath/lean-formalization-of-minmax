import MinMax.FlatTorus.SpliceParity
import MinMax.FlatTorus.TorusDensityMassTopology
import MinMax.FlatTorus.TorusLevelSplice

/-!
# Stability of cutting along a fixed regular level

For two nearby oriented indicator fillings, a fixed cut changes their
symmetric-difference perimeter by at most a constant factor.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Restricting both fillings to a fixed regular superlevel set controls
their symmetric-difference perimeter by the original difference perimeter.
The chosen orientations must realize the smaller L¹ filling distance. -/
theorem exists_torusRegularCut_massDifference_le
    (ψ : C(Torus basis, ℝ)) (hψ : ContDiff ℝ 2 (fun p : Plane => ψ (p : Torus basis)))
    (t : ℝ) (hRegular : ∀ x, ψ x = t → testDerivative ψ x ≠ 0)
    (hS : MeasurableSet {x : Torus basis | t < ψ x}) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (f g : IndicatorFilling (latticeArea basis)),
        ‖f.val - g.val‖ ≤ ‖f.val - (IndicatorFilling.complement (latticeArea basis) g).val‖ →
        ∀ (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation],
          (∀ ω : SmoothTorusOneForm basis,
            areaDensityBoundary ω.val ω.property (densityParity (f.val - g.val)) =
              vectorMeasureOneFormEval U ω.val) →
          torusAreaDensityPerimeter
            (densityParity (densitySplice {x | t < ψ x} hS 0 f.val -
              densitySplice {x | t < ψ x} hS 0 g.val)) ≤
            ENNReal.ofReal (K * U.variation.real univ) := by
  obtain ⟨A, B, hA, hB, hCut⟩ := exists_torusAreaDensityPerimeter_regular_levelRestriction_le
    ψ hψ t hRegular hS
  let C := max 0 (torusFillingPoincareConstant basis)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨1 + A + B * C, add_nonneg (add_nonneg zero_le_one hA) (mul_nonneg hB hC), ?_⟩
  intro f g hNear U hUf hU
  let d := densityParity (f.val - g.val)
  let S : Set (Torus basis) := {x | t < ψ x}
  have hDiff : ∀ᵐ x ∂latticeArea basis, d x = |f.val x - g.val x| :=
    ae_densityParity_sub_eq_abs_sub g.val f.val g.property f.property
  have hPos : ∀ᵐ x ∂latticeArea basis, 0 ≤ d x :=
    hDiff.mono fun x hx => hx ▸ abs_nonneg _
  have hNorm : ‖d‖ = ‖f.val - g.val‖ := by
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [hDiff, Lp.coeFn_sub f.val g.val] with x hx hSub
    rw [hx, hSub, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have hDistance : ‖d‖ ≤ C * U.variation.real univ := by
    rw [hNorm, ← min_eq_left hNear]
    change torusFillingDistance f g ≤ _
    exact (torusFillingDistance_le_mass_symmetricDifferenceBoundary f g U hU).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg)
  change torusAreaDensityPerimeter
    (densityParity (densitySplice S hS 0 f.val - densitySplice S hS 0 g.val)) ≤ _
  rw [densitySplice_sub_densitySplice, sub_self, densityParity_densitySplice, densityParity_zero]
  apply (hCut d hPos U hU).trans
  apply ENNReal.ofReal_le_ofReal
  have hRegion : U.variation.real S ≤ U.variation.real univ :=
    measureReal_mono (subset_univ _)
  calc
    _ ≤ U.variation.real univ + (A * U.variation.real univ + B * (C * U.variation.real univ)) :=
      add_le_add hRegion (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDistance hB))
    _ = _ := by ring

end MinMax.FlatTorus
