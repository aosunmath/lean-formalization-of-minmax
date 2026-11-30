import MinMax.FlatTorus.TorusDyadicPrefixPerimeter
import MinMax.FlatTorus.MassContinuousSweepoutLowerBounds

/-!
# Mass continuity of a fixed restriction

A variation and `L¹` estimate for cutting a symmetric difference controls
the mass distance between two restricted fillings.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A fixed cut with a perimeter and `L¹` bound is continuous in mass for
families with a continuous choice of oriented fillings. -/
theorem exists_massContinuous_torusRestriction_of_bound {X : Type*} [TopologicalSpace X]
    (S : Set (Torus basis)) (hS : MeasurableSet S) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hBound : ∀ u : FinitePerimeterFilling basis,
      torusAreaDensityPerimeter (torusRestrictedFilling u.val S hS).val ≤
        ENNReal.ofReal (A * (torusAreaDensityPerimeter u.val.val).toReal + B * ‖u.val.val‖)) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∀ (f : C(X, IndicatorFilling (latticeArea basis))) (b : C(X, FinitePerimeterIndicatorClass basis)),
      (∀ x, IndicatorFilling.project (latticeArea basis) (f x) = (b x).val) →
      ∃ a : C(X, FinitePerimeterIndicatorClass basis),
        ∀ x, (a x).val = IndicatorFilling.project (latticeArea basis) (torusRestrictedFilling (f x) S hS) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  intro f b hProj
  let g (x : X) : FinitePerimeterFilling basis := ⟨f x, by
    have h := (b x).property
    rwa [← hProj x, torusIndicatorClassPerimeter_project] at h⟩
  let a (x : X) := finitePerimeterIndicatorClass (⟨torusRestrictedFilling (f x) S hS,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hBound (g x))⟩ : FinitePerimeterFilling basis)
  have hClass (x : X) : finitePerimeterIndicatorClass (g x) = b x :=
    FinitePerimeterIndicatorClass.ext (hProj x)
  have hDist (x y : X) : dist (a x) (a y) ≤ A * dist (b x) (b y) + B * dist (f x) (f y) := by
    let d : FinitePerimeterFilling basis := ⟨torusFillingSymmetricDifference (f x) (f y),
      torusFillingMassCost_ne_top (f x) (f y) (g x).property (g y).property⟩
    have hNorm : ‖d.val.val‖ = dist (f x) (f y) := by
      rw [Subtype.dist_eq, dist_eq_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [ae_densityParity_sub_eq_abs_sub (f y).val (f x).val (f y).property (f x).property,
        Lp.coeFn_sub (f x).val (f y).val] with p hp hSub
      change d.val.val p = |(f x).val p - (f y).val p| at hp
      rw [hp, hSub, Pi.sub_apply, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
    have hPer : (torusAreaDensityPerimeter d.val.val).toReal = dist (b x) (b y) := by
      change (torusFillingMassCost (f x) (f y)).toReal = torusIndicatorMassDist (b x) (b y)
      rw [← hClass x, ← hClass y, torusIndicatorMassDist_project]
    have hCut := hBound d
    rw [hPer, hNorm] at hCut
    have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCut
    rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hA dist_nonneg) (mul_nonneg hB dist_nonneg))] at hReal
    have hEq : torusFillingMassCost (torusRestrictedFilling (f x) S hS)
        (torusRestrictedFilling (f y) S hS) = torusAreaDensityPerimeter (torusRestrictedFilling d.val S hS).val := by
      unfold torusFillingMassCost
      change torusAreaDensityPerimeter (densityParity
        (densitySplice S hS 0 (f x).val - densitySplice S hS 0 (f y).val)) = _
      rw [densitySplice_sub_densitySplice, sub_self, densityParity_densitySplice, densityParity_zero]
      rfl
    change torusIndicatorMassDist (a x) (a y) ≤ _
    rw [show torusIndicatorMassDist (a x) (a y) = (torusFillingMassCost
      (torusRestrictedFilling (f x) S hS) (torusRestrictedFilling (f y) S hS)).toReal from rfl, hEq]
    exact hReal
  have hContinuous : Continuous a := by
    rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hb := tendsto_iff_dist_tendsto_zero.mp (b.continuous.continuousAt : ContinuousAt b x)
    have hf := tendsto_iff_dist_tendsto_zero.mp (f.continuous.continuousAt : ContinuousAt f x)
    apply squeeze_zero (fun _ => dist_nonneg) (fun y => hDist y x)
    simpa only [mul_zero, add_zero] using (hb.const_mul A).add (hf.const_mul B)
  exact ⟨⟨a, hContinuous⟩, fun _ => rfl⟩

end MinMax.FlatTorus
