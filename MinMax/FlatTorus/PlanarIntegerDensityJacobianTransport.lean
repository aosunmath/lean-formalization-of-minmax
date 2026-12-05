import MinMax.FlatTorus.PlanarAreaLipschitzChainRule
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Transport of signed planar multiplicities through injective Lipschitz pieces -/

namespace MinMax.MetricCurrent

open Filter FlatTorus Function MeasureTheory Set
open scoped ENNReal NNReal

/-- Signed transport of an integer multiplicity on one injective regular
piece of a Lipschitz planar map. The sign accounts for orientation reversal. -/
theorem exists_planar_integerDensity_of_injective_nonzero_jacobian
    (φ : Plane → Plane) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {S : Set Plane} (hS : MeasurableSet S) (hInj : InjOn φ S)
    (hRegular : ∀ x ∈ S, (fderiv ℝ φ x).det ≠ 0)
    (u : Plane → ℝ) (huMeas : Measurable u) (hu : IntegrableOn u S volume)
    (huInt : ∀ᵐ x ∂(volume : Measure Plane).restrict S, ∃ k : ℤ, u x = k) :
    ∃ v : Plane → ℝ, Measurable v ∧ Integrable v ∧
      (∀ᵐ y ∂(volume : Measure Plane), ∃ k : ℤ, v y = k) ∧
      (∀ y ∉ φ '' S, v y = 0) ∧
      (∀ x ∈ S, |(fderiv ℝ φ x).det| * v (φ x) = (fderiv ℝ φ x).det * u x) ∧
      ∫ y, |v y| ≤ (K : ℝ) ^ 2 * ∫ x in S, |u x| := by
  classical
  let d (x : Plane) := (fderiv ℝ φ x).det
  let J : S → Plane := fun x => φ x.val
  let w (x : S) := if 0 < d x.val then u x.val else -(u x.val)
  let v := Function.extend J w (fun _ => 0)
  have hd : Measurable d := ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ φ)
  have hDeriv (x : Plane) (hx : x ∈ S) : HasFDerivWithinAt φ (fderiv ℝ φ x) S x := by
    have hDiff : DifferentiableAt ℝ φ x := by
      by_contra h
      exact hRegular x hx (by simp [fderiv_zero_of_not_differentiableAt h, ContinuousLinearMap.det, LinearMap.det_zero])
    exact hDiff.hasFDerivAt.hasFDerivWithinAt
  have hJ : MeasurableEmbedding J := measurableEmbedding_of_fderivWithin hS hDeriv hInj
  have hImage : MeasurableSet (φ '' S) := measurable_image_of_fderivWithin hS hDeriv hInj
  have hwMeas : Measurable w :=
    (huMeas.comp measurable_subtype_coe).ite (measurableSet_lt measurable_const (hd.comp measurable_subtype_coe))
      (huMeas.neg.comp measurable_subtype_coe)
  have hvMeas : Measurable v := hJ.measurable_extend hwMeas measurable_const
  have hvOff (y : Plane) (hy : y ∉ φ '' S) : v y = 0 :=
    Function.extend_apply' w (fun _ => 0) y (fun ⟨x, hx⟩ => hy ⟨x.val, x.property, hx⟩)
  have hvEq (x : Plane) (hx : x ∈ S) : v (φ x) = if 0 < d x then u x else -u x :=
    hJ.injective.extend_apply w (fun _ => 0) ⟨x, hx⟩
  have hSigned (x : Plane) (hx : x ∈ S) : |d x| * v (φ x) = d x * u x := by
    rw [hvEq x hx]
    split_ifs with h
    · rw [abs_of_pos h]
    · rw [abs_of_nonpos (le_of_not_gt h), neg_mul_neg]
  have hAbs (x : Plane) (hx : x ∈ S) : |v (φ x)| = |u x| := by
    rw [hvEq x hx]
    split_ifs <;> simp
  have hBound (x : Plane) : |d x| ≤ (K : ℝ) ^ 2 := abs_det_fderiv_planar_le φ hφ x
  have hDU : IntegrableOn (fun x => d x * u x) S volume :=
    hu.bdd_mul hd.aestronglyMeasurable (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hBound x)
  have hvOn : IntegrableOn v (φ '' S) volume := by
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hDeriv hInj v).mpr
    exact (integrableOn_congr_fun (fun x hx => hSigned x hx) hS).mpr hDU
  have hvAll : Integrable v := by
    apply ((integrable_indicator_iff hImage).mpr hvOn).congr
    filter_upwards [] with y
    by_cases hy : y ∈ φ '' S
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, hvOff y hy]
  have hMap := map_withDensity_abs_det_fderiv_eq_addHaar volume hS.nullMeasurableSet hDeriv hInj
  have hIntOn : ∀ᵐ y ∂(volume : Measure Plane).restrict (φ '' S), ∃ k : ℤ, v y = k := by
    rw [← hMap]
    apply (ae_map_iff hφ.continuous.measurable.aemeasurable ?_).mpr
    · apply withDensity_absolutelyContinuous _ _
      filter_upwards [huInt, ae_restrict_mem hS] with x hx hxS
      obtain ⟨k, hk⟩ := hx
      rw [hvEq x hxS, hk]
      split_ifs
      · exact ⟨k, rfl⟩
      · exact ⟨-k, by rw [Int.cast_neg]⟩
    · simpa only [ofPred_exists] using MeasurableSet.iUnion (fun k : ℤ =>
        measurableSet_eq_fun hvMeas (measurable_const : Measurable fun _ : Plane => (k : ℝ)))
  have hIntAll : ∀ᵐ y ∂(volume : Measure Plane), ∃ k : ℤ, v y = k := by
    filter_upwards [(ae_restrict_iff' hImage).mp hIntOn] with y hy
    by_cases h : y ∈ φ '' S
    · exact hy h
    · exact ⟨0, by rw [hvOff y h, Int.cast_zero]⟩
  refine ⟨v, hvMeas, hvAll, hIntAll, hvOff, hSigned, ?_⟩
  have hRest : (∫ y, |v y|) = ∫ y in φ '' S, |v y| := by
    rw [← integral_indicator hImage]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ φ '' S
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hvOff y hy, abs_zero]
  rw [hRest, integral_image_eq_integral_abs_det_fderiv_smul volume hS hDeriv hInj, ← integral_const_mul]
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun _ => smul_nonneg (abs_nonneg _) (abs_nonneg _)
  · exact hu.abs.const_mul _
  · filter_upwards [ae_restrict_mem hS] with x hx
    rw [smul_eq_mul, hAbs x hx]
    exact mul_le_mul_of_nonneg_right (hBound x) (abs_nonneg _)

/-- The signed density obtained by change of variables has the pushed
metric action on Lipschitz coordinate pairs with a Borel coefficient. -/
theorem integral_planarDensity_eq_pushforward_of_injective_nonzero_jacobian
    (φ : Plane → Plane) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {S : Set Plane} (hS : MeasurableSet S) (hInj : InjOn φ S)
    (hRegular : ∀ x ∈ S, (fderiv ℝ φ x).det ≠ 0)
    (u v : Plane → ℝ) (hOff : ∀ y ∉ φ '' S, v y = 0)
    (hSigned : ∀ x ∈ S, |(fderiv ℝ φ x).det| * v (φ x) = (fderiv ℝ φ x).det * u x)
    (f : Plane → ℝ) (π ρ : LipschitzTest Plane) :
    (∫ y, v y * f y * planeWedge (fderiv ℝ π y) (fderiv ℝ ρ y)) =
      ∫ x in S, u x * f (φ x) * planeWedge (fderiv ℝ (π ∘ φ) x) (fderiv ℝ (ρ ∘ φ) x) := by
  let d (x : Plane) := (fderiv ℝ φ x).det
  let μ := (volume : Measure Plane).restrict S
  have hd : Measurable d := ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ φ)
  have hDiff (x : Plane) (hx : x ∈ S) : DifferentiableAt ℝ φ x := by
    by_contra h
    exact hRegular x hx (by simp [fderiv_zero_of_not_differentiableAt h, ContinuousLinearMap.det, LinearMap.det_zero])
  have hDeriv (x : Plane) (hx : x ∈ S) : HasFDerivWithinAt φ (fderiv ℝ φ x) S x :=
    (hDiff x hx).hasFDerivAt.hasFDerivWithinAt
  have hMap := map_withDensity_abs_det_fderiv_eq_addHaar volume hS.nullMeasurableSet hDeriv hInj
  have hComp (g : LipschitzTest Plane) : ∀ᵐ x ∂μ, DifferentiableAt ℝ g (φ x) := by
    have hOut : ∀ᵐ y ∂(volume : Measure Plane).restrict (φ '' S), DifferentiableAt ℝ g y :=
      ae_restrict_of_ae (g.lipschitzWith.ae_differentiableAt (μ := volume))
    rw [← hMap] at hOut
    have hAE := (ae_map_iff hφ.continuous.measurable.aemeasurable
      (measurableSet_of_differentiableAt ℝ g)).mp hOut
    have hd' : Measurable (fun x => ENNReal.ofReal |d x|) :=
      (continuous_abs.measurable.comp hd).ennreal_ofReal
    filter_upwards [(ae_withDensity_iff hd').mp hAE, ae_restrict_mem hS] with x hx hxS
    exact hx (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hRegular x hxS))).ne'
  let g (x : Plane) := v x * f x * planeWedge (fderiv ℝ π x) (fderiv ℝ ρ x)
  have hImage : MeasurableSet (φ '' S) := measurable_image_of_fderivWithin hS hDeriv hInj
  change (∫ y, g y) = _
  have hRest : (∫ y, g y) = ∫ y in φ '' S, g y := by
    rw [← integral_indicator hImage]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ φ '' S
    · exact (indicator_of_mem hy g).symm
    · rw [indicator_of_notMem hy, show g y = 0 by simp [g, hOff y hy]]
  rw [hRest, integral_image_eq_integral_abs_det_fderiv_smul volume hS hDeriv hInj]
  apply integral_congr_ae
  filter_upwards [hComp π, hComp ρ, ae_restrict_mem hS] with x hπ hρ hx
  rw [(hπ.hasFDerivAt.comp x (hDiff x hx).hasFDerivAt).fderiv,
    (hρ.hasFDerivAt.comp x (hDiff x hx).hasFDerivAt).fderiv, planeWedge_comp_eq_det_mul]
  let W := planeWedge (fderiv ℝ π (φ x)) (fderiv ℝ ρ (φ x))
  change |d x| * (v (φ x) * f (φ x) * W) = u x * f (φ x) * (d x * W)
  calc
    _ = (|d x| * v (φ x)) * (f (φ x) * W) := by ring
    _ = _ := by rw [hSigned x hx]; ring

end MinMax.MetricCurrent
