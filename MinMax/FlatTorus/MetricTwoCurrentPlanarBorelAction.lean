import MinMax.FlatTorus.MetricTwoCurrentBorelRestriction
import MinMax.FlatTorus.PlanarMetricAreaCurrent
import MinMax.VolumeSpectrum.IntegralTestDuality

/-! # Borel coefficients for a two-current specified by a planar density -/

namespace MinMax.MetricCurrent.MetricTwoCurrent

open Filter FlatTorus Function MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Borel weighting of a planar determinant action is given by pulling back
the coefficient and taking its restriction on the plane. -/
theorem restrictedCoefficientAction_eq_planarIntegral_of_controlMap
    (T : MetricTwoCurrent X) [(T.control : Measure X).WeaklyRegular]
    (p : Plane → X) {K : ℝ≥0} (hp : LipschitzWith K p)
    (u : Plane → ℝ) (hu : Measurable u)
    (hControl : (T.control : Measure X) =
      ((volume : Measure Plane).withDensity (fun x => ‖u x‖ₑ)).map p)
    (hAction : ∀ f π ρ : LipschitzTest X,
      T.action f π ρ = planeDensityCurrentAction u (f.comp p hp) (π.comp p hp) (ρ.comp p hp))
    (g : X → ℝ) (hg : Integrable g (T.control : Measure X))
    (A : Set X) (hA : MeasurableSet A) (π ρ : LipschitzTest X) :
    T.restrictedCoefficientAction π ρ (hg.toL1 g) A hA =
      ∫ x in p ⁻¹' A, u x * g (p x) * planeWedge (fderiv ℝ (π ∘ p) x) (fderiv ℝ (ρ ∘ p) x) := by
  classical
  let μ := (T.control : Measure X)
  let ν := (volume : Measure Plane).withDensity (fun x => ‖u x‖ₑ)
  have hMP : MeasurePreserving p ν μ := ⟨hp.continuous.measurable, hControl.symm⟩
  let σ (x : Plane) : ℝ := if 0 ≤ u x then 1 else -1
  let w (x : Plane) := planeWedge (fderiv ℝ (π ∘ p) x) (fderiv ℝ (ρ ∘ p) x)
  have hσM : Measurable σ := measurable_const.ite (measurableSet_le measurable_const hu) measurable_const
  have hσAbs (x : Plane) : |σ x| = 1 := by by_cases h : 0 ≤ u x <;> simp [σ, h]
  have hσ (x : Plane) : |u x| * σ x = u x := by
    by_cases h : 0 ≤ u x
    · simp [σ, h, abs_of_nonneg h]
    · simp [σ, h, abs_of_nonpos (le_of_not_ge h)]
  have hwM : Measurable w := by
    unfold w planeWedge
    exact ((measurable_fderiv_apply_const ℝ (π ∘ p) _).mul (measurable_fderiv_apply_const ℝ (ρ ∘ p) _)).sub
      ((measurable_fderiv_apply_const ℝ (π ∘ p) _).mul (measurable_fderiv_apply_const ℝ (ρ ∘ p) _))
  let C := ((π.comp p hp).lipschitzConstant : ℝ) * (ρ.comp p hp).lipschitzConstant
  have hBound (x : Plane) : ‖σ x * w x‖ ≤ C := by
    rw [norm_mul, Real.norm_eq_abs (σ x), hσAbs, one_mul, Real.norm_eq_abs]
    change |planeWedge (fderiv ℝ (π.comp p hp) x) (fderiv ℝ (ρ.comp p hp) x)| ≤ _
    exact (abs_planeWedge_le _ _).trans (mul_le_mul
      (norm_fderiv_le_of_lipschitz ℝ (π.comp p hp).lipschitzWith)
      (norm_fderiv_le_of_lipschitz ℝ (ρ.comp p hp).lipschitzWith)
      (norm_nonneg _) (π.comp p hp).lipschitzConstant.coe_nonneg)
  let J := Lp.compMeasurePreservingₗᵢ (p := 1) (E := ℝ) ℝ p hMP
  let F := (integralAgainstBoundedTest ν (fun x => σ x * w x) (hσM.mul hwM).aestronglyMeasurable
    (Eventually.of_forall hBound)).comp J.toContinuousLinearMap
  have hF_apply (a : Lp ℝ 1 μ) (b : X → ℝ) (hb : (a : X → ℝ) =ᵐ[μ] b) :
      F a = ∫ x, u x * b (p x) * w x := by
    dsimp only [F, ContinuousLinearMap.comp_apply]
    rw [integralAgainstBoundedTest_apply]
    have hJ : (J a : Plane → ℝ) =ᵐ[ν] b ∘ p :=
      (Lp.coeFn_compMeasurePreserving a hMP).trans (hMP.quasiMeasurePreserving.ae_eq_comp hb)
    change (∫ x, J a x * (σ x * w x) ∂ν) = _
    rw [integral_congr_ae (hJ.mono fun x hx => congrArg (fun t => t * (σ x * w x)) hx)]
    have hDensity : ν = (volume : Measure Plane).withDensity (fun x => (‖u x‖₊ : ℝ≥0∞)) := rfl
    have hDensityMeas : Measurable (fun x => ‖u x‖₊) := continuous_nnnorm.measurable.comp hu
    rw [hDensity, integral_withDensity_eq_integral_smul hDensityMeas]
    apply integral_congr_ae
    filter_upwards [] with x
    change |u x| * (b (p x) * (σ x * w x)) = _
    calc
      _ = (|u x| * σ x) * b (p x) * w x := by ring
      _ = _ := by rw [hσ]
  have hFunctional := T.l1CoefficientAction_unique π ρ F fun f => by
    have hfi : Integrable f μ :=
      (BoundedContinuousFunction.mkOfCompact (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ))).integrable (μ := μ)
    rw [hF_apply (MetricOneCurrent.lipschitzToL1 T.control f) f hfi.coeFn_toL1, hAction]
    rfl
  let a := MetricOneCurrent.l1Restriction μ A hA (hg.toL1 g)
  have ha : (a : X → ℝ) =ᵐ[μ] A.indicator g := by
    filter_upwards [MetricOneCurrent.l1Restriction_coeFn μ A hA (hg.toL1 g), hg.coeFn_toL1] with x hx hgx
    rw [hx]
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA, indicator_of_mem hxA]
      exact hgx
    · rw [indicator_of_notMem hxA, indicator_of_notMem hxA]
  change T.l1CoefficientAction π ρ a = _
  rw [← hFunctional, hF_apply a (A.indicator g) ha, ← integral_indicator (hA.preimage hp.continuous.measurable)]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : p x ∈ A <;> simp [hx, w]

end MinMax.MetricCurrent.MetricTwoCurrent
