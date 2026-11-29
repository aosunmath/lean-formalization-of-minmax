import MinMax.FlatTorus.FourierPeriodicFlow
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The length measure of a simple projected arc

The speed measure pushes forward to Hausdorff length on a projected
arc. The statement uses an arbitrary closed interval and only requires
the prescribed velocity to agree with the derivative there.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {basis : LatticeBasis}

/-- The derivative norm measure gives the length of every compact parameter interval. -/
theorem measure_withDensity_deriv_norm_Icc {γ : ℝ → Plane} {K : ℝ≥0}
    (hγ : LipschitzWith K γ) {a b : ℝ} (hab : a ≤ b) :
    ((volume : Measure ℝ).withDensity (fun t => ‖deriv γ t‖ₑ)) (Icc a b) = eVariationOn γ (Icc a b) := by
  have hInt : IntegrableOn (deriv γ) (Ioc a b) := by
    have hB (t : ℝ) : ‖deriv γ t‖ ≤ (K : ℝ) := by
      rw [← fderiv_apply_one_eq_deriv]
      exact (ContinuousLinearMap.le_opNorm _ (1 : ℝ)).trans (by
        rw [norm_one, mul_one]
        exact norm_fderiv_le_of_lipschitz ℝ hγ)
    exact Integrable.of_bound (measurable_deriv γ).aestronglyMeasurable K (Eventually.of_forall hB)
  have hVi : IntervalIntegrable (deriv γ) volume a b := by
    refine ⟨hInt, ?_⟩
    simp [Ioc_eq_empty_of_le hab]
  rw [withDensity_apply _ measurableSet_Icc, ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)),
    ← ofReal_integral_norm_eq_lintegral_enorm hInt, ← intervalIntegral.integral_of_le hab]
  exact ofReal_integral_speed_eq_variation hγ hab
    (hγ.ae_differentiableAt_real.mono fun _ h => h.hasDerivAt) hVi

/-- On a simple projected arc, the pushforward of the speed measure is the restricted Hausdorff measure. -/
theorem map_lengthMeasure_eq_hausdorff_restrict_projectedArc {γ : ℝ → Plane} {K : ℝ≥0}
    (hγ : LipschitzWith K γ) {a b : ℝ} (hab : a ≤ b)
    (hInj : InjOn (fun t : ℝ => (γ t : Torus basis)) (Ioo a b)) :
    (((volume : Measure ℝ).restrict (Icc a b)).withDensity (fun t => ‖deriv γ t‖ₑ)).map
      (fun t : ℝ => (γ t : Torus basis)) =
    (μH[1] : Measure (Torus basis)).restrict ((fun t : ℝ => (γ t : Torus basis)) '' Icc a b) := by
  let q (t : ℝ) : Torus basis := γ t
  have hq : LipschitzWith (‖(lattice basis).toAddSubgroup.normedMk‖₊ * K) q :=
    (lattice basis).toAddSubgroup.normedMk.lipschitz.comp hγ
  change (((volume : Measure ℝ).restrict (Icc a b)).withDensity (fun t => ‖deriv γ t‖ₑ)).map q =
    (μH[1] : Measure (Torus basis)).restrict (q '' Icc a b)
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ))),
    ← restrict_withDensity measurableSet_Ioo]
  apply map_restrict_eq_hausdorffMeasure_of_subinterval_length hq hab hInj
  intro u v _ huv _
  rw [measure_withDensity_deriv_norm_Icc hγ huv]
  exact (eVariationOn_torusProjection_Icc hγ.continuous huv).symm

/-- The arclength identity only needs a Lipschitz bound and the velocity on the parameter interval. -/
theorem map_lengthMeasure_eq_hausdorff_restrict_projectedArc_of_lipschitzOn {γ : ℝ → Plane} {K : ℝ≥0}
    {a b : ℝ} (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) {v : ℝ → Plane}
    (hv : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
    (hInj : InjOn (fun t : ℝ => (γ t : Torus basis)) (Ioo a b)) :
    (((volume : Measure ℝ).restrict (Icc a b)).withDensity (fun t => ‖v t‖ₑ)).map
      (fun t : ℝ => (γ t : Torus basis)) =
    (μH[1] : Measure (Torus basis)).restrict ((fun t : ℝ => (γ t : Torus basis)) '' Icc a b) := by
  let φ := projIcc a b hab
  let F := (fun t : Icc a b => γ t) ∘ φ
  let Q (t : ℝ) : Torus basis := F t
  let q (t : ℝ) : Torus basis := γ t
  have hCL : LipschitzWith K F := by
    have hOn : LipschitzWith K (fun t : Icc a b => γ t) :=
      fun x y => hγ x.property y.property
    simpa only [mul_one, F, φ] using hOn.comp (LipschitzWith.projIcc hab)
  have he (t : ℝ) (ht : t ∈ Icc a b) : F t = γ t := by
    change γ ((projIcc a b hab t : Icc a b) : ℝ) = γ t
    rw [projIcc_of_mem hab ht]
  have hEq : EqOn Q q (Icc a b) := fun t ht => congrArg (fun x : Plane => (x : Torus basis)) (he t ht)
  have hD (t : ℝ) (ht : t ∈ Ioo a b) : deriv F t = v t := by
    apply ((hv t ht).congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact he u (Ioo_subset_Icc_self hu)
  have hJ : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc a b), t ∈ Ioo a b := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ioo
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  have hDensity : μ.withDensity (fun t => ‖v t‖ₑ) = μ.withDensity (fun t => ‖deriv F t‖ₑ) :=
    withDensity_congr_ae (hJ.mono fun t ht => congrArg (fun w : Plane => ‖w‖ₑ) (hD t ht).symm)
  have hMap : q =ᵐ[μ.withDensity (fun t => ‖deriv F t‖ₑ)] Q :=
    (withDensity_absolutelyContinuous _ _).ae_le (hJ.mono fun t ht => (hEq (Ioo_subset_Icc_self ht)).symm)
  have hInj' : InjOn Q (Ioo a b) := hInj.congr (hEq.mono Ioo_subset_Icc_self).symm
  change (μ.withDensity (fun t => ‖v t‖ₑ)).map q = (μH[1] : Measure (Torus basis)).restrict (q '' Icc a b)
  rw [hDensity, Measure.map_congr hMap, ← hEq.image_eq]
  exact map_lengthMeasure_eq_hausdorff_restrict_projectedArc hCL hab hInj'

/-- Pushforward of a weighted velocity can be expressed as the direction density on the pushed measure. -/
theorem map_withDensityVector_eq_withDensity_lengthMeasure_of_velocity
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {q : X → Y} (hq : Measurable q) {v : X → Plane} (hv : Integrable v μ)
    {speed : X → ℝ≥0} (hspeed : Measurable speed) {T : Y → Plane}
    (hT : Integrable T ((μ.withDensity fun x => speed x).map q))
    (h : ∀ᵐ x ∂μ, v x = (speed x : ℝ) • T (q x)) :
    (μ.withDensityᵥ v).map q = ((μ.withDensity fun x => speed x).map q).withDensityᵥ T := by
  apply VectorMeasure.ext
  intro A hA
  rw [VectorMeasure.map_apply _ hq hA, withDensityᵥ_apply hv (hq hA), withDensityᵥ_apply hT hA,
    setIntegral_map hA hT.aestronglyMeasurable hq.aemeasurable,
    setIntegral_withDensity_eq_setIntegral_smul₀ hspeed.aemeasurable _ (hq hA)]
  exact integral_congr_ae (ae_mono Measure.restrict_le_self h)

/-- Restricting a vector density is the same as restricting its base measure. -/
theorem restrict_withDensityVector {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → Plane}
    (hT : Integrable T μ) {s : Set X} (hs : MeasurableSet s) :
    (μ.withDensityᵥ T).restrict s = (μ.restrict s).withDensityᵥ T := by
  apply VectorMeasure.ext
  intro A hA
  rw [VectorMeasure.restrict_apply _ hs hA, withDensityᵥ_apply hT (hA.inter hs),
    withDensityᵥ_apply hT.integrableOn hA, Measure.restrict_restrict hA]

end MinMax.FlatTorus
