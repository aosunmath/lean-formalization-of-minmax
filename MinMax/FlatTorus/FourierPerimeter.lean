import MinMax.FlatTorus.FourierCurrent
import Mathlib.Analysis.Normed.Module.Normalize
import MinMax.FlatTorus.ProjectionControl
import MinMax.VolumeSpectrum.SignedRiesz
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-!
# Perimeter measure of a Fourier sublevel set

The two coordinate distributions determine a plane-valued measure. Its
directional projections are the signed Riesz representatives of the
directional derivatives, and its variation is the perimeter measure.
-/

namespace MinMax.FlatTorus.LatticePolygon

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

variable {basis : LatticeBasis} (P : LatticePolygon basis)

private instance : PseudoMetrizableSpace (Torus basis) :=
  (latticeCoordinateHomeomorph basis).symm.isInducing.pseudoMetrizableSpace

/-- The signed measure representing the distributional integral in a given direction. -/
noncomputable def fourierSignedDerivative (f : P.continuousRealFourierSpace) :
    Plane →ₗ[ℝ] SignedMeasure (Torus basis) :=
  signedRieszLinear.comp (P.fourierDerivativeLinear f)

theorem integral_fourierSignedDerivative (f : P.continuousRealFourierSpace) (v : Plane)
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) :
    ∫ᵛ x, ψ x ∂<•(P.fourierSignedDerivative f v) =
      ∫ x, negativeIndicator f.val x * testDerivative ψ x v ∂latticeArea basis := by
  change ∫ᵛ x, ψ x ∂<•signedRiesz (P.fourierDerivative f v) = _
  rw [integral_signedRiesz]
  exact P.fourierDerivative_apply_of_contDiff f v ψ hψ

theorem fourierSignedDerivative_variation_le (f : P.continuousRealFourierSpace) (v : Plane) :
    (P.fourierSignedDerivative f v).variation univ ≤
      ENNReal.ofReal (P.directionalWidth (clockwiseQuarterTurn v)) :=
  (variation_signedRiesz_le (P.fourierDerivative f v)).trans
    (ENNReal.ofReal_le_ofReal (P.norm_fourierDerivative_le f v))

/-- The weighted mass of the signed directional derivative is controlled by
the flat-area average of a nonnegative weight constant on the lattice lines. -/
theorem integral_fourierSignedDerivative_variation_le_weighted
    (f : P.continuousRealFourierSpace) (w : lattice basis) (B : C(Torus basis, ℝ))
    (hB : 0 ≤ B) (hinv : ∀ x t, B (x + latticeLine basis w t) = B x) :
    ∫ x, B x ∂(P.fourierSignedDerivative f w).variation ≤
      P.directionalWidth (clockwiseQuarterTurn w) * ∫ x, B x ∂latticeProbability basis := by
  apply integral_variation_signedRiesz_le (P.fourierDerivative f w) B hB
  intro ψ hψ
  exact (le_abs_self _).trans (P.abs_fourierDerivative_le_weighted f w ψ B hinv hψ)

private noncomputable abbrev coordinateDirection (i : Fin 2) : Plane := EuclideanSpace.single i 1

private noncomputable def derivativeDominatingMeasure (f : P.continuousRealFourierSpace) :
    Measure (Torus basis) :=
  (P.fourierSignedDerivative f (coordinateDirection 0)).totalVariation +
    (P.fourierSignedDerivative f (coordinateDirection 1)).totalVariation

private instance (f : P.continuousRealFourierSpace) :
    IsFiniteMeasure (P.derivativeDominatingMeasure f) := by
  unfold derivativeDominatingMeasure
  infer_instance

private theorem coordinateDerivative_ac (f : P.continuousRealFourierSpace) (i : Fin 2) :
    P.fourierSignedDerivative f (coordinateDirection i) ≪ᵥ
      (P.derivativeDominatingMeasure f).toENNRealVectorMeasure := by
  rw [SignedMeasure.absolutelyContinuous_ennreal_iff,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
  apply Measure.absolutelyContinuous_of_le
  fin_cases i
  · intro s
    simp [derivativeDominatingMeasure, Measure.add_apply]
  · intro s
    simp [derivativeDominatingMeasure, Measure.add_apply]

private noncomputable def fourierDerivativeDensity (f : P.continuousRealFourierSpace)
    (x : Torus basis) : Plane :=
  WithLp.toLp 2 (fun i => (P.fourierSignedDerivative f (coordinateDirection i)).rnDeriv
    (P.derivativeDominatingMeasure f) x)

private theorem integrable_fourierDerivativeDensity (f : P.continuousRealFourierSpace) :
    Integrable (P.fourierDerivativeDensity f) (P.derivativeDominatingMeasure f) := by
  apply Integrable.of_eval_piLp
  intro i
  exact SignedMeasure.integrable_rnDeriv _ _

private theorem measurable_fourierDerivativeDensity (f : P.continuousRealFourierSpace) :
    Measurable (P.fourierDerivativeDensity f) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
  exact Measurable.of_eval fun i => SignedMeasure.measurable_rnDeriv _ _

/-- The plane-valued measure representing the sublevel distribution,
with the convention of pairing the indicator with the derivative of the test. -/
noncomputable def fourierGradientMeasure (f : P.continuousRealFourierSpace) :
    VectorMeasure (Torus basis) Plane :=
  (P.derivativeDominatingMeasure f).withDensityᵥ (P.fourierDerivativeDensity f)

theorem inner_fourierGradientMeasure (f : P.continuousRealFourierSpace)
    (v : Plane) {s : Set (Torus basis)} (hs : MeasurableSet s) :
    ⟪v, P.fourierGradientMeasure f s⟫_ℝ = P.fourierSignedDerivative f v s := by
  have hcoord (i : Fin 2) :
      P.fourierGradientMeasure f s i = P.fourierSignedDerivative f (coordinateDirection i) s := by
    rw [fourierGradientMeasure, withDensityᵥ_apply
      (P.integrable_fourierDerivativeDensity f) hs,
      eval_integral_piLp (fun i => (P.integrable_fourierDerivativeDensity f).eval_piLp i |>.integrableOn)]
    change (∫ x in s, (P.fourierSignedDerivative f (coordinateDirection i)).rnDeriv
      (P.derivativeDominatingMeasure f) x ∂P.derivativeDominatingMeasure f) = _
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs,
      SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ (P.coordinateDerivative_ac f i)]
  have hv : v 0 • coordinateDirection 0 + v 1 • coordinateDirection 1 = v := by
    ext i
    fin_cases i <;> simp [coordinateDirection, PiLp.smul_apply]
  have hlinear := congrArg (fun w : Plane => P.fourierSignedDerivative f w s) hv
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hlinear
  simpa only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, hcoord] using hlinear

/-- The perimeter measure is the variation of the plane-valued gradient. -/
noncomputable def fourierPerimeterMeasure (f : P.continuousRealFourierSpace) :
    Measure (Torus basis) :=
  (P.fourierGradientMeasure f).variation

theorem fourierPerimeterMeasure_eq_withDensity (f : P.continuousRealFourierSpace) :
    P.fourierPerimeterMeasure f = (P.derivativeDominatingMeasure f).withDensity
      (fun x => ‖P.fourierDerivativeDensity f x‖ₑ) :=
  Measure.variation_withDensityᵥ (P.integrable_fourierDerivativeDensity f)

instance (f : P.continuousRealFourierSpace) : IsFiniteMeasure (P.fourierPerimeterMeasure f) := by
  rw [P.fourierPerimeterMeasure_eq_withDensity f]
  exact isFiniteMeasure_withDensity (P.integrable_fourierDerivativeDensity f).2.ne

private noncomputable def fourierUnitNormal (f : P.continuousRealFourierSpace) (x : Torus basis) :
    Plane :=
  if P.fourierDerivativeDensity f x = 0 then coordinateDirection 0
  else NormedSpace.normalize (P.fourierDerivativeDensity f x)

private theorem measurable_fourierUnitNormal (f : P.continuousRealFourierSpace) :
    Measurable (P.fourierUnitNormal f) := by
  have hg := P.measurable_fourierDerivativeDensity f
  exact Measurable.ite (measurableSet_eq_fun hg measurable_const) measurable_const
    (hg.norm.inv.smul hg)

private theorem norm_fourierUnitNormal (f : P.continuousRealFourierSpace) (x : Torus basis) :
    ‖P.fourierUnitNormal f x‖ = 1 := by
  unfold fourierUnitNormal
  split_ifs with h
  · simp [coordinateDirection]
  · exact NormedSpace.norm_normalize h

private theorem fourierDerivativeDensity_eq_smul_normal (f : P.continuousRealFourierSpace)
    (x : Torus basis) :
    ‖P.fourierDerivativeDensity f x‖ • P.fourierUnitNormal f x =
      P.fourierDerivativeDensity f x := by
  by_cases h : P.fourierDerivativeDensity f x = 0 <;> simp [fourierUnitNormal, h]

/-- The gradient has a measurable unit polar field with respect to its
perimeter measure. -/
theorem exists_fourierGradientMeasure_eq_withDensity_perimeter (f : P.continuousRealFourierSpace) :
    ∃ N : Torus basis → Plane, Measurable N ∧ (∀ x, ‖N x‖ = 1) ∧
      P.fourierGradientMeasure f = (P.fourierPerimeterMeasure f).withDensityᵥ N := by
  refine ⟨P.fourierUnitNormal f, P.measurable_fourierUnitNormal f, P.norm_fourierUnitNormal f, ?_⟩
  let μ := P.derivativeDominatingMeasure f
  let g := P.fourierDerivativeDensity f
  have hpoint : (fun x => (‖g x‖ₑ : ℝ≥0∞).toReal • P.fourierUnitNormal f x) = g := by
    funext x
    rw [toReal_enorm]
    exact P.fourierDerivativeDensity_eq_smul_normal f x
  have hint : Integrable (fun x => (‖g x‖ₑ : ℝ≥0∞).toReal • P.fourierUnitNormal f x) μ :=
    hpoint.symm ▸ P.integrable_fourierDerivativeDensity f
  have hd := withDensityᵥ_smul_eq_withDensityᵥ_withDensity'
    (P.measurable_fourierDerivativeDensity f).enorm.aemeasurable
    (Filter.Eventually.of_forall fun _ => enorm_lt_top) hint
  rw [hpoint] at hd
  rw [P.fourierPerimeterMeasure_eq_withDensity f]
  exact hd

private theorem withDensity_inner_fourierDerivativeDensity (f : P.continuousRealFourierSpace)
    (v : Plane) :
    (P.derivativeDominatingMeasure f).withDensityᵥ (fun x => ⟪v, P.fourierDerivativeDensity f x⟫_ℝ) =
      P.fourierSignedDerivative f v := by
  have hi : Integrable (fun x => ⟪v, P.fourierDerivativeDensity f x⟫_ℝ)
      (P.derivativeDominatingMeasure f) :=
    (innerSL ℝ v).integrable_comp (P.integrable_fourierDerivativeDensity f)
  ext s hs
  rw [withDensityᵥ_apply hi hs]
  change (∫ x in s, (innerSL ℝ v) (P.fourierDerivativeDensity f x)
    ∂P.derivativeDominatingMeasure f) = _
  rw [ContinuousLinearMap.integral_comp_comm _ (P.integrable_fourierDerivativeDensity f).integrableOn]
  rw [innerSL_apply_apply, ← withDensityᵥ_apply (P.integrable_fourierDerivativeDensity f) hs]
  exact P.inner_fourierGradientMeasure f v hs

/-- Projecting the polar decomposition onto a direction gives the variation
of the signed distributional derivative in that direction. -/
private theorem projectionMass_fourierUnitNormal_restrict
    (f : P.continuousRealFourierSpace) (v : Plane) {s : Set (Torus basis)} (hs : MeasurableSet s) :
    projectionMass ((P.fourierPerimeterMeasure f).restrict s) (P.fourierUnitNormal f) v =
      (P.fourierSignedDerivative f v).variation.real s := by
  let g := P.fourierDerivativeDensity f
  let μ := P.derivativeDominatingMeasure f
  have hi : Integrable (fun x => ⟪v, g x⟫_ℝ) μ :=
    (innerSL ℝ v).integrable_comp (P.integrable_fourierDerivativeDensity f)
  rw [projectionMass, P.fourierPerimeterMeasure_eq_withDensity f, restrict_withDensity hs,
    integral_withDensity_eq_integral_toReal_smul
      (P.measurable_fourierDerivativeDensity f).enorm
      (Filter.Eventually.of_forall fun _ => enorm_lt_top)]
  calc
    _ = ∫ x in s, ‖⟪v, g x⟫_ℝ‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [toReal_enorm, smul_eq_mul]
      have hg : ‖g x‖ • P.fourierUnitNormal f x = g x :=
        P.fourierDerivativeDensity_eq_smul_normal f x
      conv_rhs => rw [← hg, real_inner_smul_right, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (norm_nonneg _)]
    _ = _ := by
      rw [← P.withDensity_inner_fourierDerivativeDensity f v, Measure.variation_withDensityᵥ hi,
        measureReal_def, withDensity_apply _ hs,
        integral_norm_eq_lintegral_enorm hi.integrableOn.aestronglyMeasurable]

/-- Integrate a bounded measurable test against a signed density. -/
theorem integral_signedDensity_of_bounded_measurable {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {g ψ : X → ℝ}
    (hg : Integrable g μ) (hmeas : Measurable g) (hψ : Measurable ψ)
    {C : ℝ} (hbound : ∀ x, ‖ψ x‖ ≤ C) :
    ∫ᵛ x, ψ x ∂<•(μ.withDensityᵥ g) = ∫ x, ψ x * g x ∂μ := by
  let p : X → ℝ≥0∞ := fun x => ENNReal.ofReal (g x)
  let n : X → ℝ≥0∞ := fun x => ENNReal.ofReal (-g x)
  have hpm : Measurable p := hmeas.ennreal_ofReal
  have hnm : Measurable n := hmeas.neg.ennreal_ofReal
  have hp : (∫⁻ x, p x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hg.2.ne (lintegral_ofReal_le_lintegral_enorm _)
  have hn : (∫⁻ x, n x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hg.neg.2.ne (lintegral_ofReal_le_lintegral_enorm _)
  let μp := μ.withDensity p
  let μn := μ.withDensity n
  let : IsFiniteMeasure μp := isFiniteMeasure_withDensity hp
  let : IsFiniteMeasure μn := isFiniteMeasure_withDensity hn
  have hin (m : Measure X) [IsFiniteMeasure m] : VectorMeasure.Integrable m.toSignedMeasure ψ := by
    change Integrable ψ m.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hψ.aestronglyMeasurable C (.of_forall hbound)
  have hpoint (x : X) : (p x).toReal - (n x).toReal = g x := by
    rcases le_total (g x) 0 with hx | hx
    · simp [p, n, ENNReal.ofReal_of_nonpos hx, ENNReal.toReal_ofReal (neg_nonneg.mpr hx)]
    · simp [p, n, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx), ENNReal.toReal_ofReal hx]
  have hgp := integrable_toReal_of_lintegral_ne_top hpm.aemeasurable hp
  have hgn := integrable_toReal_of_lintegral_ne_top hnm.aemeasurable hn
  have hsplit : μ.withDensityᵥ g = μp.toSignedMeasure - μn.toSignedMeasure := by
    conv_lhs => rw [← funext hpoint]
    rw [withDensityᵥ_sub' hgp hgn, withDensityᵥ_toReal hpm.aemeasurable hp,
      withDensityᵥ_toReal hnm.aemeasurable hn]
  rw [hsplit, VectorMeasure.integral_sub_vectorMeasure (hin μp) (hin μn)]
  simp only [VectorMeasure.integral_toSignedMeasure]
  change (∫ x, ψ x ∂μ.withDensity p) - (∫ x, ψ x ∂μ.withDensity n) = _
  rw [integral_withDensity_eq_integral_toReal_smul hpm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hnm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  have hbnd := Filter.Eventually.of_forall (f := ae μ) hbound
  rw [← integral_sub (hgp.mul_bdd hψ.aestronglyMeasurable hbnd) (hgn.mul_bdd hψ.aestronglyMeasurable hbnd)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← hpoint x, mul_sub]
  ring

private theorem integral_signedDensity {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : Integrable g μ) (hmeas : Measurable g) (ψ : C(X, ℝ)) :
    ∫ᵛ x, ψ x ∂<•(μ.withDensityᵥ g) = ∫ x, ψ x * g x ∂μ :=
  integral_signedDensity_of_bounded_measurable hg hmeas ψ.continuous.measurable ψ.norm_coe_le_norm

theorem norm_clockwiseQuarterTurn (v : Plane) :
    ‖clockwiseQuarterTurn v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  change √(‖v 1‖ ^ 2 + ‖-v 0‖ ^ 2) = √(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
  rw [norm_neg, add_comm]

private theorem form_negQuarterTurn (φ : Plane →L[ℝ] ℝ) (v : Plane) :
    φ (-clockwiseQuarterTurn v) =
      φ (coordinateDirection 1) * v 0 - φ (coordinateDirection 0) * v 1 := by
  have h : -clockwiseQuarterTurn v =
      v 0 • coordinateDirection 1 - v 1 • coordinateDirection 0 := by
    ext i
    fin_cases i <;> simp [coordinateDirection, clockwiseQuarterTurn, PiLp.smul_apply]
  rw [h, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (v 0), mul_comm (v 1)]

/-- The real boundary functional is bounded by the total variation of
the distributional gradient. -/
theorem norm_fourierBoundaryCurrent_apply_le_perimeter (f : P.continuousRealFourierSpace)
    (ω : ContinuousOneForm basis) :
    ‖P.fourierBoundaryCurrent f ω‖ ≤ (P.fourierPerimeterMeasure f).real univ * ‖ω‖ := by
  let g := P.fourierDerivativeDensity f
  let μ := P.derivativeDominatingMeasure f
  have hint := P.integrable_fourierDerivativeDensity f
  have hmeas := P.measurable_fourierDerivativeDensity f
  have hcoord (i : Fin 2) : μ.withDensityᵥ (fun x => g x i) =
      P.fourierSignedDerivative f (coordinateDirection i) := by
    have h := P.withDensity_inner_fourierDerivativeDensity f (coordinateDirection i)
    simpa only [coordinateDirection, EuclideanSpace.inner_single_left, map_one, one_mul] using h
  have happly (i j : Fin 2) (ω : ContinuousOneForm basis) :
      P.fourierDerivative f (coordinateDirection i) (formComponent j ω) =
        ∫ x, ω x (coordinateDirection j) * g x i ∂μ := by
    let φ := formComponent j ω
    change P.fourierDerivative f (coordinateDirection i) φ = _
    rw [← integral_signedRiesz, show signedRiesz (P.fourierDerivative f (coordinateDirection i)) =
      P.fourierSignedDerivative f (coordinateDirection i) from rfl, ← hcoord i]
    exact integral_signedDensity (hint.eval_piLp i)
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable.comp hmeas) φ
  change ‖P.fourierDerivative f (coordinateDirection 0) (formComponent 1 ω) -
    P.fourierDerivative f (coordinateDirection 1) (formComponent 0 ω)‖ ≤ _
  rw [happly 0 1, happly 1 0]
  have hgω (i j : Fin 2) :
      Integrable (fun x => ω x (coordinateDirection j) * g x i) μ := by
    let φ := formComponent j ω
    exact (hint.eval_piLp i).bdd_mul φ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => φ.norm_coe_le_norm x)
  rw [← integral_sub (hgω 0 1) (hgω 1 0)]
  have heq : (fun x => ω x (coordinateDirection 1) * g x 0 - ω x (coordinateDirection 0) * g x 1)
      = fun x => ω x (-clockwiseQuarterTurn (g x)) := funext fun x => (form_negQuarterTurn _ _).symm
  rw [heq]
  have hbound : ‖∫ x, ω x (-clockwiseQuarterTurn (g x)) ∂μ‖ ≤
      ∫ x, ‖g x‖ * ‖ω‖ ∂μ := by
    apply norm_integral_le_of_norm_le (hint.norm.mul_const _)
    filter_upwards with x
    calc
      _ ≤ ‖ω x‖ * ‖-clockwiseQuarterTurn (g x)‖ := (ω x).le_opNorm _
      _ ≤ ‖ω‖ * ‖g x‖ := by rw [norm_neg, norm_clockwiseQuarterTurn]; gcongr; exact ω.norm_coe_le_norm x
      _ = _ := mul_comm _ _
  refine hbound.trans_eq ?_
  rw [integral_mul_const, P.fourierPerimeterMeasure_eq_withDensity f, measureReal_def,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    integral_norm_eq_lintegral_enorm hint.aestronglyMeasurable]

/-- The variation of the Fourier indicator gradient is at most half the
perimeter of its frequency polygon. -/
theorem fourierPerimeterMeasure_univ_le_halfPerimeter (f : P.continuousRealFourierSpace) :
    P.fourierPerimeterMeasure f univ ≤ P.halfPerimeter := by
  apply measure_le_halfPerimeter_of_projection_le_width P
    (P.measurable_fourierUnitNormal f) (P.norm_fourierUnitNormal f)
  intro θ
  rw [← Measure.restrict_univ (μ := P.fourierPerimeterMeasure f),
    P.projectionMass_fourierUnitNormal_restrict f _ MeasurableSet.univ]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (P.fourierSignedDerivative_variation_le f (direction θ))
  have hnonneg : 0 ≤ P.directionalWidth (clockwiseQuarterTurn (direction θ)) :=
    mul_nonneg (by norm_num) (P.support_nonneg _)
  rw [ENNReal.toReal_ofReal hnonneg] at h
  exact h

/-- On every measurable region the perimeter is controlled by the two
absolute projections along the lattice basis directions. -/
theorem exists_fourierPerimeterMeasure_real_le_add_variations :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : P.continuousRealFourierSpace) (s : Set (Torus basis)),
      MeasurableSet s → (P.fourierPerimeterMeasure f).real s ≤ C *
        ((P.fourierSignedDerivative f (basis 0)).variation.real s +
          (P.fourierSignedDerivative f (basis 1)).variation.real s) := by
  obtain ⟨C, hC, hbound⟩ := exists_measureReal_le_add_projectionMass (X := Torus basis) basis
  refine ⟨C, hC, fun f s hs => ?_⟩
  have h := hbound ((P.fourierPerimeterMeasure f).restrict s) (P.fourierUnitNormal f)
    (P.measurable_fourierUnitNormal f) (P.norm_fourierUnitNormal f)
  rw [P.projectionMass_fourierUnitNormal_restrict f _ hs,
    P.projectionMass_fourierUnitNormal_restrict f _ hs] at h
  simpa only [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] using h

end MinMax.FlatTorus.LatticePolygon
