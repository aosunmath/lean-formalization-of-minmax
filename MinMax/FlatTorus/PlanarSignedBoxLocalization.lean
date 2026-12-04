import MinMax.FlatTorus.PlanarBoxTraceStability
import MinMax.FlatTorus.PlanarBoundaryLocalAgreement
import MinMax.FlatTorus.SpliceParity

/-!
# Signed planar box localization

Scalar Lipschitz contraction preserves planar distributional variation.  In
particular, the positive and negative parts of an arbitrary signed BV density
are BV.  Applying the nonnegative box trace theorem to the two parts gives a
finite boundary for the restriction of any signed BV density to a rectangle.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set

/-- A translation estimate implies the corresponding distributional planar
variation bound. -/
theorem planarVariationBound_of_translate
    {u : Plane → ℝ} (hu : Integrable u volume) {B : ℝ} (hB : 0 ≤ B)
    (hTranslate : ∀ v : Plane,
      (∫ x, ‖u (x - v) - u x‖) ≤ B * ‖v‖) :
    PlanarVariationBound u B := by
  intro ψ hψ hψS hψ₁ v
  let F (t : ℝ) := ∫ x, u x * ψ (x + t • v)
  have hDeriv : HasDerivAt F (∫ x, u x * fderiv ℝ ψ x v) 0 := by
    simpa only [F, zero_smul, add_zero] using
      hasDerivAt_integral_mul_translate_plane hu ψ hψ hψS v 0
  apply hDeriv.le_of_lip' (mul_nonneg hB (norm_nonneg v))
  filter_upwards with t
  let y : Plane := t • v
  have hUt : Integrable (fun x => u (x - y)) volume := hu.comp_sub_right y
  have hSub : Integrable (fun x => u (x - y) - u x) volume := hUt.sub hu
  have hProd : Integrable (fun x => (u (x - y) - u x) * ψ x) volume :=
    hSub.mul_bdd hψ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hψ₁ x)
  have hShift := integral_add_right_eq_self
    (μ := (volume : Measure Plane)) (fun x => u (x - y) * ψ x) y
  have hEval : F t - F 0 = ∫ x, (u (x - y) - u x) * ψ x := by
    rw [show F t = ∫ x, u (x - y) * ψ x by
      change (∫ x, u x * ψ (x + y)) = _
      simpa only [add_sub_cancel_right] using hShift]
    rw [show F 0 = ∫ x, u x * ψ x by simp only [F, zero_smul, add_zero]]
    rw [← integral_sub
      (hUt.mul_bdd hψ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hψ₁ x))
      (hu.mul_bdd hψ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hψ₁ x))]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [hEval]
  calc
    ‖∫ x, (u (x - y) - u x) * ψ x‖
        ≤ ∫ x, ‖(u (x - y) - u x) * ψ x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖u (x - y) - u x‖ := by
      apply integral_mono hProd.norm hSub.norm
      intro x
      change ‖(u (x - y) - u x) * ψ x‖ ≤ ‖u (x - y) - u x‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by
        simpa only [Real.norm_eq_abs] using hψ₁ x)
    _ ≤ B * ‖y‖ := hTranslate y
    _ = (B * ‖v‖) * ‖t - 0‖ := by
      simp only [y, norm_smul, sub_zero, Real.norm_eq_abs]
      ring

/-- Composition with a scalar `1`-Lipschitz function cannot increase planar
distributional variation. -/
theorem PlanarVariationBound.comp_lipschitz
    {u : Plane → ℝ} {B : ℝ} (hvar : PlanarVariationBound u B)
    (hu : Integrable u volume) (hB : 0 ≤ B) {φ : ℝ → ℝ}
    (hφ : LipschitzWith 1 φ) (hφ₀ : φ 0 = 0) :
    PlanarVariationBound (φ ∘ u) B := by
  have hw : Integrable (φ ∘ u) volume :=
    memLp_one_iff_integrable.mp
      (hφ.comp_memLp hφ₀ (memLp_one_iff_integrable.mpr hu))
  apply planarVariationBound_of_translate hw hB
  intro v
  calc
    (∫ x, ‖(φ ∘ u) (x - v) - (φ ∘ u) x‖)
        ≤ ∫ x, ‖u (x - v) - u x‖ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((hu.comp_sub_right v).sub hu).norm
      filter_upwards with x
      change |φ (u (x - v)) - φ (u x)| ≤ |u (x - v) - u x|
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        hφ.dist_le_mul (u (x - v)) (u x)
    _ ≤ B * ‖v‖ := integral_norm_sub_translate_le_of_planarVariation hu hvar v

/-- Planar boundary identities are closed under subtraction. -/
theorem HasPlanarDensityBoundary.sub
    {u v : Lp ℝ 1 (volume : Measure Plane)}
    {U V : VectorMeasure Plane Plane}
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : HasPlanarDensityBoundary u U)
    (hV : HasPlanarDensityBoundary v V) :
    HasPlanarDensityBoundary (u - v) (U - V) := by
  let _ : IsFiniteMeasure (-V).variation := by
    rw [VectorMeasure.variation_neg]
    infer_instance
  intro ω hω hωC
  let d := planarExteriorDerivativeCoefficient ω
  have hd : Continuous d := continuous_planarExteriorDerivativeCoefficient hω
  obtain ⟨C, hC⟩ :=
    (hasCompactSupport_planarExteriorDerivativeCoefficient hωC).exists_bound_of_continuous hd
  obtain ⟨D, hD⟩ := hωC.exists_bound_of_continuous hω.continuous
  have hInt (w : Lp ℝ 1 (volume : Measure Plane)) :
      Integrable (fun x => w x * d x) volume :=
    (L1.integrable_coeFn w).mul_bdd hd.aestronglyMeasurable (Eventually.of_forall hC)
  have hCoe : (∫ x, (u - v) x * d x) =
      (∫ x, u x * d x) - ∫ x, v x * d x := by
    rw [← integral_sub (hInt u) (hInt v)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  rw [hCoe, hU ω hω hωC, hV ω hω hωC]
  rw [show U - V = U + -V from sub_eq_add_neg _ _,
    vectorMeasureOneFormEval_add U (-V) hω.continuous.measurable hD,
    vectorMeasureOneFormEval_neg, sub_eq_add_neg]

/-- Restricting an arbitrary signed planar BV density to a fixed open
rectangle produces another density with a finite vector-measure boundary. -/
theorem exists_planarBoxRestrict_boundary
    (u : Lp ℝ 1 (volume : Measure Plane))
    (U : VectorMeasure Plane Plane) [IsFiniteMeasure U.variation]
    (hU : HasPlanarDensityBoundary u U)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧
      HasPlanarDensityBoundary
        (planarDensitySplice (planarOpenBox a b c d)
          (measurableSet_planarOpenBox a b c d) 0 u) W := by
  let B := U.variation.real univ
  have hB : 0 ≤ B := measureReal_nonneg
  have hVar : PlanarVariationBound u B :=
    planarVariationBound_of_hasPlanarDensityBoundary u U hU
  have hPosComp : PlanarVariationBound (fun x => max (u x) 0) B := by
    simpa only [Function.comp_def] using
      hVar.comp_lipschitz (L1.integrable_coeFn u) hB
        MeasureTheory.Lp.lipschitzWith_pos_part (max_eq_right le_rfl)
  have hNegComp : PlanarVariationBound (fun x => max (-u x) 0) B := by
    have hLipNeg : LipschitzWith 1 (fun t : ℝ => max (-t) 0) := by
      exact (lipschitzWith_negPart : LipschitzWith 1 (negPart : ℝ → ℝ))
    have hNeg : PlanarVariationBound ((fun t : ℝ => max (-t) 0) ∘ u) B :=
      hVar.comp_lipschitz (L1.integrable_coeFn u) hB
        hLipNeg (by simp)
    simpa only [Function.comp_def] using hNeg
  have hPos : PlanarVariationBound (Lp.posPart u) B := by
    intro ψ hψ hψC hψ₁ v
    have h := hPosComp ψ hψ hψC hψ₁ v
    convert h using 1
    apply congrArg abs
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_posPart u] with x hx
    rw [hx]
  have hNeg : PlanarVariationBound (Lp.negPart u) B := by
    intro ψ hψ hψC hψ₁ v
    have h := hNegComp ψ hψ hψC hψ₁ v
    convert h using 1
    apply congrArg abs
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_negPart_eq_max u] with x hx
    rw [hx]
  obtain ⟨Upos, hUposFin, hUpos⟩ :=
    exists_planarDensityBoundary_of_planarVariation (Lp.posPart u) hPos
  obtain ⟨Uneg, hUnegFin, hUneg⟩ :=
    exists_planarDensityBoundary_of_planarVariation (Lp.negPart u) hNeg
  let _ := hUposFin
  let _ := hUnegFin
  have hPosNonneg : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ Lp.posPart u x := by
    filter_upwards [Lp.coeFn_posPart u] with x hx
    rw [hx]
    exact le_max_right _ _
  have hNegNonneg : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ Lp.negPart u x := by
    filter_upwards [Lp.coeFn_negPart_eq_max u] with x hx
    rw [hx]
    exact le_max_right _ _
  obtain ⟨Wpos, hWposFin, hWpos, _⟩ :=
    exists_planarBoxRestrict_boundary_mass_le_variation_add_norm
      (Lp.posPart u) Upos hUpos hab hcd hPosNonneg
  obtain ⟨Wneg, hWnegFin, hWneg, _⟩ :=
    exists_planarBoxRestrict_boundary_mass_le_variation_add_norm
      (Lp.negPart u) Uneg hUneg hab hcd hNegNonneg
  let _ := hWposFin
  let _ := hWnegFin
  let W := Wpos - Wneg
  have hWFin : IsFiniteMeasure W.variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  refine ⟨W, hWFin, ?_⟩
  have hSub := hWpos.sub hWneg
  rw [densitySplice_sub_densitySplice] at hSub
  have hParts : Lp.posPart u - Lp.negPart u = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Lp.posPart u) (Lp.negPart u),
      Lp.coeFn_posPart u, Lp.coeFn_negPart_eq_max u] with x hsub hpos hneg
    rw [hsub, Pi.sub_apply, hpos, hneg]
    by_cases hx : 0 ≤ u x
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      simp
    · have hx' : u x ≤ 0 := le_of_not_ge hx
      rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
      ring
  simpa only [hParts, sub_zero, W] using hSub

end MinMax.FlatTorus
