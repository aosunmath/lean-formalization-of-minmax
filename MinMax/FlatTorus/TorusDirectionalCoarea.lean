import MinMax.FlatTorus.TorusDirectionalVariationLimit
import MinMax.FlatTorus.ThresholdIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Directional coarea for torus threshold boundaries

When the real density and its threshold indicators have finite boundary
measures, the scalar projected threshold masses are measurable in the
direction and the threshold. Fatou applied to the translation quotients
bounds the integrated threshold mass by the original projected mass.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

private noncomputable def coareaStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem tendsto_coareaStep : Tendsto coareaStep atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by
    change 0 < coareaStep n
    dsimp [coareaStep]
    positivity⟩

private noncomputable def thresholdIncrement (f : Torus basis → ℝ) (n : ℕ) (a : Plane) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖coareaStep n‖⁻¹ *
    ∫⁻ x, ‖thresholdIndicator (f (x - ((coareaStep n • clockwiseQuarterTurn a : Plane) : Torus basis))) t -
      thresholdIndicator (f x) t‖ₑ ∂latticeProbability basis

private theorem measurable_thresholdIncrement {f : Torus basis → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (fun p : Plane × ℝ => thresholdIncrement f n p.1 p.2) := by
  let shift (p : (Plane × ℝ) × Torus basis) :=
    p.2 - ((coareaStep n • clockwiseQuarterTurn p.1.1 : Plane) : Torus basis)
  have hV : Continuous (fun p : (Plane × ℝ) × Torus basis => coareaStep n • clockwiseQuarterTurn p.1.1) :=
    (continuous_const (y := coareaStep n)).smul
      (continuous_clockwiseQuarterTurn.comp (continuous_fst.comp continuous_fst))
  have hShift : Continuous shift := continuous_snd.sub
    (QuotientAddGroup.continuous_mk.comp hV)
  have hT : Measurable (fun p : (Plane × ℝ) × Torus basis => p.1.2) := measurable_snd.comp measurable_fst
  exact measurable_const.mul
    (((measurable_thresholdIndicator (hf.comp hShift.measurable) hT).sub
      (measurable_thresholdIndicator (hf.comp measurable_snd) hT)).enorm.lintegral_prod_right')

private theorem ofReal_translateQuotient_eq_lintegral {u : Lp ℝ 1 (latticeProbability basis)}
    {f : Torus basis → ℝ} (h : (⇑u : Torus basis → ℝ) =ᵐ[latticeProbability basis] f)
    (y : Torus basis) (e : ℝ) :
    ENNReal.ofReal ((∫ x, ‖u (x - y) - u x‖ ∂latticeProbability basis) / ‖e‖) =
      ENNReal.ofReal ‖e‖⁻¹ * ∫⁻ x, ‖f (x - y) - f x‖ₑ ∂latticeProbability basis := by
  let μ := latticeProbability basis
  have hu := L1.integrable_coeFn u
  have hSub : Integrable (fun x => u (x - y) - u x) μ := (hu.comp_sub_right y).sub hu
  have hTrans : ∀ᵐ x ∂μ, u (x - y) = f (x - y) :=
    (measurePreserving_sub_right μ y).quasiMeasurePreserving.tendsto_ae h
  have he : (fun x => ‖u (x - y) - u x‖ₑ) =ᵐ[μ] (fun x => ‖f (x - y) - f x‖ₑ) := by
    filter_upwards [hTrans, h] with x ht hx
    rw [ht, show u x = f x from hx]
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)),
    ofReal_integral_norm_eq_lintegral_enorm hSub, lintegral_congr_ae he]

set_option maxHeartbeats 1200000 in
private theorem tendsto_thresholdIncrement {f : Torus basis → ℝ} (a : Plane) (t : ℝ)
    (w : Lp ℝ 1 (latticeProbability basis))
    (hw : (⇑w : Torus basis → ℝ) =ᵐ[latticeProbability basis] fun x => thresholdIndicator (f x) t)
    (W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis w ω = vectorMeasureOneFormEval W ω.val) :
    Tendsto (fun n => thresholdIncrement f n a t) atTop
      (𝓝 (ENNReal.ofReal ((vectorMeasureProjection a W).variation.real univ))) := by
  have h := (tendsto_torusDirectionalIncrement_projectionMass w W hW a).comp tendsto_coareaStep
  have hN := (ENNReal.continuous_ofReal.tendsto _).comp h
  convert hN using 2 with n
  symm
  exact ofReal_translateQuotient_eq_lintegral hw _ _

set_option maxHeartbeats 1200000 in
private theorem lintegral_thresholdIncrement_eq {f : Torus basis → ℝ} (hf : Measurable f)
    {u : Lp ℝ 1 (latticeProbability basis)}
    (hu : (⇑u : Torus basis → ℝ) =ᵐ[latticeProbability basis] f) (a : Plane) (n : ℕ) :
    let μ := latticeProbability basis
    let y := ((coareaStep n • clockwiseQuarterTurn a : Plane) : Torus basis)
    (∫⁻ t, thresholdIncrement f n a t) =
      ENNReal.ofReal ((∫ x, ‖u (x - y) - u x‖ ∂μ) / ‖coareaStep n‖) := by
  intro μ y
  rw [ofReal_translateQuotient_eq_lintegral hu]
  change (∫⁻ t, ENNReal.ofReal ‖coareaStep n‖⁻¹ *
    ∫⁻ x, ‖thresholdIndicator (f (x - y)) t - thresholdIndicator (f x) t‖ₑ ∂μ) = _
  have hTranslate : Measurable (fun x => f (x - y)) :=
    hf.comp (continuous_id.sub continuous_const).measurable
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_thresholdDifference μ hTranslate hf]

set_option maxHeartbeats 3500000 in
/-- Directional coarea for a measurable real density when its threshold
boundaries are supplied. The projection masses are jointly measurable. -/
theorem torusDirectionalCoarea_of_thresholdBoundaries {f : Torus basis → ℝ} (hf : Measurable f)
    (u : Lp ℝ 1 (latticeProbability basis)) (hu : (⇑u : Torus basis → ℝ) =ᵐ[latticeProbability basis] f)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val)
    (w : ℝ → Lp ℝ 1 (latticeProbability basis))
    (hw : ∀ t, (⇑(w t) : Torus basis → ℝ) =ᵐ[latticeProbability basis] fun x => thresholdIndicator (f x) t)
    (W : ℝ → VectorMeasure (Torus basis) Plane) [hFinite : ∀ t, IsFiniteMeasure (W t).variation]
    (hW : ∀ t (ω : SmoothTorusOneForm basis), densityBoundaryTrace basis (w t) ω =
      vectorMeasureOneFormEval (W t) ω.val) :
    Measurable (fun p : Plane × ℝ => ENNReal.ofReal ((vectorMeasureProjection p.1 (W p.2)).variation.real univ)) ∧
      ∀ a : Plane, (∫⁻ t, ENNReal.ofReal ((vectorMeasureProjection a (W t)).variation.real univ)) ≤
        ENNReal.ofReal ((vectorMeasureProjection a U).variation.real univ) := by
  have hT (a : Plane) (t : ℝ) :
      Tendsto (fun n => thresholdIncrement f n a t) atTop
        (𝓝 (ENNReal.ofReal ((vectorMeasureProjection a (W t)).variation.real univ))) :=
    @tendsto_thresholdIncrement basis f a t (w t) (hw t) (W t) (hFinite t) (hW t)
  have hMeas (n : ℕ) : Measurable (fun p : Plane × ℝ => thresholdIncrement f n p.1 p.2) :=
    measurable_thresholdIncrement hf n
  have hLimitMeas : Measurable (fun p : Plane × ℝ =>
      ENNReal.ofReal ((vectorMeasureProjection p.1 (W p.2)).variation.real univ)) := by
    apply measurable_of_tendsto_metrizable hMeas
    exact tendsto_pi_nhds.mpr fun p : Plane × ℝ => hT p.1 p.2
  refine ⟨hLimitMeas, ?_⟩
  intro a
  let p (n : ℕ) : ℝ → ℝ≥0∞ :=
    (fun q : Plane × ℝ => thresholdIncrement f n q.1 q.2) ∘ Prod.mk a
  have hp (n : ℕ) : Measurable (p n) :=
    (hMeas n).comp (measurable_prodMk_left (x := a) (β := ℝ))
  have hLim : Tendsto (fun n => ∫⁻ t, p n t) atTop
      (𝓝 (ENNReal.ofReal ((vectorMeasureProjection a U).variation.real univ))) := by
    let R (n : ℕ) := ENNReal.ofReal ((∫ x, ‖u (x - ((coareaStep n • clockwiseQuarterTurn a : Plane) :
      Torus basis)) - u x‖ ∂latticeProbability basis) / ‖coareaStep n‖)
    have h : Tendsto R atTop (𝓝 (ENNReal.ofReal ((vectorMeasureProjection a U).variation.real univ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_torusDirectionalIncrement_projectionMass u U hU a).comp tendsto_coareaStep)
    exact h.congr' (Eventually.of_forall fun n => (lintegral_thresholdIncrement_eq hf hu a n).symm)
  calc
    _ = ∫⁻ t, liminf (fun n => p n t) atTop := by
      apply lintegral_congr
      intro t
      exact (hT a t).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ t, p n t) atTop := lintegral_liminf_le hp
    _ = _ := hLim.liminf_eq

end MinMax.FlatTorus
