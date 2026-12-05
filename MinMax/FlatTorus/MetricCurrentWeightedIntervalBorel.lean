import MinMax.FlatTorus.MetricCurrentBorelActionCoherence
import MinMax.FlatTorus.MetricCurrentWeightedIntervals
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Holder

/-!
# Recovering weighted interval currents from intrinsic coordinates

The identity coordinate on the compact unit interval identifies the Borel
coefficient action of a weighted interval current with integration against
its signed weight.  This detects the support of any independently supplied
weight representing the pushforward of a current carried by an arc piece.
-/

namespace MinMax.MetricCurrent

open Filter Function MeasureTheory Set unitInterval
open scoped ENNReal NNReal

/-- The inclusion of the compact unit interval into the real line, bundled
as a Lipschitz test. -/
noncomputable def unitIntervalIdentity : LipschitzTest I :=
  ⟨Subtype.val, 1, LipschitzWith.subtype_val (Icc (0 : ℝ) 1)⟩

@[simp] theorem unitIntervalIdentity_apply (t : I) : unitIntervalIdentity t = t := rfl

private noncomputable def intervalSign (w : ℝ → ℝ) (t : I) : ℝ :=
  if 0 < w t then 1 else if w t < 0 then -1 else 0

private theorem measurable_intervalSign {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (intervalSign w) := by
  unfold intervalSign
  refine Measurable.ite ((hw.comp measurable_subtype_coe) measurableSet_Ioi)
    measurable_const ?_
  exact Measurable.ite ((hw.comp measurable_subtype_coe) measurableSet_Iio)
    measurable_const measurable_const

private theorem norm_intervalSign_le_one (w : ℝ → ℝ) (t : I) :
    ‖intervalSign w t‖ ≤ 1 := by
  unfold intervalSign
  split_ifs <;> norm_num

private theorem intervalSign_mul_abs (w : ℝ → ℝ) (t : I) :
    intervalSign w t * |w t| = w t := by
  unfold intervalSign
  rcases lt_trichotomy (w t) 0 with hneg | hzero | hpos
  · simp [hneg, hneg.not_gt, abs_of_neg hneg]
  · simp [hzero]
  · simp [hpos, abs_of_pos hpos]

private theorem deriv_unitIntervalProjection_eq_one {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (fun s : ℝ => ((projIcc 0 1 zero_le_one s : I) : ℝ)) t = 1 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_id t).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs))

namespace MetricOneCurrent

private theorem restrictBorel_action_const_one_eq_borelCoefficientAction
    (T : MetricOneCurrent I) [(T.control : Measure I).WeaklyRegular]
    (E : Set I) (hE : MeasurableSet E) (π : LipschitzTest I) :
    (T.restrictBorel E hE).action (LipschitzTest.const 1) π =
      T.borelCoefficientAction π E hE := by
  rw [T.restrictBorel_action]
  unfold restrictedCoefficientAction borelCoefficientAction
  congr 1
  apply Lp.ext
  filter_upwards [
    l1Restriction_coeFn (T.control : Measure I) E hE
      (lipschitzToL1 T.control (LipschitzTest.const 1)),
    Integrable.coeFn_toL1 (integrable_const (1 : ℝ)),
    indicatorConstLp_coeFn (p := (1 : ℝ≥0∞))
      (μ := (T.control : Measure I)) (hs := hE)
      (hμs := measure_ne_top (T.control : Measure I) E) (c := (1 : ℝ))]
      with x hRestrict hOne hIndicator
  rw [hRestrict, hIndicator]
  change lipschitzToL1 T.control (LipschitzTest.const 1) x = 1 at hOne
  by_cases hx : x ∈ E <;> simp [hx, hOne]

end MetricOneCurrent

private theorem MetricOneCurrent.borelCoefficientAction_eq_of_action_eq
    (T U : MetricOneCurrent I) [(T.control : Measure I).WeaklyRegular]
    [(U.control : Measure I).WeaklyRegular]
    (h : T.action = U.action) (π : LipschitzTest I)
    (E : Set I) (hE : MeasurableSet E) :
    T.borelCoefficientAction π E hE = U.borelCoefficientAction π E hE := by
  have hRestrict := T.restrictBorel_action_eq_of_action_eq U h E hE
  have hValue := congrFun (congrFun hRestrict (LipschitzTest.const 1)) π
  simpa only [MetricOneCurrent.restrictBorel_action_const_one_eq_borelCoefficientAction]
    using hValue

private theorem lipschitzToL1_eq_continuousToLp (μ : FiniteMeasure I)
    (f : LipschitzTest I) :
    MetricOneCurrent.lipschitzToL1 μ f =
      ContinuousMap.toLp 1 (μ : Measure I) ℝ
        ⟨f, f.lipschitzWith.continuous⟩ := by
  apply Lp.ext
  exact (Integrable.coeFn_toL1
    ((BoundedContinuousFunction.mkOfCompact
      (⟨f, f.lipschitzWith.continuous⟩ : C(I, ℝ))).integrable
        (μ := (μ : Measure I)))).trans
    (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (μ : Measure I)
      (⟨f, f.lipschitzWith.continuous⟩ : C(I, ℝ))).symm

/-- For the identity coordinate on the compact unit interval, the Borel
coefficient of the pushed weighted interval current is exactly integration
of the weight over the selected parameters. -/
theorem weightedInterval_borelCoefficientAction
    (w : ℝ → ℝ) (hw : Integrable w (volume.restrict (Ioc (0 : ℝ) 1)))
    (hW : Measurable w) (E : Set I) (hE : MeasurableSet E) :
    let c : ℝ → I := projIcc 0 1 zero_le_one
    let V := (weightedIntervalMetricOneCurrent zero_le_one w hw).pushforward c
      (LipschitzWith.projIcc zero_le_one)
    V.borelCoefficientAction unitIntervalIdentity E hE =
      ∫ t in Ioc (0 : ℝ) 1,
        E.indicator (fun x : I => w x) (c t) := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  let c : ℝ → I := projIcc 0 1 zero_le_one
  let hc : LipschitzWith 1 c := LipschitzWith.projIcc zero_le_one
  let W := weightedIntervalMetricOneCurrent zero_le_one w hw
  let V := W.pushforward c hc
  have hVControl : (V.control : Measure I) = (W.control : Measure ℝ).map c := by
    simp only [V, MetricOneCurrent.pushforward, one_smul, FiniteMeasure.toMeasure_map]
  let sgnI := intervalSign w
  have hsgnI : Measurable sgnI := measurable_intervalSign hW
  let sgnLp : Lp ℝ ∞ (V.control : Measure I) :=
    (memLp_top_of_bound hsgnI.aestronglyMeasurable 1
      (Eventually.of_forall (norm_intervalSign_le_one w))).toLp sgnI
  let F : Lp ℝ 1 (V.control : Measure I) →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (V.control : Measure I) ∞ 1 sgnLp
  have hFunctional : V.l1CoefficientAction unitIntervalIdentity = F := by
    apply coefficientFunctional_ext (V.control : Measure I)
    intro f
    rw [← lipschitzToL1_eq_continuousToLp V.control f,
      V.l1CoefficientAction_lipschitz]
    change V.action f unitIntervalIdentity = F
      (ContinuousMap.toLp 1 (V.control : Measure I) ℝ
        ⟨f, f.lipschitzWith.continuous⟩)
    calc
      V.action f unitIntervalIdentity = ∫ t, w t * f (c t) ∂μ := by
        change (∫ t, (w t * f (c t)) *
          deriv (fun s : ℝ => ((c s : I) : ℝ)) t ∂μ) = _
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,
          ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1)] with t ht htOne
        rw [deriv_unitIntervalProjection_eq_one ⟨ht.1, lt_of_le_of_ne ht.2 htOne⟩, mul_one]
      _ = ∫ t, (sgnI (c t) * f (c t)) ∂(W.control : Measure ℝ) := by
        change (∫ t, w t * f (c t) ∂μ) =
          ∫ t, sgnI (c t) * f (c t)
            ∂μ.withDensity (fun t => ENNReal.ofReal |w t|)
        rw [integral_withDensity_eq_integral_toReal_smul₀
          hw.abs.aemeasurable.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        have hcEq : ((c t : I) : ℝ) = t :=
          congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht))
        have hsign : intervalSign w (c t) * |w t| = w t := by
          simpa only [hcEq] using intervalSign_mul_abs w (c t)
        simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
        rw [show sgnI (c t) = intervalSign w (c t) from rfl]
        calc
          w t * f (c t) = (intervalSign w (c t) * |w t|) * f (c t) := by rw [hsign]
          _ = |w t| * (intervalSign w (c t) * f (c t)) := by ring
      _ = ∫ x, sgnI x * f x ∂(V.control : Measure I) := by
        rw [hVControl]
        exact (integral_map_of_stronglyMeasurable hc.continuous.measurable
          (hsgnI.mul f.lipschitzWith.continuous.measurable).stronglyMeasurable).symm
      _ = F (ContinuousMap.toLp 1 (V.control : Measure I) ℝ
          ⟨f, f.lipschitzWith.continuous⟩) := by
        rw [ContinuousLinearMap.lpPairing_eq_integral]
        apply integral_congr_ae
        filter_upwards [MemLp.coeFn_toLp
          (memLp_top_of_bound hsgnI.aestronglyMeasurable 1
            (Eventually.of_forall (norm_intervalSign_le_one w))),
          ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (V.control : Measure I)
            (⟨f, f.lipschitzWith.continuous⟩ : C(I, ℝ))] with x hσx hfx
        change sgnI x * f x = sgnLp x *
          ContinuousMap.toLp 1 (V.control : Measure I) ℝ
            (⟨f, f.lipschitzWith.continuous⟩ : C(I, ℝ)) x
        rw [hσx, hfx]
        rfl
  change V.borelCoefficientAction unitIntervalIdentity E hE = _
  unfold MetricOneCurrent.borelCoefficientAction
  rw [hFunctional, ContinuousLinearMap.lpPairing_eq_integral]
  change (∫ x, sgnLp x *
    indicatorConstLp (μ := (V.control : Measure I)) 1 hE (by finiteness) (1 : ℝ) x
      ∂(V.control : Measure I)) = _
  calc
    _ = ∫ x, E.indicator sgnI x ∂(V.control : Measure I) := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp
        (memLp_top_of_bound hsgnI.aestronglyMeasurable 1
          (Eventually.of_forall (norm_intervalSign_le_one w))),
        indicatorConstLp_coeFn (p := (1 : ℝ≥0∞))
          (μ := (V.control : Measure I)) (hs := hE)
          (hμs := measure_ne_top (V.control : Measure I) E) (c := (1 : ℝ))]
          with x hσx hIx
      rw [hσx, hIx]
      by_cases hx : x ∈ E <;> simp [hx]
    _ = ∫ t, E.indicator sgnI (c t) ∂(W.control : Measure ℝ) := by
      rw [hVControl]
      exact integral_map_of_stronglyMeasurable hc.continuous.measurable
        ((hsgnI.indicator hE).stronglyMeasurable)
    _ = ∫ t, E.indicator (fun x : I => w x) (c t) ∂μ := by
      change (∫ t, E.indicator sgnI (c t)
          ∂μ.withDensity (fun t => ENNReal.ofReal |w t|)) = _
      rw [integral_withDensity_eq_integral_toReal_smul₀
        hw.abs.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      have hcEq : ((c t : I) : ℝ) = t :=
        congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht))
      have hsign : intervalSign w (c t) * |w t| = w t := by
        simpa only [hcEq] using intervalSign_mul_abs w (c t)
      simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
      by_cases hct : c t ∈ E
      · simp only [indicator_of_mem hct]
        rw [show sgnI (c t) = intervalSign w (c t) from rfl]
        rw [show w (c t) = w t by rw [hcEq]]
        exact (mul_comm _ _).trans hsign
      · simp [hct]

/-- Replacing an interval weight by a measurable restriction on which it
already vanishes almost everywhere does not change any metric-current action. -/
theorem weightedInterval_action_eq_indicator_of_ae_zero_off
    (w : ℝ → ℝ) (hw : Integrable w (volume.restrict (Ioc (0 : ℝ) 1)))
    (S : Set ℝ) (hS : MeasurableSet S)
    (hzero : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), t ∉ S → w t = 0) :
    let v := S.indicator w
    let hv : Integrable v (volume.restrict (Ioc (0 : ℝ) 1)) := hw.indicator hS
    (weightedIntervalMetricOneCurrent zero_le_one w hw).action =
      (weightedIntervalMetricOneCurrent zero_le_one v hv).action := by
  intro v hv
  have hwv : w =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] v := by
    filter_upwards [hzero] with t ht
    by_cases htm : t ∈ S
    · simp [v, htm]
    · simp [v, htm, ht htm]
  funext f π
  apply integral_congr_ae
  filter_upwards [hwv] with t ht
  rw [ht]

private theorem intervalBorelIntegrand_integrable
    (w : ℝ → ℝ) (hw : Integrable w (volume.restrict (Ioc (0 : ℝ) 1)))
    (E : Set I) (hE : MeasurableSet E) :
    Integrable (fun t : ℝ =>
      E.indicator (fun x : I => w x) (projIcc 0 1 zero_le_one t))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
  let c : ℝ → I := projIcc 0 1 zero_le_one
  have hPre : MeasurableSet (c ⁻¹' E) :=
    hE.preimage (LipschitzWith.projIcc zero_le_one).continuous.measurable
  have hEq : (fun t : ℝ => E.indicator (fun x : I => w x) (c t)) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) 1)] (c ⁻¹' E).indicator w := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have hcEq : ((c t : I) : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht))
    by_cases hct : c t ∈ E
    · calc
        E.indicator (fun x : I => w x) (c t) = w ((c t : I) : ℝ) :=
          by simp [hct]
        _ = w t := congrArg w hcEq
        _ = (c ⁻¹' E).indicator w t :=
          by simp [hct]
    · calc
        E.indicator (fun x : I => w x) (c t) = 0 := by simp [hct]
        _ = (c ⁻¹' E).indicator w t :=
          by simp [hct]
  exact (hw.indicator hPre).congr hEq.symm

/-- If an interval density represents the scalar-coordinate pushforward of a
current carried by a Borel arc piece, then the density vanishes almost
everywhere off the coordinate image of that piece. -/
theorem ae_zero_off_of_pushforward_action_eq_weightedInterval
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (T : MetricOneCurrent X) (D : Set X)
    (hSupport : ∀ᵐ x ∂(T.control : Measure X), x ∈ D)
    (β : LipschitzTest X)
    (hRange : ∀ x ∈ D, β x ∈ Icc (0 : ℝ) 1)
    (w : ℝ → ℝ) (hw : Integrable w (volume.restrict (Ioc (0 : ℝ) 1)))
    (hW : Measurable w) (hImage : MeasurableSet (β '' D))
    (hAction : (T.pushforward β β.lipschitzWith).action =
      (weightedIntervalMetricOneCurrent zero_le_one w hw).action) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), t ∉ β '' D → w t = 0 := by
  let c : ℝ → I := projIcc 0 1 zero_le_one
  let hc : LipschitzWith 1 c := LipschitzWith.projIcc zero_le_one
  let P := T.pushforward β β.lipschitzWith
  let W := weightedIntervalMetricOneCurrent zero_le_one w hw
  let U := P.pushforward c hc
  let V := W.pushforward c hc
  let B : Set I := Subtype.val ⁻¹' (β '' D)
  have hB : MeasurableSet B := hImage.preimage measurable_subtype_coe
  have hPImage : ∀ᵐ y ∂(P.control : Measure ℝ), y ∈ β '' D := by
    have hMap : ∀ᵐ y ∂(T.control : Measure X).map β, y ∈ β '' D :=
      (ae_map_iff β.lipschitzWith.continuous.measurable.aemeasurable
        hImage).2 (by
          filter_upwards [hSupport] with x hx
          exact ⟨x, hx, rfl⟩)
    simpa only [P, MetricOneCurrent.pushforward, FiniteMeasure.toMeasure_smul,
      FiniteMeasure.toMeasure_map] using
      (Measure.ae_smul_measure hMap β.lipschitzConstant)
  have hMapB : ∀ᵐ z ∂(P.control : Measure ℝ).map c, z ∈ B :=
    (ae_map_iff hc.continuous.measurable.aemeasurable hB).2 (by
      filter_upwards [hPImage] with y hy
      obtain ⟨x, hxD, hβx⟩ := hy
      have hyI : y ∈ Icc (0 : ℝ) 1 := by simpa only [← hβx] using hRange x hxD
      have hcEq : ((c y : I) : ℝ) = y :=
        congrArg Subtype.val (projIcc_of_mem zero_le_one hyI)
      change ((c y : I) : ℝ) ∈ β '' D
      rw [hcEq]
      exact ⟨x, hxD, hβx⟩)
  have hUB : ∀ᵐ z ∂(U.control : Measure I), z ∈ B := by
    simpa only [U, MetricOneCurrent.pushforward, FiniteMeasure.toMeasure_smul,
      FiniteMeasure.toMeasure_map] using (Measure.ae_smul_measure hMapB (1 : ℝ≥0))
  have hUV : U.action = V.action := by
    funext f π
    exact congrFun (congrFun hAction (f.comp c hc)) (π.comp c hc)
  have hUZero (E : Set I) (hE : MeasurableSet E) (hEB : E ⊆ Bᶜ) :
      U.borelCoefficientAction unitIntervalIdentity E hE = 0 := by
    have hBNull : (U.control : Measure I) Bᶜ = 0 := ae_iff.mp hUB
    have hENull : (U.control : Measure I) E = 0 := measure_mono_null hEB hBNull
    have hRealNull : (U.control : Measure I).real E = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).2 hENull
    have hBound := U.abs_borelCoefficientAction_le unitIntervalIdentity E hE
    have hAbs : |U.borelCoefficientAction unitIntervalIdentity E hE| = 0 := by
      apply le_antisymm
      · simpa only [hRealNull, mul_zero] using hBound
      · exact abs_nonneg _
    exact abs_eq_zero.mp hAbs
  let Epos : Set I := Bᶜ ∩ {x | 0 < w x}
  let Eneg : Set I := Bᶜ ∩ {x | w x < 0}
  have hEpos : MeasurableSet Epos :=
    hB.compl.inter ((hW.comp measurable_subtype_coe) measurableSet_Ioi)
  have hEneg : MeasurableSet Eneg :=
    hB.compl.inter ((hW.comp measurable_subtype_coe) measurableSet_Iio)
  let gpos : ℝ → ℝ := fun t => Epos.indicator (fun x : I => w x) (c t)
  let gneg : ℝ → ℝ := fun t => Eneg.indicator (fun x : I => w x) (c t)
  have hgposInt : Integrable gpos (volume.restrict (Ioc (0 : ℝ) 1)) :=
    intervalBorelIntegrand_integrable w hw Epos hEpos
  have hgnegInt : Integrable gneg (volume.restrict (Ioc (0 : ℝ) 1)) :=
    intervalBorelIntegrand_integrable w hw Eneg hEneg
  have hVZero (E : Set I) (hE : MeasurableSet E) (hEB : E ⊆ Bᶜ) :
      V.borelCoefficientAction unitIntervalIdentity E hE = 0 := by
    rw [← U.borelCoefficientAction_eq_of_action_eq V hUV unitIntervalIdentity E hE]
    exact hUZero E hE hEB
  have hgposIntegral : ∫ t, gpos t ∂volume.restrict (Ioc (0 : ℝ) 1) = 0 := by
    rw [← weightedInterval_borelCoefficientAction w hw hW Epos hEpos]
    exact hVZero Epos hEpos inter_subset_left
  have hgnegIntegral : ∫ t, gneg t ∂volume.restrict (Ioc (0 : ℝ) 1) = 0 := by
    rw [← weightedInterval_borelCoefficientAction w hw hW Eneg hEneg]
    exact hVZero Eneg hEneg inter_subset_left
  have hgposNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] gpos := by
    filter_upwards [] with t
    by_cases ht : c t ∈ Epos
    · rw [show gpos t = w (c t) by simp [gpos, ht]]
      exact le_of_lt ht.2
    · simp [gpos, ht]
  have hgnegNonpos : gneg ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
    filter_upwards [] with t
    by_cases ht : c t ∈ Eneg
    · rw [show gneg t = w (c t) by simp [gneg, ht]]
      exact le_of_lt ht.2
    · simp [gneg, ht]
  have hgposZero : gpos =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hgposNonneg hgposInt).mp hgposIntegral
  have hnegNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun t => -gneg t := by
    filter_upwards [hgnegNonpos] with t ht
    exact neg_nonneg.mpr ht
  have hnegIntegral : ∫ t, -gneg t ∂volume.restrict (Ioc (0 : ℝ) 1) = 0 := by
    rw [integral_neg, hgnegIntegral, neg_zero]
  have hnegZero : (fun t => -gneg t) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnegNonneg hgnegInt.neg).mp hnegIntegral
  filter_upwards [hgposZero, hnegZero,
    ae_restrict_mem (μ := volume) measurableSet_Ioc] with t htPos htNeg htI hOutside
  have hcEq : ((c t : I) : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioc_subset_Icc_self htI))
  have hcOutside : c t ∈ Bᶜ := by
    change ((c t : I) : ℝ) ∉ β '' D
    simpa only [hcEq] using hOutside
  rcases lt_trichotomy (w t) 0 with hneg | hzero | hpos
  · have hct : c t ∈ Eneg := ⟨hcOutside, by
      change w ((c t : I) : ℝ) < 0
      rw [hcEq]
      exact hneg⟩
    have hg : gneg t = w t := by simp [gneg, hct, hcEq]
    rw [hg] at htNeg
    exact (neg_ne_zero.mpr (ne_of_lt hneg)).elim htNeg
  · exact hzero
  · have hct : c t ∈ Epos := ⟨hcOutside, by
      change 0 < w ((c t : I) : ℝ)
      rw [hcEq]
      exact hpos⟩
    have hg : gpos t = w t := by simp [gpos, hct, hcEq]
    rw [hg] at htPos
    exact (ne_of_gt hpos).elim htPos

/-- Under the coordinate-representation hypotheses, the independently given
integer density has a pointwise supported representative with exactly the same
weighted interval action.  This is the form consumed by intrinsic arc lifts. -/
theorem exists_supported_weightedInterval_of_pushforward_action_eq
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (T : MetricOneCurrent X) (D : Set X)
    (hSupport : ∀ᵐ x ∂(T.control : Measure X), x ∈ D)
    (β : LipschitzTest X)
    (hRange : ∀ x ∈ D, β x ∈ Icc (0 : ℝ) 1)
    (w : ℝ → ℝ) (hw : Integrable w (volume.restrict (Ioc (0 : ℝ) 1)))
    (hW : Measurable w) (hImage : MeasurableSet (β '' D))
    (hInteger : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ∃ k : ℤ, w t = k)
    (hAction : (T.pushforward β β.lipschitzWith).action =
      (weightedIntervalMetricOneCurrent zero_le_one w hw).action) :
    ∃ (v : ℝ → ℝ)
      (hv : Integrable v (volume.restrict (Ioc (0 : ℝ) 1))),
      v = (β '' D).indicator w ∧ Measurable v ∧
      (∀ t, t ∉ β '' D → v t = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ∃ k : ℤ, v t = k) ∧
      (T.pushforward β β.lipschitzWith).action =
        (weightedIntervalMetricOneCurrent zero_le_one v hv).action := by
  have hZero := ae_zero_off_of_pushforward_action_eq_weightedInterval
    T D hSupport β hRange w hw hW hImage hAction
  let v : ℝ → ℝ := (β '' D).indicator w
  let hv : Integrable v (volume.restrict (Ioc (0 : ℝ) 1)) := hw.indicator hImage
  refine ⟨v, hv, rfl, hW.indicator hImage, ?_, ?_, ?_⟩
  · intro t ht
    simp [v, ht]
  · filter_upwards [hInteger] with t ht
    obtain ⟨k, hk⟩ := ht
    by_cases htD : t ∈ β '' D
    · exact ⟨k, by simpa [v, htD] using hk⟩
    · exact ⟨0, by simp [v, htD]⟩
  · exact hAction.trans
      (weightedInterval_action_eq_indicator_of_ae_zero_off w hw (β '' D) hImage hZero)

end MinMax.MetricCurrent
