import MinMax.FlatTorus.TorusLoopPolarTangents
import MinMax.FlatTorus.TorusResidualLoopRestrictions

/-!
# Scalar densities for dominated loop measures

Collinearity and the variation bound give a signed scalar density in the
reference direction. The residual then has nonnegative scalar density and
inherits the reference polar field.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Collinear unit vectors in the plane agree up to sign. -/
theorem unit_eq_or_neg_of_parallelogramDet_eq_zero {v w : Plane}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hdet : parallelogramDet v w = 0) :
    w = v ∨ w = -v := by
  have hMul : v 0 * w 1 = v 1 * w 0 := sub_eq_zero.mp hdet
  obtain ⟨c, hc⟩ : ∃ c : ℝ, w = c • v := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        have hZero : v = 0 := by
          ext i
          fin_cases i <;> assumption
        simp [hZero] at hv
      have hw0 : w 0 = 0 := by
        rw [h0, zero_mul] at hMul
        exact (mul_eq_zero.mp hMul.symm).resolve_left h1
      refine ⟨w 1 / v 1, ?_⟩
      ext i
      fin_cases i
      · change w 0 = (w 1 / v 1) * v 0
        rw [hw0, h0, mul_zero]
      · change w 1 = (w 1 / v 1) * v 1
        rw [div_mul_cancel₀ _ h1]
    · refine ⟨w 0 / v 0, ?_⟩
      ext i
      fin_cases i
      · change w 0 = (w 0 / v 0) * v 0
        rw [div_mul_cancel₀ _ h0]
      · change w 1 = (w 0 / v 0) * v 1
        rw [div_mul_eq_mul_div, eq_div_iff h0]
        simpa only [mul_comm] using hMul
  have hAbs : |c| = 1 := by
    simpa only [hc, norm_smul, hv, mul_one, Real.norm_eq_abs] using hw
  rcases abs_eq_abs.mp (hAbs.trans abs_one.symm) with h | h
  · left
    rw [hc, h, one_smul]
  · right
    rw [hc, h, neg_one_smul]

/-- A dominated vector measure with collinear polar directions has a signed
scalar density bounded by the domination factor. -/
theorem exists_signed_density_of_variation_le_of_collinear
    {U T : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation] [IsFiniteMeasure T.variation]
    {n : ℕ} (hDom : T.variation ≤ (n : ℝ≥0∞) • U.variation)
    {g h : Torus basis → Plane} (hg : Measurable g) (hh : Measurable h)
    (hhI : Integrable h T.variation) (hhD : T.variation.withDensityᵥ h = T)
    (hgN : ∀ z, ‖g z‖ = 1) (hhN : ∀ z, ‖h z‖ = 1)
    (hCollinear : ∀ᵐ z ∂T.variation, parallelogramDet (g z) (h z) = 0) :
    ∃ s : Torus basis → ℝ, Measurable s ∧ (∀ᵐ z ∂U.variation, |s z| ≤ (n : ℝ)) ∧
      Integrable (fun z => s z • g z) U.variation ∧
      U.variation.withDensityᵥ (fun z => s z • g z) = T := by
  let μ := U.variation
  let ν := T.variation
  let ρ := ν.rnDeriv μ
  have hAC : ν ≪ μ := hDom.absolutelyContinuous.trans
    (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
  have hρ : Measurable ρ := Measure.measurable_rnDeriv ν μ
  have hBound : ρ ≤ᵐ[μ] fun _ => (n : ℝ≥0∞) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hρ
    intro A hA _
    rw [← withDensity_apply _ hA, Measure.withDensity_rnDeriv_eq _ _ hAC,
      setLIntegral_const]
    exact hDom A
  let s (z : Torus basis) : ℝ := if h z = g z then (ρ z).toReal else -(ρ z).toReal
  have hs : Measurable s :=
    Measurable.ite (measurableSet_eq_fun hh hg) hρ.ennreal_toReal hρ.ennreal_toReal.neg
  have hsBound : ∀ᵐ z ∂μ, |s z| ≤ (n : ℝ) := by
    filter_upwards [hBound] with z hz
    have hReal := ENNReal.toReal_mono (ENNReal.natCast_ne_top n) hz
    simpa [s, apply_ite abs, abs_of_nonneg ENNReal.toReal_nonneg] using hReal
  have hC : ∀ᵐ z ∂ν, h z = g z ∨ h z = -g z :=
    hCollinear.mono fun z hz => unit_eq_or_neg_of_parallelogramDet_eq_zero (hgN z) (hhN z) hz
  rw [← Measure.withDensity_rnDeriv_eq _ _ hAC, ae_withDensity_iff hρ] at hC
  have hEq : (fun z => (ρ z).toReal • h z) =ᵐ[μ] (fun z => s z • g z) := by
    filter_upwards [hC] with z hz
    by_cases hzero : ρ z = 0
    · by_cases he : h z = g z <;> simp [s, he, hzero]
    · by_cases he : h z = g z
      · simp [s, he]
      · rw [(hz hzero).resolve_left he, smul_neg, show s z = -(ρ z).toReal from ite_eq_right he, neg_smul]
  have hI : Integrable (fun z => (ρ z).toReal • h z) μ := (integrable_rnDeriv_smul_iff hAC).mpr hhI
  refine ⟨s, hs, hsBound, hI.congr hEq, ?_⟩
  rw [← hhD, ← WithDensityᵥEq.congr_ae hEq]
  apply VectorMeasure.ext
  intro A hA
  rw [withDensityᵥ_apply hI hA, withDensityᵥ_apply hhI hA]
  exact setIntegral_rnDeriv_smul hAC hA

/-- A signed coefficient of a vector measure carried by a measurable set
vanishes almost everywhere off that set. -/
theorem ae_signedDensity_eq_zero_off_of_variation_carried
    {T : VectorMeasure (Torus basis) Plane} {μ : Measure (Torus basis)}
    {s : Torus basis → ℝ} {g : Torus basis → Plane} (hs : Measurable s) (hg : Measurable g)
    (hgN : ∀ z, ‖g z‖ = 1) (hI : Integrable (fun z => s z • g z) μ)
    (hT : μ.withDensityᵥ (fun z => s z • g z) = T)
    {D : Set (Torus basis)} (hD : MeasurableSet D) (hZero : T.variation Dᶜ = 0) :
    ∀ᵐ z ∂μ, z ∉ D → s z = 0 := by
  rw [← hT, Measure.variation_withDensityᵥ hI, withDensity_apply _ hD.compl] at hZero
  have hCoeff : Measurable (fun z => ‖s z • g z‖ₑ) := (hs.smul hg).enorm
  have hNull := (lintegral_eq_zero_iff hCoeff).mp hZero
  apply (ae_restrict_iff' hD.compl).mp
  filter_upwards [hNull] with z hz
  have h : s z • g z = 0 := enorm_eq_zero.mp hz
  apply (smul_eq_zero.mp h).resolve_right
  intro hgz
  have hNorm := hgN z
  rw [hgz, norm_zero] at hNorm
  exact zero_ne_one hNorm

/-- The polar directions of two mass-additively decomposed measures are
collinear almost everywhere for the dominated measure. -/
theorem SupportedLoopFamily.ae_parallelogramDet_polar_eq_zero_of_mass_additive
    {S H : Set (Torus basis)} {D : SupportedLoopFamily S} {E : SupportedLoopFamily H}
    {U T : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation] [IsFiniteMeasure T.variation]
    (hD : D.Represents U) (hE : E.Represents T) (hDU : D.totalLength = U.variation.real univ)
    (hET : E.totalLength = T.variation.real univ) (hAC : T.variation ≪ U.variation)
    {g h : Torus basis → Plane} (hgM : Measurable g) (hhM : Measurable h)
    (hg : Integrable g U.variation) (hh : Integrable h T.variation)
    (hgPolar : U.variation.withDensityᵥ g = U) (hhPolar : T.variation.withDensityᵥ h = T)
    (hgUnit : ∀ z, ‖g z‖ = 1) (hhUnit : ∀ z, ‖h z‖ = 1) :
    ∀ᵐ z ∂T.variation, parallelogramDet (g z) (h z) = 0 := by
  let A (i : D.Index) := range (D.loop i)
  let B (j : E.Index) := range (E.loop j)
  have hA (i : D.Index) : MeasurableSet (A i) :=
    (isCompact_range (D.loop i).continuous).isClosed.measurableSet
  have hVarD (i : D.Index) : (D.loopMeasure i).variation =
      (μH[1] : Measure (Torus basis)).restrict (A i) :=
    variation_torusPathVectorMeasure_eq_hausdorffMeasure _ _ _ (D.lipschitz i) (D.simple i)
  have hVarE (j : E.Index) : (E.loopMeasure j).variation =
      (μH[1] : Measure (Torus basis)).restrict (B j) :=
    variation_torusPathVectorMeasure_eq_hausdorffMeasure _ _ _ (E.lipschitz j) (E.simple j)
  have hSumD := D.variation_eq_sum_of_mass_additive hD hDU
  have hSumE := E.variation_eq_sum_of_mass_additive hE hET
  have hDomD (i : D.Index) : (D.loopMeasure i).variation ≤ U.variation := by
    rw [hSumD]
    exact Measure.le_sum (fun k => (D.loopMeasure k).variation) i
  have hDomE (j : E.Index) : (E.loopMeasure j).variation ≤ T.variation := by
    rw [hSumE]
    exact Measure.le_sum (fun k => (E.loopMeasure k).variation) j
  have hCover : ∀ᵐ z ∂T.variation, ∃ i, z ∈ A i := by
    apply hAC.ae_le
    change ∀ᵐ z ∂U.variation, ∃ i, z ∈ A i
    rw [hSumD, Measure.ae_sum_iff]
    intro i
    rw [hVarD i]
    exact (ae_restrict_mem (hA i)).mono fun z hz => ⟨i, hz⟩
  have hPair (i : D.Index) (j : E.Index) :
      ∀ᵐ z ∂(E.loopMeasure j).variation, z ∈ A i → parallelogramDet (g z) (h z) = 0 := by
    rw [hVarE j, ← ae_restrict_iff' (hA i), Measure.restrict_restrict (hA i)]
    exact ae_parallelogramDet_polar_eq_zero_on_common_torusLoops
      (D.initialLift i) (E.initialLift j) (D.loop i) (E.loop j)
      (D.initialLift_coe i) (E.initialLift_coe j) (D.lipschitz i) (E.lipschitz j) (D.simple i) (E.simple j)
      (hg.mono_measure (hDomD i)) (hh.mono_measure (hDomE j))
      (D.loopMeasure_eq_withDensity_of_mass_additive hD hDU hgM hg hgPolar hgUnit i)
      (E.loopMeasure_eq_withDensity_of_mass_additive hE hET hhM hh hhPolar hhUnit j)
  rw [hSumE, Measure.ae_sum_iff]
  intro j
  filter_upwards [ae_mono (hDomE j) hCover, ae_all_iff.mpr (fun i => hPair i j)] with z hz hPairz
  obtain ⟨i, hi⟩ := hz
  exact hPairz i hi

set_option maxHeartbeats 700000 in
/-- Subtracting a dominated, collinearly oriented cycle from the matching
multiple of the reference preserves the reference polar direction. -/
theorem exists_common_polar_of_dominated_loopFamilies
    {S H : Set (Torus basis)} {D : SupportedLoopFamily S} {E : SupportedLoopFamily H}
    {U T : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation] [IsFiniteMeasure T.variation]
    (hD : D.Represents U) (hE : E.Represents T) (hDU : D.totalLength = U.variation.real univ)
    (hET : E.totalLength = T.variation.real univ)
    {n : ℕ} (hDom : T.variation ≤ (n : ℝ≥0∞) • U.variation) :
    let R := (n : ℝ) • U - T
    ∃ g : Torus basis → Plane, Measurable g ∧ Integrable g U.variation ∧
      U.variation.withDensityᵥ g = U ∧ (∀ z, ‖g z‖ = 1) ∧
      R.variation ≪ U.variation ∧ Integrable g R.variation ∧ R.variation.withDensityᵥ g = R := by
  let R := (n : ℝ) • U - T
  have hAC : T.variation ≪ U.variation := hDom.absolutelyContinuous.trans
    (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
  obtain ⟨g, hg, hgI, hgD, hgN⟩ := exists_torusVectorMeasure_unitDensity U
  obtain ⟨h, hh, hhI, hhD, hhN⟩ := exists_torusVectorMeasure_unitDensity T
  have hCol := D.ae_parallelogramDet_polar_eq_zero_of_mass_additive hD hE hDU hET hAC
    hg hh hgI hhI hgD hhD hgN hhN
  obtain ⟨s, hs, hsBound, hsI, hsD⟩ :=
    exists_signed_density_of_variation_le_of_collinear hDom hg hh hhI hhD hgN hhN hCol
  let d (z : Torus basis) : ℝ := (n : ℝ) - s z
  have hd : Measurable d := measurable_const.sub hs
  have hdN : ∀ᵐ z ∂U.variation, 0 ≤ d z :=
    hsBound.mono fun z hz => sub_nonneg.mpr ((le_abs_self (s z)).trans hz)
  have hdEq : (fun z => d z • g z) = (fun z => (n : ℝ) • g z) - (fun z => s z • g z) := by
    funext z
    exact sub_smul _ _ _
  have hdI : Integrable (fun z => d z • g z) U.variation := by
    rw [hdEq]
    exact (hgI.smul (n : ℝ)).sub hsI
  have hR : U.variation.withDensityᵥ (fun z => d z • g z) = R := by
    rw [hdEq]
    change U.variation.withDensityᵥ ((n : ℝ) • g - (fun z => s z • g z)) = R
    rw [withDensityᵥ_sub (hgI.smul (n : ℝ)) hsI, withDensityᵥ_smul, hgD, hsD]
  have hWeighted : R.variation = U.variation.withDensity (fun z => ENNReal.ofReal (d z)) := by
    rw [← hR, Measure.variation_withDensityᵥ hdI]
    apply withDensity_congr_ae
    filter_upwards [hdN] with z hz
    rw [← ofReal_norm, norm_smul, hgN z, mul_one, Real.norm_of_nonneg hz]
  have hReal : (fun z => (ENNReal.ofReal (d z)).toReal • g z) =ᵐ[U.variation] fun z => d z • g z :=
    hdN.mono fun z hz => by
      change (ENNReal.ofReal (d z)).toReal • g z = d z • g z
      rw [ENNReal.toReal_ofReal hz]
  have hMeas : AEMeasurable (fun z => ENNReal.ofReal (d z)) U.variation :=
    (ENNReal.measurable_ofReal.comp hd).aemeasurable
  have hTop : ∀ᵐ z ∂U.variation, ENNReal.ofReal (d z) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hgR : Integrable g R.variation := by
    rw [hWeighted]
    exact (integrable_withDensity_iff_integrable_smul₀' hMeas hTop).mpr (hdI.congr hReal.symm)
  refine ⟨g, hg, hgI, hgD, hgN, hWeighted ▸ withDensity_absolutelyContinuous _ _, hgR, ?_⟩
  rw [hWeighted, ← withDensityᵥ_smul_eq_withDensityᵥ_withDensity' hMeas
    hTop (hdI.congr hReal.symm), WithDensityᵥEq.congr_ae hReal, hR]

end MinMax.FlatTorus
