import MinMax.FlatTorus.MetricCurrentBoundedLipschitzDensity
import MinMax.FlatTorus.QuotientAreaCurrentChartRecovery
import MinMax.VolumeSpectrum.IntegralTestDuality

/-! # Lipschitz and Borel tests for plane-valued pushforwards -/

namespace MinMax.MetricCurrent.MetricTwoCurrent

open Filter FlatTorus Function MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private noncomputable def restrictCoefficientCLM (μ : Measure X) (D : Set X) (hD : MeasurableSet D) :
    Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ := by
  let L : Lp ℝ 1 μ →ₗ[ℝ] Lp ℝ 1 μ :=
    { toFun := MetricOneCurrent.l1Restriction μ D hD
      map_add' := fun a b => by
        apply Lp.ext
        filter_upwards [MetricOneCurrent.l1Restriction_coeFn μ D hD (a + b),
          MetricOneCurrent.l1Restriction_coeFn μ D hD a,
          MetricOneCurrent.l1Restriction_coeFn μ D hD b, Lp.coeFn_add a b,
          Lp.coeFn_add (MetricOneCurrent.l1Restriction μ D hD a) (MetricOneCurrent.l1Restriction μ D hD b)]
          with x hab ha hb hc hd
        rw [hab, hd, Pi.add_apply, ha, hb]
        by_cases hx : x ∈ D
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
          exact hc
        · simp [hx]
      map_smul' := fun r a => by
        apply Lp.ext
        filter_upwards [MetricOneCurrent.l1Restriction_coeFn μ D hD (r • a),
          MetricOneCurrent.l1Restriction_coeFn μ D hD a, Lp.coeFn_smul r a,
          Lp.coeFn_smul r (MetricOneCurrent.l1Restriction μ D hD a)]
          with x hra ha hc hd
        rw [RingHom.id_apply, hra, hd, Pi.smul_apply, ha]
        by_cases hx : x ∈ D <;> simp [hx, hc] }
  exact L.mkContinuous 1 fun a => by
    change ‖MetricOneCurrent.l1Restriction μ D hD a‖ ≤ 1 * ‖a‖
    rw [one_mul, MetricOneCurrent.norm_l1Restriction]
    rw [L1.norm_eq_integral_norm]
    exact setIntegral_le_integral (L1.integrable_coeFn a).norm (ae_of_all _ fun _ => norm_nonneg _)

/-- The planar density formula tested as an equality of metric two-currents
on bounded Lipschitz coefficients. -/
def HasPlanarDensityOnLipschitzTests (T : MetricTwoCurrent X) [(T.control : Measure X).WeaklyRegular]
    (ψ : X → Plane) {K : ℝ≥0} (hψ : LipschitzWith K ψ) (D : Set X) (hD : MeasurableSet D)
    (u : Plane → ℝ) : Prop :=
  ∀ (f : LipschitzTest Plane) (B : ℝ), (∀ x, ‖f x‖ ≤ B) → ∀ π ρ : LipschitzTest Plane,
    (T.restrictBorel D hD).action (f.comp ψ hψ) (π.comp ψ hψ) (ρ.comp ψ hψ) =
      ∫ x, u x * f x * planeWedge (fderiv ℝ π x) (fderiv ℝ ρ x)

/-- Equality with the planar signed-density action on bounded Lipschitz
coefficients determines the action on every bounded Borel coefficient. -/
theorem hasPlanarDensityOn_iff_lipschitz (T : MetricTwoCurrent X) [(T.control : Measure X).WeaklyRegular]
    (ψ : X → Plane) {K : ℝ≥0} (hψ : LipschitzWith K ψ) (D : Set X) (hD : MeasurableSet D)
    (u : Plane → ℝ) (huM : Measurable u) (hu : Integrable u) :
    T.HasPlanarDensityOn ψ hψ D hD u ↔ T.HasPlanarDensityOnLipschitzTests ψ hψ D hD u := by
  let μ := (T.control : Measure X)
  have hPull (f : LipschitzTest Plane) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
      let h : Integrable (f ∘ ψ) μ := Integrable.of_bound
        ((f.lipschitzWith.continuous.measurable.comp hψ.continuous.measurable).aestronglyMeasurable)
        B (Eventually.of_forall fun x => hB (ψ x))
      MetricOneCurrent.lipschitzToL1 T.control (f.comp ψ hψ) = h.toL1 (f ∘ ψ) := rfl
  constructor
  · intro h f B hB π ρ
    rw [T.restrictBorel_action, hPull f B hB]
    exact h f f.lipschitzWith.continuous.measurable B hB π ρ
  · intro h f hf B hB π ρ
    let ν := μ.map ψ
    let ω := (volume : Measure Plane).withDensity (fun x => ‖u x‖ₑ)
    let κ := ν + ω
    let _ : IsFiniteMeasure ω := isFiniteMeasure_withDensity (hasFiniteIntegral_iff_enorm.mp hu.2).ne
    have hν : ν ≤ (1 : ℝ≥0∞) • κ := by rw [one_smul]; exact Measure.le_add_right le_rfl
    have hω : ω ≤ (1 : ℝ≥0∞) • κ := by rw [one_smul]; exact Measure.le_add_left le_rfl
    let I : Lp ℝ 1 κ →L[ℝ] Lp ℝ 1 ν := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν
    let J : Lp ℝ 1 κ →L[ℝ] Lp ℝ 1 ω := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hω
    let hMP : MeasurePreserving ψ μ ν := ⟨hψ.continuous.measurable, rfl⟩
    let P := Lp.compMeasurePreservingₗᵢ (p := 1) (E := ℝ) ℝ ψ hMP
    let L := (T.l1CoefficientAction (π.comp ψ hψ) (ρ.comp ψ hψ)).comp
      ((restrictCoefficientCLM μ D hD).comp (P.toContinuousLinearMap.comp I))
    let s (x : Plane) : ℝ := if 0 ≤ u x then 1 else -1
    let w (x : Plane) : ℝ := planeWedge (fderiv ℝ π x) (fderiv ℝ ρ x)
    have hs : Measurable s := measurable_const.ite (measurableSet_le measurable_const huM) measurable_const
    have hw : Measurable w := by
      unfold w planeWedge
      exact ((measurable_fderiv_apply_const ℝ π _).mul (measurable_fderiv_apply_const ℝ ρ _)).sub
        ((measurable_fderiv_apply_const ℝ π _).mul (measurable_fderiv_apply_const ℝ ρ _))
    have hSign (x : Plane) : |u x| * s x = u x := by
      by_cases hx : 0 ≤ u x
      · simp [s, hx, abs_of_nonneg hx]
      · simp [s, hx, abs_of_neg (lt_of_not_ge hx)]
    have hWeight (x : Plane) : ‖s x * w x‖ ≤ (π.lipschitzConstant : ℝ) * ρ.lipschitzConstant := by
      have hsAbs : |s x| = 1 := by by_cases hx : 0 ≤ u x <;> simp [s, hx]
      rw [norm_mul, Real.norm_eq_abs (s x), hsAbs, one_mul, Real.norm_eq_abs]
      exact (abs_planeWedge_le _ _).trans (mul_le_mul
        (norm_fderiv_le_of_lipschitz ℝ π.lipschitzWith) (norm_fderiv_le_of_lipschitz ℝ ρ.lipschitzWith)
        (norm_nonneg _) π.lipschitzConstant.coe_nonneg)
    let R := (integralAgainstBoundedTest ω (fun x => s x * w x) (hs.mul hw).aestronglyMeasurable
      (Eventually.of_forall hWeight)).comp J
    have hEvalL (a : Lp ℝ 1 κ) (g : Plane → ℝ) (hg : (a : Plane → ℝ) =ᵐ[κ] g)
        (hgμ : Integrable (g ∘ ψ) μ) :
        L a = T.restrictedCoefficientAction (π.comp ψ hψ) (ρ.comp ψ hψ) (hgμ.toL1 (g ∘ ψ)) D hD := by
      have hI := (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν a).trans
        ((Measure.absolutelyContinuous_of_le_smul hν).ae_eq hg)
      have he : P (I a) = hgμ.toL1 (g ∘ ψ) := by
        apply Lp.ext
        exact ((Lp.coeFn_compMeasurePreserving (I a) hMP).trans (hMP.quasiMeasurePreserving.ae_eq_comp hI)).trans
          hgμ.coeFn_toL1.symm
      change T.restrictedCoefficientAction _ _ (P (I a)) D hD = _
      rw [he]
    have hEvalR (a : Lp ℝ 1 κ) (g : Plane → ℝ) (hg : (a : Plane → ℝ) =ᵐ[κ] g) :
        R a = ∫ x, u x * g x * w x := by
      have hJ := (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hω a).trans
        ((Measure.absolutelyContinuous_of_le_smul hω).ae_eq hg)
      dsimp only [R, ContinuousLinearMap.comp_apply]
      rw [integralAgainstBoundedTest_apply, integral_congr_ae (hJ.mono fun x hx => congrArg (fun y => y * (s x * w x)) hx)]
      have hnn : Measurable (fun x => ‖u x‖₊) := continuous_nnnorm.measurable.comp huM
      change (∫ x, g x * (s x * w x) ∂((volume : Measure Plane).withDensity (fun x => (‖u x‖₊ : ℝ≥0∞)))) = _
      rw [integral_withDensity_eq_integral_smul hnn]
      apply integral_congr_ae
      filter_upwards [] with x
      change |u x| * (g x * (s x * w x)) = _
      calc
        _ = (|u x| * s x) * g x * w x := by ring
        _ = _ := by rw [hSign]
    have hEq : L = R := continuousLinearMap_ext_boundedLipschitz κ L R fun g C hC => by
      let hg : Integrable g κ := Integrable.of_bound g.lipschitzWith.continuous.aestronglyMeasurable
        C (Eventually.of_forall hC)
      let hgμ : Integrable (g ∘ ψ) μ := Integrable.of_bound
        (g.lipschitzWith.continuous.measurable.comp hψ.continuous.measurable).aestronglyMeasurable
        C (Eventually.of_forall fun x => hC (ψ x))
      change L (hg.toL1 g) = R (hg.toL1 g)
      rw [hEvalL _ g hg.coeFn_toL1 hgμ, hEvalR _ g hg.coeFn_toL1, ← hPull g C hC,
        ← T.restrictBorel_action]
      exact h g C hC π ρ
    let hfκ : Integrable f κ := Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)
    let hfμ : Integrable (f ∘ ψ) μ := Integrable.of_bound
      (hf.comp hψ.continuous.measurable).aestronglyMeasurable B (Eventually.of_forall fun x => hB (ψ x))
    exact (hEvalL _ f hfκ.coeFn_toL1 hfμ).symm.trans
      ((congrArg (fun F : Lp ℝ 1 κ →L[ℝ] ℝ => F (hfκ.toL1 f)) hEq).trans (hEvalR _ f hfκ.coeFn_toL1))

/-- Open restrictions in the integer-rectifiability criterion may be compared
on the bounded Lipschitz tests of a metric current. -/
theorem hasIntegerPlanarCoordinatePushforwards_iff_lipschitz (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular] :
    T.HasIntegerPlanarCoordinatePushforwards ↔
      ∀ (ψ : X → Plane) (K : ℝ≥0) (hψ : LipschitzWith K ψ) (O : Set X) (hO : IsOpen O),
        ∃ u : Plane → ℝ, Measurable u ∧ Integrable u ∧
          (∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, u x = k) ∧
          T.HasPlanarDensityOnLipschitzTests ψ hψ O hO.measurableSet u := by
  constructor
  · intro h ψ K hψ O hO
    obtain ⟨u, huM, hu, hInt, hAct⟩ := h ψ K hψ O hO
    exact ⟨u, huM, hu, hInt, (T.hasPlanarDensityOn_iff_lipschitz ψ hψ O hO.measurableSet u huM hu).mp hAct⟩
  · intro h ψ K hψ O hO
    obtain ⟨u, huM, hu, hInt, hAct⟩ := h ψ K hψ O hO
    exact ⟨u, huM, hu, hInt, (T.hasPlanarDensityOn_iff_lipschitz ψ hψ O hO.measurableSet u huM hu).mpr hAct⟩

end MinMax.MetricCurrent.MetricTwoCurrent
