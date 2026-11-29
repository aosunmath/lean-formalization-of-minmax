import MinMax.FlatTorus.TorusArcLengthMeasure
import MinMax.FlatTorus.TorusDensityMass
import MinMax.FlatTorus.TorusDensityRepresentativeFlip
import MinMax.FlatTorus.TorusSimpleLoopDecomposition

/-!
# Oriented restrictions in mass-additive loop families

A mass-additive simple-loop representation has no cancellation: every
component loop has the polar orientation of the represented vector measure.
If the residual variation is carried by a measurable reference carrier, this
identifies each loop current with the corresponding restriction of the
reference current.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal

variable {basis : LatticeBasis} {H : Set (Torus basis)}

private theorem restrict_eq_restrict_restrict_of_absolutelyContinuous
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {S L : Set X}
    (hS : MeasurableSet S) (hL : MeasurableSet L)
    (hAC : μ.restrict L ≪ μ.restrict S) :
    μ.restrict L = (μ.restrict S).restrict L := by
  have hZero : (μ.restrict L) Sᶜ = 0 := hAC (by simp [Measure.restrict_apply hS.compl])
  have hZeroMeasure : (μ.restrict L).restrict Sᶜ = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hZero
  calc
    μ.restrict L = (μ.restrict L).restrict S + (μ.restrict L).restrict Sᶜ :=
      (Measure.restrict_add_restrict_compl hS).symm
    _ = (μ.restrict L).restrict S := by rw [hZeroMeasure, add_zero]
    _ = (μ.restrict S).restrict L := by
      rw [Measure.restrict_restrict hS, Measure.restrict_restrict hL, inter_comm]

namespace SupportedLoopFamily

set_option maxHeartbeats 1200000 in
private theorem loopMeasure_eval_polar_eq_mass
    {D : SupportedLoopFamily H} {R : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure R.variation] (hD : D.Represents R)
    (hM : D.totalLength = R.variation.real univ)
    {g : Torus basis → Plane} (hg : Measurable g) (hgI : Integrable g R.variation)
    (hR : R.variation.withDensityᵥ g = R) (hgN : ∀ x, ‖g x‖ = 1)
    (j : D.Index) :
    vectorMeasureOneFormEval (D.loopMeasure j) (fun x => innerSL ℝ (g x)) =
      (D.loopMeasure j).variation.real univ := by
  classical
  let ν (k : D.Index) := (D.loopMeasure k).variation
  let ω (x : Torus basis) : Plane →L[ℝ] ℝ := innerSL ℝ (g x)
  have hFinite (k : D.Index) : IsFiniteMeasure (ν k) :=
    ⟨D.variation_loopMeasure_lt_top k⟩
  have hω : Measurable ω := (innerSL ℝ).continuous.measurable.comp hg
  have hωN (x : Torus basis) : ‖ω x‖ ≤ 1 := by
    change ‖innerSL ℝ (g x)‖ ≤ 1
    rw [innerSL_apply_norm, hgN]
  have hMass : Summable fun k => (ν k).real univ := by
    simpa only [ν, Measure.real_def, D.variation_loopMeasure_univ] using D.summableLength
  have hEvalSum : HasSum (fun k => vectorMeasureOneFormEval (D.loopMeasure k) ω)
      (vectorMeasureOneFormEval R ω) :=
    hasSum_vectorMeasureOneFormEval D.loopMeasure R D.variation_loopMeasure_lt_top hMass hD hω hωN
  have hEvalR : vectorMeasureOneFormEval R ω = R.variation.real univ := by
    rw [vectorMeasureOneFormEval_eq_integral_of_density hg hgI hR hω hωN]
    have hOne : (fun x => ω x (g x)) = fun _ => (1 : ℝ) := by
      funext x
      simp only [ω, innerSL_apply_apply, real_inner_self_eq_norm_sq, hgN x, one_pow]
    rw [hOne]
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hTermLe (k : D.Index) :
      vectorMeasureOneFormEval (D.loopMeasure k) ω ≤ (ν k).real univ := by
    let _ := hFinite k
    exact (le_abs_self _).trans
      ((abs_vectorMeasureOneFormEval_le (D.loopMeasure k) hω hωN).trans_eq (one_mul _))
  have hMassSum : (∑' k, (ν k).real univ) = R.variation.real univ := by
    change (∑' k, (D.loopMeasure k).variation.real univ) = R.variation.real univ
    calc
      (∑' k, (D.loopMeasure k).variation.real univ) = D.totalLength := by
        apply tsum_congr
        intro k
        rw [Measure.real_def, D.variation_loopMeasure_univ]
        rfl
      _ = R.variation.real univ := hM
  have hDefect : Summable fun k =>
      (ν k).real univ - vectorMeasureOneFormEval (D.loopMeasure k) ω :=
    hMass.sub hEvalSum.summable
  have hDefectNonneg (k : D.Index) :
      0 ≤ (ν k).real univ - vectorMeasureOneFormEval (D.loopMeasure k) ω :=
    sub_nonneg.mpr (hTermLe k)
  have hDefectHasSum : HasSum
      (fun k => (ν k).real univ - vectorMeasureOneFormEval (D.loopMeasure k) ω) 0 := by
    have h := hMass.hasSum.sub hEvalSum
    rw [hMassSum, hEvalR, sub_self] at h
    exact h
  have hDefectSum :
      (∑' k, ((ν k).real univ - vectorMeasureOneFormEval (D.loopMeasure k) ω)) = 0 :=
    hDefectHasSum.tsum_eq
  have hOneLe :
      (ν j).real univ - vectorMeasureOneFormEval (D.loopMeasure j) ω ≤ 0 := by
    rw [← hDefectSum]
    simpa only [Finset.sum_singleton] using
      hDefect.sum_le_tsum {j} (fun k _ => hDefectNonneg k)
  exact (sub_eq_zero.mp (le_antisymm hOneLe (hDefectNonneg j))).symm

/-- Saturation of the unit polar test identifies the orientation of a finite measure. -/
private theorem polarDensity_eq_of_saturation
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    {g : Torus basis → Plane} (hg : Measurable g) (hgN : ∀ x, ‖g x‖ = 1)
    (hEval : vectorMeasureOneFormEval V (fun x => innerSL ℝ (g x)) = V.variation.real univ) :
    V.variation.withDensityᵥ g = V := by
  let μ := V.variation
  obtain ⟨w, hw, hwI, hwD, hwN⟩ := exists_planeVectorMeasure_polar V
  have hM : Measurable (fun x => innerSL ℝ (g x)) := (innerSL ℝ).continuous.measurable.comp hg
  have hN (x : Torus basis) : ‖innerSL ℝ (g x)‖ ≤ 1 := by rw [innerSL_apply_norm, hgN]
  have hIntEq := vectorMeasureOneFormEval_eq_integral_of_density hw hwI hwD hM hN
  have hEq : (∫ x, ⟪g x, w x⟫_ℝ ∂μ) = ∫ _x, (1 : ℝ) ∂μ := by
    simpa only [innerSL_apply_apply, integral_const, smul_eq_mul, mul_one, μ] using hIntEq.symm.trans hEval
  have hMeas : AEStronglyMeasurable (fun x => ⟪g x, w x⟫_ℝ) μ :=
    (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.prodMk hw.aestronglyMeasurable)
  have hBound : ∀ᵐ x ∂μ, ‖⟪g x, w x⟫_ℝ‖ ≤ (1 : ℝ) := by
    filter_upwards [hwN] with x hx
    simpa only [Real.norm_eq_abs, hgN x, hx, mul_one] using abs_real_inner_le_norm (g x) (w x)
  have hIntegrable : Integrable (fun x => ⟪g x, w x⟫_ℝ) μ := Integrable.of_bound hMeas 1 hBound
  have hLe : (fun x => ⟪g x, w x⟫_ℝ) ≤ᵐ[μ] fun _ => (1 : ℝ) :=
    hBound.mono fun _ hx => (le_abs_self _).trans hx
  have hOne := (integral_eq_iff_of_ae_le hIntegrable (integrable_const 1) hLe).mp hEq
  have hOrient : g =ᵐ[μ] w := by
    filter_upwards [hOne, hwN] with x hx hxN
    exact (inner_eq_one_iff_of_norm_eq_one (hgN x) hxN).mp hx
  exact (WithDensityᵥEq.congr_ae hOrient).trans hwD

/-- In a mass-additive representation, every component loop has the
polar orientation of the represented vector measure. -/
theorem loopMeasure_eq_withDensity_of_mass_additive
    {D : SupportedLoopFamily H} {R : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure R.variation] (hD : D.Represents R)
    (hM : D.totalLength = R.variation.real univ)
    {g : Torus basis → Plane} (hg : Measurable g) (hgI : Integrable g R.variation)
    (hR : R.variation.withDensityᵥ g = R) (hgN : ∀ x, ‖g x‖ = 1)
    (j : D.Index) :
    (D.loopMeasure j).variation.withDensityᵥ g = D.loopMeasure j := by
  let : IsFiniteMeasure (D.loopMeasure j).variation := ⟨D.variation_loopMeasure_lt_top j⟩
  exact polarDensity_eq_of_saturation (D.loopMeasure j) hg hgN
    (loopMeasure_eval_polar_eq_mass hD hM hg hgI hR hgN j)

/-- A mass-additive loop family and its represented measure admit one
common everywhere-unit polar density. -/
theorem exists_common_unitDensity_of_mass_additive
    {D : SupportedLoopFamily H} {R : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure R.variation] (hD : D.Represents R)
    (hM : D.totalLength = R.variation.real univ) :
    ∃ g : Torus basis → Plane, Measurable g ∧ Integrable g R.variation ∧
      R.variation.withDensityᵥ g = R ∧ (∀ x, ‖g x‖ = 1) ∧
      ∀ j, (D.loopMeasure j).variation.withDensityᵥ g = D.loopMeasure j := by
  obtain ⟨g, hg, hgI, hR, hgN⟩ := exists_torusVectorMeasure_unitDensity R
  exact ⟨g, hg, hgI, hR, hgN,
    fun j => D.loopMeasure_eq_withDensity_of_mass_additive hD hM hg hgI hR hgN j⟩

/-- If residual variation is absolutely continuous with respect to length on
a measurable reference carrier, each simple-loop variation is precisely the
restriction of that reference length measure to its range. -/
theorem variation_loopMeasure_eq_reference_restrict
    {D : SupportedLoopFamily H} {R : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure R.variation] (hD : D.Represents R)
    (hM : D.totalLength = R.variation.real univ)
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hAC : R.variation ≪ (μH[1] : Measure (Torus basis)).restrict S)
    (j : D.Index) :
    (D.loopMeasure j).variation =
      ((μH[1] : Measure (Torus basis)).restrict S).restrict (range (D.loop j)) := by
  have hVar : R.variation = Measure.sum (fun k => (D.loopMeasure k).variation) :=
    D.variation_eq_sum_of_mass_additive hD hM
  have hνle : (D.loopMeasure j).variation ≤ R.variation := by
    rw [hVar]
    exact Measure.le_sum (fun k => (D.loopMeasure k).variation) j
  have hRange : MeasurableSet (range (D.loop j)) :=
    (isCompact_range (D.loop j).continuous).isClosed.measurableSet
  have hLoop : (D.loopMeasure j).variation =
      (μH[1] : Measure (Torus basis)).restrict (range (D.loop j)) := by
    exact variation_torusPathVectorMeasure_eq_hausdorffMeasure
      (D.initialLift j) (D.loop j) (D.initialLift_coe j) (D.lipschitz j) (D.simple j)
  rw [hLoop]
  apply restrict_eq_restrict_restrict_of_absolutelyContinuous _ hS hRange
  rw [← hLoop]
  exact hνle.absolutelyContinuous.trans hAC

/-- If the residual and reference currents have the same unit polar field,
then every mass-additive residual loop is the oriented restriction of the
reference current to the loop range. -/
theorem loopMeasure_eq_reference_restrict_of_mass_additive
    {D : SupportedLoopFamily H} {R Q : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure R.variation] (hD : D.Represents R)
    (hM : D.totalLength = R.variation.real univ)
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hAC : R.variation ≪ (μH[1] : Measure (Torus basis)).restrict S)
    {g : Torus basis → Plane} (hg : Measurable g) (hgR : Integrable g R.variation)
    (hR : R.variation.withDensityᵥ g = R) (hgN : ∀ x, ‖g x‖ = 1)
    (hgS : Integrable g ((μH[1] : Measure (Torus basis)).restrict S))
    (hQ : ((μH[1] : Measure (Torus basis)).restrict S).withDensityᵥ g = Q)
    (j : D.Index) :
    D.loopMeasure j = Q.restrict (range (D.loop j)) := by
  have hRange : MeasurableSet (range (D.loop j)) :=
    (isCompact_range (D.loop j).continuous).isClosed.measurableSet
  calc
    D.loopMeasure j = (D.loopMeasure j).variation.withDensityᵥ g :=
      (D.loopMeasure_eq_withDensity_of_mass_additive hD hM hg hgR hR hgN j).symm
    _ = (((μH[1] : Measure (Torus basis)).restrict S).restrict
        (range (D.loop j))).withDensityᵥ g := by
      rw [D.variation_loopMeasure_eq_reference_restrict hD hM hS hAC j]
    _ = (((μH[1] : Measure (Torus basis)).restrict S).withDensityᵥ g).restrict
        (range (D.loop j)) := (restrict_withDensityVector hgS hRange).symm
    _ = Q.restrict (range (D.loop j)) := by rw [hQ]

end SupportedLoopFamily

/-- A residual loop identified by mass additivity can be reversed in the
reference representative without changing its parity class or mass. -/
theorem IsTorusDensityRepresentative.flip_mass_additive_loop
    {Q R : VectorMeasure (Torus basis) Plane}
    {σ : IndicatorFilling.ComplementQuotient (latticeArea basis)} {m : ℝ}
    (hQrep : IsTorusDensityRepresentative Q σ m)
    {D : SupportedLoopFamily H} [IsFiniteMeasure R.variation]
    (hD : D.Represents R) (hM : D.totalLength = R.variation.real univ)
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hAC : R.variation ≪ (μH[1] : Measure (Torus basis)).restrict S)
    {g : Torus basis → Plane} (hg : Measurable g) (hgR : Integrable g R.variation)
    (hR : R.variation.withDensityᵥ g = R) (hgN : ∀ x, ‖g x‖ = 1)
    (hgS : Integrable g ((μH[1] : Measure (Torus basis)).restrict S))
    (hQ : ((μH[1] : Measure (Torus basis)).restrict S).withDensityᵥ g = Q)
    (j : D.Index) :
    IsTorusDensityRepresentative (Q - (2 : ℝ) • D.loopMeasure j) σ m := by
  have hRange : MeasurableSet (range (D.loop j)) :=
    (isCompact_range (D.loop j).continuous).isClosed.measurableSet
  apply hQrep.flip_loop_of_restrict hRange (D.initialLift j) (D.loop j)
    (D.initialLift_coe j) (D.lipschitz j)
  exact D.loopMeasure_eq_reference_restrict_of_mass_additive
    hD hM hS hAC hg hgR hR hgN hgS hQ j

end MinMax.FlatTorus
