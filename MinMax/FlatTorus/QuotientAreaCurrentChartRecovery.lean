import MinMax.FlatTorus.MetricTwoCurrentBorelLocality
import MinMax.FlatTorus.MetricTwoCurrentBorelRestriction
import MinMax.FlatTorus.PlanarTopDegreeMass
import MinMax.FlatTorus.QuotientMetricTwoCurrentTransport
import MinMax.FlatTorus.QuotientRegularPlanarCoordinates

/-! # Recovering an intrinsic area action on a regular chart -/

namespace MinMax.MetricCurrent.MetricTwoCurrent

open Filter FlatTorus Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The Borel coefficient action of a current in specified planar coordinates. -/
def HasPlanarDensityOn (T : MetricTwoCurrent X) (ψ : X → Plane) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (D : Set X) (hD : MeasurableSet D) (u : Plane → ℝ) : Prop :=
  ∀ (f : Plane → ℝ) (hf : Measurable f) (B : ℝ) (hBound : ∀ x, ‖f x‖ ≤ B)
    (π ρ : LipschitzTest Plane),
    T.restrictedCoefficientAction (π.comp ψ hψ) (ρ.comp ψ hψ)
      ((Integrable.of_bound (hf.comp hψ.continuous.measurable).aestronglyMeasurable B
        (Eventually.of_forall fun x => hBound (ψ x))).toL1 (f ∘ ψ)) D hD =
      ∫ x, u x * f x * planeWedge (fderiv ℝ π x) (fderiv ℝ ρ x)

/-- The open-set integer pushforward criterion in dimension two, expressed
as equality of the canonical actions on bounded Borel coefficients. -/
def HasIntegerPlanarCoordinatePushforwards (T : MetricTwoCurrent X) : Prop :=
  ∀ (ψ : X → Plane) (K : ℝ≥0) (hψ : LipschitzWith K ψ) (O : Set X) (hO : IsOpen O),
    ∃ u : Plane → ℝ, Measurable u ∧ Integrable u ∧
      (∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, u x = k) ∧
      T.HasPlanarDensityOn ψ hψ O hO.measurableSet u

/-- A finite-control two-current is intrinsically integer rectifiable if
its control is absolutely continuous with respect to Hausdorff area, is
carried by countably many planar Lipschitz images, and has the open-set
integer coordinate pushforwards. -/
def IsIntegerRectifiable (T : MetricTwoCurrent X) : Prop :=
  (T.control : Measure X) ≪ (μH[2] : Measure X) ∧
    (∃ (g : ℕ → Plane → X) (S : ℕ → Set Plane) (K : ℕ → ℝ≥0),
      (∀ n, LipschitzOnWith (K n) (g n) (S n)) ∧ ∀ᵐ x ∂(T.control : Measure X), x ∈ ⋃ n, g n '' S n) ∧
    T.HasIntegerPlanarCoordinatePushforwards

/-- Pulling back a bounded Borel coefficient restricted to the planar image
of a chart piece is the same weighting as restricting to the original piece. -/
theorem exists_planar_density_for_borel_chart (T : MetricTwoCurrent X)
    (hT : T.HasIntegerPlanarCoordinatePushforwards)
    (p : Plane → X) (ψ : X → Plane) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    {O D : Set X} {V : Set Plane} (hO : IsOpen O) (hD : MeasurableSet D) (hDO : D ⊆ O)
    (hV : MeasurableSet V) (hImage : ψ '' D = V) (hInv : ∀ x ∈ O, p (ψ x) = x) :
    ∃ u : Plane → ℝ, Measurable u ∧ Integrable u ∧
      (∀ x ∉ V, u x = 0) ∧ (∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, u x = k) ∧
      T.HasPlanarDensityOn ψ hψ D hD u := by
  classical
  obtain ⟨a, haM, haI, haInt, ha⟩ := hT ψ K hψ O hO
  let u := V.indicator a
  refine ⟨u, haM.indicator hV, haI.indicator hV, fun x hx => indicator_of_notMem hx _, ?_, ?_⟩
  · filter_upwards [haInt] with x hx
    by_cases hxV : x ∈ V
    · simpa only [u, indicator_of_mem hxV] using hx
    · exact ⟨0, by simp [u, hxV]⟩
  · intro f hf B hBound π ρ
    let F := V.indicator f
    have hFM := hf.indicator hV
    have hNonneg : 0 ≤ B := (norm_nonneg _).trans (hBound 0)
    have hFB (x : Plane) : ‖F x‖ ≤ B := by
      by_cases hx : x ∈ V
      · simpa only [F, indicator_of_mem hx] using hBound x
      · simpa only [F, indicator_of_notMem hx, norm_zero] using hNonneg
    let μ := (T.control : Measure X)
    let bI : Integrable (f ∘ ψ) μ := Integrable.of_bound
      (hf.comp hψ.continuous.measurable).aestronglyMeasurable B (Eventually.of_forall fun x => hBound (ψ x))
    let cI : Integrable (F ∘ ψ) μ := Integrable.of_bound
      (hFM.comp hψ.continuous.measurable).aestronglyMeasurable B (Eventually.of_forall fun x => hFB (ψ x))
    have hRestrict : MetricOneCurrent.l1Restriction μ D hD (bI.toL1 (f ∘ ψ)) =
        MetricOneCurrent.l1Restriction μ O hO.measurableSet (cI.toL1 (F ∘ ψ)) := by
      apply Lp.ext
      filter_upwards [MetricOneCurrent.l1Restriction_coeFn μ D hD (bI.toL1 (f ∘ ψ)),
        MetricOneCurrent.l1Restriction_coeFn μ O hO.measurableSet (cI.toL1 (F ∘ ψ)),
        Integrable.coeFn_toL1 bI, Integrable.coeFn_toL1 cI] with x hb hc hbx hcx
      rw [hb, hc]
      by_cases hx : x ∈ D
      · have hψx : ψ x ∈ V := hImage ▸ mem_image_of_mem ψ hx
        rw [indicator_of_mem hx, indicator_of_mem (hDO hx), hbx, hcx]
        exact (indicator_of_mem hψx f).symm
      · rw [indicator_of_notMem hx]
        by_cases hxO : x ∈ O
        · have hψx : ψ x ∉ V := by
            rw [← hImage]
            rintro ⟨y, hy, hxy⟩
            exact hx (((hInv y (hDO hy)).symm.trans ((congrArg p hxy).trans (hInv x hxO))) ▸ hy)
          rw [indicator_of_mem hxO, hcx]
          exact (indicator_of_notMem hψx f).symm
        · rw [indicator_of_notMem hxO]
    change T.restrictedCoefficientAction (π.comp ψ hψ) (ρ.comp ψ hψ) (bI.toL1 (f ∘ ψ)) D hD = _
    unfold restrictedCoefficientAction
    rw [hRestrict]
    have hEval := ha F hFM B hFB π ρ
    change T.l1CoefficientAction (π.comp ψ hψ) (ρ.comp ψ hψ)
      (MetricOneCurrent.l1Restriction μ O hO.measurableSet (cI.toL1 (F ∘ ψ))) = _ at hEval
    rw [hEval]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ V <;> simp [F, u, hx]

/-- If both inverse chart coordinates have unit Lipschitz bounds, the
planar multiplicity's area is bounded by the control on the chart piece. -/
theorem planarDensityVariation_le_map_restrict_of_planarDensityOn
    (T : MetricTwoCurrent X) [(T.control : Measure X).WeaklyRegular]
    (β : Fin 2 → LipschitzTest X) (hβ : ∀ i, (β i).lipschitzConstant ≤ 1)
    (ψ : X → Plane) (hCoordinate : ∀ x i, ψ x i = β i x)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) (D : Set X) (hD : MeasurableSet D)
    (u : Plane → ℝ) (hu : Integrable u) (hAction : T.HasPlanarDensityOn ψ hψ D hD u) :
    (volume : Measure Plane).withDensity (fun x => ‖u x‖ₑ) ≤ ((T.control : Measure X).restrict D).map ψ := by
  classical
  let μ := (T.control : Measure X)
  let ν := (μ.restrict D).map ψ
  apply planarDensityVariation_le_of_borel_tests u hu ν
  intro E hE
  let A := D ∩ ψ ⁻¹' E
  have hA := hD.inter (hE.preimage hψ.continuous.measurable)
  let f := E.indicator (fun _ : Plane => (1 : ℝ))
  have hfM : Measurable f := measurable_const.indicator hE
  have hfB (x : Plane) : ‖f x‖ ≤ 1 := by by_cases hx : x ∈ E <;> simp [f, hx]
  let fI : Integrable (f ∘ ψ) μ := Integrable.of_bound
    (hfM.comp hψ.continuous.measurable).aestronglyMeasurable 1 (Eventually.of_forall fun x => hfB (ψ x))
  let a := fI.toL1 (f ∘ ψ)
  let b := MetricOneCurrent.lipschitzToL1 T.control (LipschitzTest.const 1)
  have hL1 : MetricOneCurrent.l1Restriction μ D hD a = MetricOneCurrent.l1Restriction μ A hA b := by
    apply Lp.ext
    filter_upwards [MetricOneCurrent.l1Restriction_coeFn μ D hD a,
      MetricOneCurrent.l1Restriction_coeFn μ A hA b, fI.coeFn_toL1,
      (integrable_const (1 : ℝ) : Integrable (fun _ : X => (1 : ℝ)) μ).coeFn_toL1] with x hD' hA' ha hb
    have hxB : b x = 1 := hb
    change a x = f (ψ x) at ha
    rw [hD', hA']
    by_cases hxD : x ∈ D <;> by_cases hxE : ψ x ∈ E <;> simp [A, f, ha, hxB, hxD, hxE]
  have hEval := hAction f hfM 1 hfB (planeCoordinate 0) (planeCoordinate 1)
  change T.l1CoefficientAction _ _ (MetricOneCurrent.l1Restriction μ D hD a) = _ at hEval
  rw [hL1] at hEval
  have hIntegral : (∫ x, u x * f x * planeWedge (fderiv ℝ (planeCoordinate 0) x)
      (fderiv ℝ (planeCoordinate 1) x)) = ∫ x in E, u x := by
    rw [← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ E <;> simp [f, hx]
  rw [hIntegral] at hEval
  let R := T.restrictBorel A hA
  have hTest (i : Fin 2) : (planeCoordinate i).comp ψ hψ =ᵐ[(R.control : Measure X)] β i :=
    Eventually.of_forall fun x => hCoordinate x i
  have hEq : R.action (LipschitzTest.const 1) (β 0) (β 1) = ∫ x in E, u x :=
    (R.action_eq_of_ae_tests (Eventually.of_forall fun _ => rfl) (hTest 0).symm (hTest 1).symm).trans hEval
  have hMass := R.mass_le (LipschitzTest.const 1) (β 0) (β 1) (by simp [LipschitzTest.const])
  rw [hEq] at hMass
  have hν : ν.real E = μ.real A := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hψ.continuous.measurable hE,
      Measure.restrict_apply (hE.preimage hψ.continuous.measurable), inter_comm]
  have hR : (R.control : Measure X).real univ = μ.real A := by
    change (μ.restrict A).real univ = _
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
  have hProd : ((β 0).lipschitzConstant : ℝ) * (β 1).lipschitzConstant ≤ 1 := by
    exact (mul_le_mul (by exact_mod_cast hβ 0) (by exact_mod_cast hβ 1)
      (NNReal.coe_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)).trans_eq (one_mul 1)
  have hMass' : |∫ x in E, u x| ≤
      ((β 0).lipschitzConstant : ℝ) * (β 1).lipschitzConstant * μ.real A := by
    simpa only [LipschitzTest.const, abs_one, integral_const, smul_eq_mul, mul_one, hR] using hMass
  rw [hν]
  exact hMass'.trans ((mul_le_mul_of_nonneg_right hProd measureReal_nonneg).trans_eq (one_mul _))

/-- A planar density recovered from the inverse chart also represents the
original restricted current on all Lipschitz test triples. -/
theorem restrictBorel_action_eq_planar_of_hasPlanarDensityOn
    (T : MetricTwoCurrent X) [(T.control : Measure X).WeaklyRegular]
    (p : Plane → X) {L : ℝ≥0} (hp : LipschitzWith L p)
    (ψ : X → Plane) {K : ℝ≥0} (hψ : LipschitzWith K ψ) (D : Set X) (hD : MeasurableSet D)
    (hInv : ∀ x ∈ D, p (ψ x) = x) (u : Plane → ℝ) (hAction : T.HasPlanarDensityOn ψ hψ D hD u)
    (f π ρ : LipschitzTest X) :
    (T.restrictBorel D hD).action f π ρ =
      ∫ x, u x * f (p x) * planeWedge (fderiv ℝ (π ∘ p) x) (fderiv ℝ (ρ ∘ p) x) := by
  let R := T.restrictBorel D hD
  let g := f.comp p hp
  let P := π.comp p hp
  let Q := ρ.comp p hp
  have hTest (a : LipschitzTest X) : (a.comp p hp).comp ψ hψ =ᵐ[(R.control : Measure X)] a := by
    change _ =ᵐ[(T.control : Measure X).restrict D] _
    filter_upwards [ae_restrict_mem hD] with x hx
    exact congrArg a (hInv x hx)
  have hActionEq := R.action_eq_of_ae_tests (hTest f).symm (hTest π).symm (hTest ρ).symm
  let F := BoundedContinuousFunction.mkOfCompact (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ))
  have hBound (x : Plane) : ‖g x‖ ≤ ‖F‖ := F.norm_coe_le_norm (p x)
  have hEval := hAction g.toFun g.lipschitzWith.continuous.measurable ‖F‖ hBound P Q
  exact hActionEq.trans hEval

end MinMax.MetricCurrent.MetricTwoCurrent
