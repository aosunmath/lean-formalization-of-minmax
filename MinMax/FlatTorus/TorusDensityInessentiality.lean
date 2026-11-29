import MinMax.FlatTorus.TorusDensityRelaxation
import MinMax.FlatTorus.TorusIndicatorLoopDecomposition
import MinMax.FlatTorus.TorusArcCycleDensity
import MinMax.FlatTorus.MeasuredArcInessential
import MinMax.FlatTorus.TorusDensityOrientation
import MinMax.FlatTorus.TorusExtremeOrientationDisagreement

/-!
# Perturbations of extreme torus density classes

Two dominated perturbations of a sum of representatives with the same
extreme half-label force the perturbing cycle to have zero label.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- A measurable carrier is inessential if each simple loop dominated
by its length measure has zero winding. -/
theorem measuredArcInessential_of_simpleLoops {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hLoops : ∀ (x : Plane) {a : Torus basis} (γ : Path a a) (hx : (x : Torus basis) = a)
      {K : ℝ≥0}, LipschitzWith K γ → InjOn γ {t : I | 0 < t.val ∧ t.val < 1} →
      (torusPathVectorMeasure x γ hx).variation ≤ (μH[1] : Measure (Torus basis)).restrict S →
      torusPathVectorMeasure x γ hx univ = 0) : MeasuredArcInessential S := by
  intro U hU hDom hClosed
  obtain ⟨hFin, z, hz, u, hu⟩ := hU.exists_relativeDensity_of_closed hClosed
  let _ := hFin
  obtain ⟨D, hD, hm⟩ := hu.exists_mass_additive_simpleLoopFamily z hz
  obtain ⟨n, hn⟩ := hDom
  have hAC : U.variation ≪ (μH[1] : Measure (Torus basis)).restrict S :=
    hn.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
  have hLoop (j : D.Index) : D.loopMeasure j univ = 0 := by
    have hBound : (D.loopMeasure j).variation ≤ (μH[1] : Measure (Torus basis)).restrict S := by
      rw [D.variation_loopMeasure_eq_reference_restrict hD hm hS hAC j]
      exact Measure.restrict_le_self
    exact hLoops (D.initialLift j) (D.loop j) (D.initialLift_coe j) (D.lipschitz j) (D.simple j) hBound
  rw [← (hD univ MeasurableSet.univ).tsum_eq]
  simp only [hLoop, tsum_zero]

/-- The carrier of a density class with zero associated polygon is
inessential for all measure-dominated finite arc cycles. -/
theorem measuredArcInessential_of_zero_torusDensity_polygon
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hCarrier : W.variation = (μH[1] : Measure (Torus basis)).restrict S)
    (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) f)
        (W.variation.real univ) ∧ U univ = (2 : ℝ) • (z : Plane))
    (hZero : P.carrier = {0}) : MeasuredArcInessential S := by
  apply measuredArcInessential_of_simpleLoops hS
  intro x a γ hx K hγ _ hDom
  let T := torusPathVectorMeasure x γ hx
  have hBound : T.variation ≤ W.variation := hCarrier ▸ hDom
  let : IsFiniteMeasure T.variation := isFiniteMeasure_of_le _ hBound
  obtain ⟨z, hz, u, hu⟩ := exists_latticeLabel_and_relativeDensity_of_torusPath x γ hx hγ
  apply totalVector_eq_zero_of_dominated_torusDensity_inessential f W hW hS hCarrier P hP hZero
    T hu z hz (n := 1) Nat.one_pos
  simpa only [Nat.cast_one, one_smul] using hBound

/-- A dominated relative cycle carried by a measurable subset of the
reference boundary has a bounded scalar coefficient supported there. -/
theorem exists_supported_signed_density_of_dominated_torusDensity
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    {g : Torus basis → Plane} (hg : Measurable g) (hgI : Integrable g W.variation)
    (hgD : W.variation.withDensityᵥ g = W) (hgN : ∀ q, ‖g q‖ = 1)
    (T : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure T.variation]
    {v : Lp ℝ 1 (latticeArea basis)} (hv : HasTorusRelativeDensity T v)
    (zT : lattice basis) (hzT : T univ = (zT : Plane))
    {D : Set (Torus basis)} (hD : MeasurableSet D) (hDom : T.variation ≤ W.variation.restrict D) :
    ∃ c : Torus basis → ℝ, Measurable c ∧ (∀ᵐ q ∂W.variation, |c q| ≤ 1) ∧
      (∀ᵐ q ∂W.variation, q ∉ D → c q = 0) ∧
      W.variation.withDensityᵥ (fun q => c q • g q) = T := by
  obtain ⟨A, hA, hMassW⟩ := exists_mass_additive_simpleLoopFamily_of_areaIndicatorBoundary f W hW
  obtain ⟨B, hB, hMassT⟩ := hv.exists_mass_additive_simpleLoopFamily zT hzT
  have hLe : T.variation ≤ W.variation := hDom.trans Measure.restrict_le_self
  obtain ⟨h, hh, hhI, hhD, hhN⟩ := exists_torusVectorMeasure_unitDensity T
  have hCol := A.ae_parallelogramDet_polar_eq_zero_of_mass_additive hA hB hMassW hMassT
    hLe.absolutelyContinuous hg hh hgI hhI hgD hhD hgN hhN
  have hOne : T.variation ≤ ((1 : ℕ) : ℝ≥0∞) • W.variation := by simpa only [Nat.cast_one, one_smul] using hLe
  obtain ⟨c, hc, hcN, hcI, hcT⟩ := exists_signed_density_of_variation_le_of_collinear hOne hg hh hhI hhD hgN hhN hCol
  have hOff : T.variation Dᶜ = 0 := by
    have hMeasure := hDom Dᶜ
    rw [Measure.restrict_apply hD.compl, compl_inter_self, measure_empty, le_zero_iff] at hMeasure
    exact hMeasure
  refine ⟨c, hc, ?_, ae_signedDensity_eq_zero_off_of_variation_carried hc hg hgN hcI hcT hD hOff, hcT⟩
  simpa only [Nat.cast_one] using hcN

/-- Two dominated perturbations of the sum of representatives of one
extreme half-label force the perturbing total vector to vanish. -/
theorem totalVector_eq_zero_of_dominated_torusDensity_extreme_perturbations
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hCarrier : W.variation = (μH[1] : Measure (Torus basis)).restrict S)
    (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) f)
        (W.variation.real univ) ∧ U univ = (2 : ℝ) • (z : Plane))
    (z : lattice basis) (hz : (z : Plane) ∈ P.carrier.extremePoints ℝ)
    {m : ℕ} (hm : 0 < m) (U : Fin m → VectorMeasure (Torus basis) Plane)
    (hU : ∀ j, IsTorusDensityRepresentative (U j) (IndicatorFilling.project (latticeArea basis) f)
      (W.variation.real univ)) (hLabel : ∀ j, U j univ = (2 : ℝ) • (z : Plane))
    (T : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure T.variation]
    {v : Lp ℝ 1 (latticeArea basis)} (hv : HasTorusRelativeDensity T v)
    (zT : lattice basis) (hzT : T univ = (zT : Plane))
    (hDomPlus : ((∑ j, U j) + T).variation ≤ (m : ℝ≥0∞) • W.variation)
    (hDomMinus : ((∑ j, U j) - T).variation ≤ (m : ℝ≥0∞) • W.variation) : T univ = 0 := by
  let V := ∑ j, U j
  let : ∀ j, IsFiniteMeasure (U j).variation := fun j => (hU j).finiteVariation
  let : IsFiniteMeasure V.variation :=
    isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le Finset.univ U)
  let : IsFiniteMeasure ((m : ℝ≥0∞) • W.variation) :=
    W.variation.smul_finite (ENNReal.natCast_ne_top m)
  let : IsFiniteMeasure (V + T).variation := isFiniteMeasure_of_le _ hDomPlus
  let : IsFiniteMeasure (V - T).variation := isFiniteMeasure_of_le _ hDomMinus
  obtain ⟨u, hu⟩ : ∃ u : Fin m → Lp ℝ 1 (latticeArea basis), ∀ j, HasTorusRelativeDensity (U j) (u j) := by
    have h (j : Fin m) : ∃ u, HasTorusRelativeDensity (U j) u :=
      let ⟨u, hu, _⟩ := (hU j).parity
      ⟨u, hu⟩
    exact Classical.skolem.mp h
  have hRel : HasTorusRelativeDensity V (∑ j, u j) :=
    HasTorusRelativeDensity.finset_sum Finset.univ U u hu
  have hRelMinus : HasTorusRelativeDensity (V - T) ((∑ j, u j) - v) := by
    simpa only [Nat.cast_one, one_smul] using hRel.nsmul_sub hv 1
  have hSumVector : V univ = (2 * (m : ℝ)) • (z : Plane) := by
    change (∑ j, U j) univ = _
    simp only [sum_apply, hLabel, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm]
  let zV : lattice basis := m • ((2 : ℕ) • z)
  have hzV : V univ = (zV : Plane) := by
    change V univ = (lattice basis).subtype (m • ((2 : ℕ) • z))
    rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ m, ← Nat.cast_smul_eq_nsmul ℝ 2,
      smul_smul, mul_comm]
    exact hSumVector
  have hZPlus : (V + T) univ = ((zV + zT : lattice basis) : Plane) := by
    rw [add_apply, hzV, hzT, Submodule.coe_add]
  have hZMinus : (V - T) univ = ((zV - zT : lattice basis) : Plane) := by
    rw [sub_apply, hzV, hzT, Submodule.coe_sub]
  have hPlus := scaledHomology_mem_torusDensity_associatedPolygon f W hW hS hCarrier P hP
    (V + T) (hRel.add hv) _ hZPlus hm hDomPlus
  have hMinus := scaledHomology_mem_torusDensity_associatedPolygon f W hW hS hCarrier P hP
    (V - T) hRelMinus _ hZMinus hm hDomMinus
  let L : VectorMeasure (Torus basis) Plane →+ Plane :=
    { toFun := fun V => V univ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact homology_eq_zero_of_same_extreme_halfLabel_perturbations L P.carrier hz hm U T hLabel hPlus hMinus

/-- Representatives of a common extreme half-label have an inessential
orientation-disagreement set inside the reference carrier. -/
theorem exists_measuredArcInessential_orientationDisagreementSet
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hCarrier : W.variation = (μH[1] : Measure (Torus basis)).restrict S)
    (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) f)
        (W.variation.real univ) ∧ U univ = (2 : ℝ) • (z : Plane))
    (z : lattice basis) (hz : (z : Plane) ∈ P.carrier.extremePoints ℝ)
    {m : ℕ} (hm : 0 < m) (U : Fin m → VectorMeasure (Torus basis) Plane)
    (hU : ∀ j, IsTorusDensityRepresentative (U j) (IndicatorFilling.project (latticeArea basis) f)
      (W.variation.real univ)) (hLabel : ∀ j, U j univ = (2 : ℝ) • (z : Plane)) :
    ∃ (g : Torus basis → Plane) (s : Fin m → Torus basis → ℝ),
      Measurable g ∧ (∀ q, ‖g q‖ = 1) ∧ (∀ j, Measurable (s j)) ∧
      (∀ j q, s j q = 1 ∨ s j q = -1) ∧
      (∀ j, W.variation.withDensityᵥ (fun q => s j q • g q) = U j) ∧
      MeasuredArcInessential (orientationDisagreementSet s ∩ S) := by
  obtain ⟨g, hg, hgI, hgD, hgN⟩ := exists_torusVectorMeasure_unitDensity W
  have hSign (j : Fin m) : ∃ s : Torus basis → ℝ, Measurable s ∧ (∀ q, s q = 1 ∨ s q = -1) ∧
      W.variation.withDensityᵥ (fun q => s q • g q) = U j := by
    let _ := (hU j).finiteVariation
    exact exists_signed_torusDensityRepresentative (U j) W z (hLabel j) f (hU j).parity hW (hU j).mass
      g hg hgI hgD (Filter.Eventually.of_forall hgN)
  choose s hsM hsN hsD using hSign
  refine ⟨g, s, hg, hgN, hsM, hsN, hsD, ?_⟩
  let D := orientationDisagreementSet s
  have hD : MeasurableSet D := measurableSet_orientationDisagreementSet hsM
  apply measuredArcInessential_of_simpleLoops (hD.inter hS)
  intro x a γ hx K hγ _ hDom
  let T := torusPathVectorMeasure x γ hx
  have hBound : T.variation ≤ W.variation.restrict D := by
    rw [hCarrier, Measure.restrict_restrict hD]
    exact hDom
  let : IsFiniteMeasure T.variation := isFiniteMeasure_of_le _ (hBound.trans Measure.restrict_le_self)
  obtain ⟨zT, hzT, v, hv⟩ := exists_latticeLabel_and_relativeDensity_of_torusPath x γ hx hγ
  obtain ⟨c, hcM, hcN, hcOff, hcT⟩ :=
    exists_supported_signed_density_of_dominated_torusDensity f W hW hg hgI hgD hgN T hv zT hzT hD hBound
  have hPlus := variation_sum_density_add_perturbation_le U s hsM hsN g hg.aestronglyMeasurable hgN hsD c hcM hcOff hcN
  have hMinus := variation_sum_density_sub_perturbation_le U s hsM hsN g hg.aestronglyMeasurable hgN hsD c hcM hcOff hcN
  rw [hcT] at hPlus hMinus
  exact totalVector_eq_zero_of_dominated_torusDensity_extreme_perturbations
    f W hW hS hCarrier P hP z hz hm U hU hLabel T hv zT hzT hPlus hMinus

/-- A half-difference of two representatives has variation carried by
their family's orientation-disagreement set. -/
theorem halfDifference_variation_le_restrict_orientationDisagreement {m : ℕ}
    {μ : Measure (Torus basis)} {g : Torus basis → Plane} {s : Fin m → Torus basis → ℝ}
    (hsM : ∀ i, Measurable (s i)) (hI : ∀ i, Integrable (fun q => s i q • g q) μ)
    (U : Fin m → VectorMeasure (Torus basis) Plane)
    (hU : ∀ i, μ.withDensityᵥ (fun q => s i q • g q) = U i)
    (i j : Fin m) (hBound : ((1 / 2 : ℝ) • (U i - U j)).variation ≤ μ) :
    ((1 / 2 : ℝ) • (U i - U j)).variation ≤ μ.restrict (orientationDisagreementSet s) := by
  let D := orientationDisagreementSet s
  have hD : MeasurableSet D := measurableSet_orientationDisagreementSet hsM
  let V := (1 / 2 : ℝ) • (U i - U j)
  have hEq : (U i).restrict Dᶜ = (U j).restrict Dᶜ := by
    calc
      (U i).restrict Dᶜ = (μ.restrict Dᶜ).withDensityᵥ (fun q => s i q • g q) := by
        rw [← hU i, restrict_withDensityVector (hI i) hD.compl]
      _ = (μ.restrict Dᶜ).withDensityᵥ (fun q => s j q • g q) := by
        apply WithDensityᵥEq.congr_ae
        filter_upwards [ae_restrict_mem (μ := μ) hD.compl] with q hq
        have he : s i q = s j q := by
          by_contra h
          exact hq ⟨i, j, h⟩
        exact congrArg (fun r : ℝ => r • g q) he
      _ = (U j).restrict Dᶜ := by rw [← hU j, restrict_withDensityVector (hI j) hD.compl]
  have hZero : V.restrict Dᶜ = 0 := by
    change ((1 / 2 : ℝ) • (U i - U j)).restrict Dᶜ = 0
    rw [VectorMeasure.restrict_smul, VectorMeasure.restrict_sub, hEq, sub_self, smul_zero]
  have hVarZero : V.variation.restrict Dᶜ = 0 := by
    rw [← VectorMeasure.variation_restrict hD.compl, hZero, VectorMeasure.variation_zero]
  calc
    V.variation = V.variation.restrict D + V.variation.restrict Dᶜ :=
      (Measure.restrict_add_restrict_compl hD).symm
    _ = V.variation.restrict D := by rw [hVarZero, add_zero]
    _ ≤ μ.restrict D := Measure.restrict_mono Subset.rfl hBound

end MinMax.FlatTorus
