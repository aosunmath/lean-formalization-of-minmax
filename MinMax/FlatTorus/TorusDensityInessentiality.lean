import MinMax.FlatTorus.TorusDensityRelaxation
import MinMax.FlatTorus.TorusIndicatorLoopDecomposition
import MinMax.FlatTorus.TorusArcCycleDensity
import MinMax.FlatTorus.MeasuredArcInessential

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
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hScale : (2 * (m : ℝ))⁻¹ • V univ = (z : Plane) := by
    rw [hSumVector, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hm'), one_smul]
  rw [add_apply, smul_add, hScale] at hPlus
  rw [sub_apply, smul_sub, hScale] at hMinus
  exact homology_eq_zero_of_extreme_perturbations P.carrier hz hm hPlus hMinus

end MinMax.FlatTorus
