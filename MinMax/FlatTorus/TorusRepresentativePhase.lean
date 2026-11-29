import MinMax.FlatTorus.TorusEvenDensityCompactness
import MinMax.FlatTorus.TorusParityAreaCocycle

/-!
# The half-area phase of a representative and a chosen filling

A constant integer shift prescribes either parity filling without changing
the boundary. The normalized boundary trace and the chosen filling then
give the continuous half-area phase.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Prescribing a lift of the parity class can be achieved by shifting
an integral relative density by a constant integer. -/
theorem exists_hasTorusRelativeDensity_of_chosenFilling
    {U : VectorMeasure (Torus basis) Plane} (f : IndicatorFilling (latticeArea basis))
    (hσ : HasTorusDensityParity U (IndicatorFilling.project (latticeArea basis) f)) :
    ∃ u : Lp ℝ 1 (latticeArea basis), HasTorusRelativeDensity U u ∧ densityParity u = f.val := by
  obtain ⟨u, hu, hClass⟩ := hσ
  rcases (IndicatorFilling.project_eq_iff (latticeArea basis)).mp hClass with h | h
  · exact ⟨u, hu, congrArg Subtype.val h⟩
  · let one := Lp.const 1 (latticeArea basis) (1 : ℝ)
    let w := u - one
    have hPoint : ∀ᵐ x ∂latticeArea basis, w x = u x - 1 := by
      filter_upwards [Lp.coeFn_sub u one, Lp.coeFn_const (p := 1) (μ := latticeArea basis) (1 : ℝ)]
        with x hx hOne
      change one x = 1 at hOne
      rw [show w x = (⇑u - ⇑one) x from hx, Pi.sub_apply, hOne]
    have hw : HasTorusRelativeDensity U w := by
      constructor
      · filter_upwards [hu.1, hPoint] with x ⟨k, hk⟩ hx
        exact ⟨k - 1, by rw [hx, hk, Int.cast_sub, Int.cast_one]⟩
      · intro ω hω
        change areaDensityBoundary ω hω (u - one) = _
        rw [map_sub, hu.2 ω hω]
        have hOne : areaDensityBoundary ω hω one = 0 := by
          rw [areaDensityBoundary_apply]
          calc
            _ = ∫ x, exteriorDerivativeCoefficient ω x ∂latticeArea basis := integral_congr_ae (by
              filter_upwards [Lp.coeFn_const (p := 1) (μ := latticeArea basis) (1 : ℝ)] with x hx
              change one x = 1 at hx
              rw [hx, one_mul])
            _ = 0 := integral_exteriorDerivativeCoefficient_eq_zero ω hω
        rw [hOne, sub_zero]
    refine ⟨w, hw, ?_⟩
    have he : densityParity u = one - f.val := congrArg Subtype.val h
    apply Lp.ext
    filter_upwards [hu.1, hPoint, coeFn_densityParity u, coeFn_densityParity w, Lp.coeFn_sub one f.val,
      Lp.coeFn_const (p := 1) (μ := latticeArea basis) (1 : ℝ)] with x ⟨k, hk⟩ hx hp hwp hf hOne
    have hBase : densityParity u x = 1 - f.val x := by
      rw [he, hf, Pi.sub_apply]
      exact congrArg (fun a : ℝ => a - f.val x) hOne
    have hMod : (k - 1) % 2 = 1 - k % 2 := by omega
    have hParity : densityParity w x = 1 - densityParity u x := by
      rw [hwp, hp, hx, hk, ← Int.cast_one, ← Int.cast_sub, densityParityValue_intCast,
        densityParityValue_intCast, hMod, Int.cast_sub, Int.cast_one]
    linarith

set_option maxHeartbeats 800000 in
/-- A weakly continuous, uniformly mass-bounded family of fixed-label
representatives has a continuous phase for every continuous filling lift. -/
theorem exists_continuous_torusRepresentativeHalfAreaPhase
    {X : Type*} [TopologicalSpace X]
    (f : C(X, IndicatorFilling (latticeArea basis)))
    (U : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (U x).variation]
    (z : lattice basis) (hLabel : ∀ x, U x univ = (2 : ℝ) • (z : Plane))
    (hClass : ∀ x, HasTorusDensityParity (U x) (IndicatorFilling.project (latticeArea basis) (f x)))
    {B : ℝ} (hB : 0 ≤ B) (hMass : ∀ x, (U x).variation.real univ ≤ B)
    (hEval : ∀ ω : SmoothTorusOneForm basis, Continuous fun x => vectorMeasureOneFormEval (U x) ω.val) :
    ∃ θ : C(X, Circle), ∀ (x : X) (u : Lp ℝ 1 (latticeArea basis)), HasTorusRelativeDensity (U x) u →
      densityParity u = (f x).val → θ x = torusAreaHalfPhase u := by
  obtain ⟨R, hR, hRef⟩ := exists_vectorMeasure_latticeReference_of_even z
  let _ := hR
  let A := |signedLatticeArea basis|
  have hA : 0 < A := abs_pos.mpr (signedLatticeArea_ne_zero basis)
  let M := (B + R.variation.real univ) / A
  have hM : 0 ≤ M := div_nonneg (add_nonneg hB measureReal_nonneg) hA.le
  let N := areaProbabilityDensity basis
  let t (x : X) (ω : SmoothTorusOneForm basis) :=
    (vectorMeasureOneFormEval (U x) ω.val - vectorMeasureOneFormEval R ω.val) / A
  let a (x : X) := (t x, N (f x).val)
  have ha : Continuous a := (continuous_pi fun ω => ((hEval ω).sub continuous_const).div_const A).prodMk
    ((continuous_areaProbabilityDensity basis).comp (continuous_subtype_val.comp f.continuous))
  obtain ⟨ψ, hψ⟩ := exists_continuous_densityHalfAreaPhase (basis := basis) M hM
  have hCalculate (x : X) (u : Lp ℝ 1 (latticeArea basis)) (hu : HasTorusRelativeDensity (U x) u)
      (hp : densityParity u = (f x).val) :
      ∃ hm : a x ∈ range (densityAreaData basis M), ψ ⟨a x, hm⟩ = torusAreaHalfPhase u := by
    have hT (ω : SmoothTorusOneForm basis) : densityBoundaryTrace basis (N u) ω = t x ω := by
      apply (eq_div_iff hA.ne').mpr
      rw [mul_comm, ← areaDensityBoundary_eq_normalized u ω, hu.2 ω.val ω.property, hLabel x]
      rw [hRef]
    have hP : densityParity (N u) = N (f x).val := by rw [← areaProbabilityDensity_densityParity, hp]
    have hI : ∀ᵐ q ∂latticeProbability basis, ∃ k : ℤ, N u q = k := by
      filter_upwards [coeFn_areaProbabilityDensity u, hu.1.filter_mono (ae_latticeArea_eq_probability basis).ge]
        with q hq ⟨k, hk⟩
      exact ⟨k, hq.trans hk⟩
    have hV : TorusVariationBound (N u) M := by
      apply torusVariationBound_of_densityBoundaryTrace hM
      intro ω
      rw [hT, show t x ω = _ from rfl, norm_div, Real.norm_of_nonneg hA.le]
      apply (div_le_iff₀ hA).mpr
      have hBound (T : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure T.variation] :
          ‖vectorMeasureOneFormEval T ω.val‖ ≤ ‖ω.val‖ * T.variation.real univ := by
        rw [Real.norm_eq_abs]
        exact abs_vectorMeasureOneFormEval_le T ω.val.continuous.measurable ω.val.norm_coe_le_norm
      calc
        _ ≤ ‖vectorMeasureOneFormEval (U x) ω.val‖ + ‖vectorMeasureOneFormEval R ω.val‖ := norm_sub_le _ _
        _ ≤ ‖ω.val‖ * B + ‖ω.val‖ * R.variation.real univ :=
          add_le_add ((hBound _).trans (mul_le_mul_of_nonneg_left (hMass x) (norm_nonneg ω.val))) (hBound _)
        _ = _ := by dsimp [M]; field_simp
    obtain ⟨hm, he⟩ := hψ (N u) hI hV
    have hData : (densityBoundaryTrace basis (N u), densityParity (N u)) = a x :=
      Prod.ext (funext hT) hP
    refine ⟨hData ▸ hm, ?_⟩
    exact (congrArg ψ (Subtype.ext hData.symm)).trans he
  have hMem (x : X) : a x ∈ range (densityAreaData basis M) := by
    obtain ⟨u, hu, hp⟩ := exists_hasTorusRelativeDensity_of_chosenFilling (f x) (hClass x)
    exact (hCalculate x u hu hp).choose
  let d : C(X, range (densityAreaData basis M)) := ⟨fun x => ⟨a x, hMem x⟩, ha.subtype_mk hMem⟩
  exact ⟨ψ.comp d, fun x u hu hp => (hCalculate x u hu hp).choose_spec⟩

/-- Complementary fillings of the same representative have opposite
half-area phases. -/
theorem torusAreaHalfPhase_eq_neg_of_complementary_fillings
    {U : VectorMeasure (Torus basis) Plane} {u v : Lp ℝ 1 (latticeArea basis)}
    (hu : HasTorusRelativeDensity U u) (hv : HasTorusRelativeDensity U v)
    (f : IndicatorFilling (latticeArea basis)) (hpu : densityParity u = f.val)
    (hpv : densityParity v = (IndicatorFilling.complement (latticeArea basis) f).val) :
    torusAreaHalfPhase v = -torusAreaHalfPhase u := by
  let N := areaProbabilityDensity basis
  have hI {w : Lp ℝ 1 (latticeArea basis)} (hw : HasTorusRelativeDensity U w) :
      ∀ᵐ q ∂latticeProbability basis, ∃ k : ℤ, N w q = k := by
    filter_upwards [coeFn_areaProbabilityDensity w, hw.1.filter_mono (ae_latticeArea_eq_probability basis).ge]
      with q hq ⟨k, hk⟩
    exact ⟨k, hq.trans hk⟩
  have hT : densityBoundaryTrace basis (N v) = densityBoundaryTrace basis (N u) := by
    funext ω
    apply mul_left_cancel₀ (abs_ne_zero.mpr (signedLatticeArea_ne_zero basis))
    rw [← areaDensityBoundary_eq_normalized v ω, ← areaDensityBoundary_eq_normalized u ω,
      hv.2 ω.val ω.property, hu.2 ω.val ω.property]
  have hParity : ∀ᵐ q ∂latticeArea basis, densityParity v q = 1 - densityParity u q := by
    rw [hpv, hpu]
    let one := Lp.const 1 (latticeArea basis) (1 : ℝ)
    change ∀ᵐ q ∂latticeArea basis, (one - f.val) q = 1 - f.val q
    filter_upwards [Lp.coeFn_sub one f.val, Lp.coeFn_const (p := 1) (μ := latticeArea basis) (1 : ℝ)]
      with q hq hOne
    change one q = 1 at hOne
    rw [hq, Pi.sub_apply, hOne]
  rw [ae_latticeArea_eq_probability] at hParity
  have hNormedParity : ∀ᵐ q ∂latticeProbability basis, densityParity (N v) q = 1 - densityParity (N u) q := by
    rw [← areaProbabilityDensity_densityParity, ← areaProbabilityDensity_densityParity]
    filter_upwards [coeFn_areaProbabilityDensity (densityParity v), coeFn_areaProbabilityDensity (densityParity u),
      hParity] with q hqv hqu hq
    exact hqv.trans (hq.trans (congrArg (fun r : ℝ => 1 - r) hqu.symm))
  exact densityHalfAreaPhase_eq_neg_of_same_boundary_and_complementary_parity (hI hv) (hI hu) hT hNormedParity

end MinMax.FlatTorus
