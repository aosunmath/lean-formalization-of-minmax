import MinMax.FlatTorus.TorusDensityFlatCompactness
import MinMax.FlatTorus.TorusEvenWindingParity
import MinMax.FlatTorus.TorusVectorMeasureCompactness

/-!
# Compactness of even-label density representatives

Weak compactness and the discreteness of the half-labels give a constant
label on a subsequence. Subtracting its reference measure bounds the
variation of the relative densities. Their even normalization then
gives both small integer fillings and convergence of the parity classes.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem halfLabel_mem_lattice {p : Plane} {z : lattice basis} (hz : p = (2 : ℝ) • (z : Plane)) :
    (1 / 2 : ℝ) • p ∈ lattice basis := by
  rw [hz, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  exact z.property

private theorem two_smul_halfLabel (p : Plane) : (2 : ℝ) • ((1 / 2 : ℝ) • p) = p := by
  rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]

/-- A convergent sequence of even lattice labels eventually equals its limit,
which is again even. -/
theorem eventually_evenLabel_eq_of_tendsto {a : ℕ → Plane} {v : Plane}
    (hEven : ∀ n, ∃ z : lattice basis, a n = (2 : ℝ) • (z : Plane))
    (h : Tendsto a atTop (𝓝 v)) :
    (∃ z : lattice basis, v = (2 : ℝ) • (z : Plane)) ∧ ∀ᶠ n in atTop, a n = v := by
  have hHalf := ((continuous_const_smul (1 / 2 : ℝ) : Continuous (fun p : Plane =>
    (1 / 2 : ℝ) • p)).tendsto _).comp h
  have hLat (n : ℕ) : (1 / 2 : ℝ) • a n ∈ lattice basis := by
    obtain ⟨_, hz⟩ := hEven n
    exact halfLabel_mem_lattice hz
  have hClosed : IsClosed ((lattice basis).toAddSubgroup : Set Plane) :=
    (lattice basis).toAddSubgroup.isClosed_of_discreteTopology
  have hv : (1 / 2 : ℝ) • v ∈ lattice basis :=
    hClosed.mem_of_tendsto hHalf (Eventually.of_forall hLat)
  refine ⟨⟨⟨_, hv⟩, (two_smul_halfLabel _).symm⟩, ?_⟩
  filter_upwards [eventually_eq_of_tendsto_lattice hLat hv hHalf] with n hn
  simpa only [two_smul_halfLabel] using congrArg ((2 : ℝ) • ·) hn

private theorem ae_integer_probabilityAreaDensity {v : Lp ℝ 1 (latticeProbability basis)}
    (hv : ∀ᵐ q ∂latticeProbability basis, ∃ m : ℤ, v q = m) :
    ∀ᵐ q ∂latticeArea basis, ∃ m : ℤ, probabilityAreaDensity v q = m := by
  rw [← ae_latticeArea_eq_probability] at hv
  filter_upwards [coeFn_probabilityAreaDensity v, hv] with q hq hInt
  exact hq.symm ▸ hInt

set_option maxHeartbeats 1400000 in
/-- A bounded sequence of even-label parity representatives has a subsequence
converging to a representative of the limiting parity class. The label is
constant on the subsequence, and the differences have integer fillings of
vanishing mass. No loop representation is assumed. -/
theorem exists_subseq_evenLabelDensity_flatFillings
    (U : ℕ → VectorMeasure (Torus basis) Plane) [∀ n, IsFiniteMeasure (U n).variation]
    (σ : ℕ → IndicatorFilling.ComplementQuotient (latticeArea basis))
    (hσ : ∀ n, HasTorusDensityParity (U n) (σ n))
    (hEven : ∀ n, ∃ z : lattice basis, U n univ = (2 : ℝ) • (z : Plane))
    {B : ℝ} (hB : 0 ≤ B) (hMass : ∀ n, (U n).variation.real univ ≤ B) :
    ∃ (V : VectorMeasure (Torus basis) Plane) (k : ℕ → ℕ)
      (z : lattice basis) (τ : IndicatorFilling.ComplementQuotient (latticeArea basis))
      (w : ℕ → Lp ℝ 1 (latticeArea basis)),
      IsFiniteMeasure V.variation ∧ StrictMono k ∧ V.variation.real univ ≤ B ∧
      V univ = (2 : ℝ) • (z : Plane) ∧ (∀ n, U (k n) univ = V univ) ∧
      (∀ ω : ContinuousOneForm basis, Tendsto (fun n => vectorMeasureOneFormEval (U (k n)) ω)
        atTop (𝓝 (vectorMeasureOneFormEval V ω))) ∧
      HasTorusDensityParity V τ ∧ Tendsto (σ ∘ k) atTop (𝓝 τ) ∧
      (∀ n, ∀ᵐ q ∂latticeArea basis, ∃ m : ℤ, w n q = m) ∧ Tendsto w atTop (𝓝 0) ∧
      ∀ n (ω : SmoothTorusOneForm basis),
        areaDensityBoundary ω.val ω.property (w n) =
          vectorMeasureOneFormEval (U (k n)) ω.val - vectorMeasureOneFormEval V ω.val := by
  obtain ⟨V, k, hV, hk, hVM, hWeak⟩ := exists_subseq_torusVectorMeasure_weak U hMass
  let := hV
  have hTotal := tendsto_torusVectorMeasure_total_of_weak (U := fun n => U (k n)) (V := V) (fun ω _ => hWeak ω)
  obtain ⟨⟨z, hLabelV⟩, hEventually⟩ := eventually_evenLabel_eq_of_tendsto (fun n => hEven (k n)) hTotal
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEventually
  let s (n : ℕ) := n + N
  let ℓ := k ∘ s
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_right h N
  have hℓ : StrictMono ℓ := hk.comp hs
  have hLabel (n : ℕ) : U (ℓ n) univ = V univ := hN (s n) (Nat.le_add_left _ _)
  obtain ⟨R, hR, hRef⟩ := exists_vectorMeasure_latticeReference_of_even z
  let := hR
  choose u hu hClass using fun n => hσ (ℓ n)
  let p (n : ℕ) := areaProbabilityDensity basis (u n)
  let A := |signedLatticeArea basis|
  have hA : 0 < A := abs_pos.mpr (signedLatticeArea_ne_zero basis)
  have hInt (n : ℕ) : ∀ᵐ q ∂latticeProbability basis, ∃ m : ℤ, p n q = m := by
    filter_upwards [coeFn_areaProbabilityDensity (u n),
      (hu n).1.filter_mono (ae_latticeArea_eq_probability basis).ge] with q hq hm
    exact hq.symm ▸ hm
  have hTrace (n : ℕ) (ω : SmoothTorusOneForm basis) :
      densityBoundaryTrace basis (p n) ω =
        (vectorMeasureOneFormEval (U (ℓ n)) ω.val - vectorMeasureOneFormEval R ω.val) / A := by
    apply (eq_div_iff hA.ne').mpr
    rw [mul_comm, ← areaDensityBoundary_eq_normalized (u n) ω, (hu n).2, hLabel n, hLabelV, hRef]
  let M := B + R.variation.real univ
  have hM : 0 ≤ M / A := div_nonneg (add_nonneg hB measureReal_nonneg) hA.le
  have hVar (n : ℕ) : TorusVariationBound (p n) (M / A) := by
    apply torusVariationBound_of_densityBoundaryTrace hM
    intro ω
    rw [hTrace, norm_div, Real.norm_of_nonneg hA.le]
    apply (div_le_iff₀ hA).mpr
    have hEval (W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure W.variation] :
        ‖vectorMeasureOneFormEval W ω.val‖ ≤ ‖ω.val‖ * W.variation.real univ := by
      rw [Real.norm_eq_abs]
      exact abs_vectorMeasureOneFormEval_le W ω.val.continuous.measurable ω.val.norm_coe_le_norm
    calc
      _ ≤ ‖vectorMeasureOneFormEval (U (ℓ n)) ω.val‖ + ‖vectorMeasureOneFormEval R ω.val‖ := norm_sub_le _ _
      _ ≤ ‖ω.val‖ * B + ‖ω.val‖ * R.variation.real univ := add_le_add
        ((hEval _).trans (mul_le_mul_of_nonneg_left (hMass (ℓ n)) (norm_nonneg ω.val))) (hEval _)
      _ = _ := by
        rw [← mul_add, mul_right_comm (M / A), div_mul_cancel₀ _ hA.ne']
        exact mul_comm _ _
  let b (ω : SmoothTorusOneForm basis) :=
    (vectorMeasureOneFormEval V ω.val - vectorMeasureOneFormEval R ω.val) / A
  have hTraceWeak (ω : SmoothTorusOneForm basis) :
      Tendsto (fun n => densityBoundaryTrace basis (p n) ω) atTop (𝓝 (b ω)) := by
    simp_rw [hTrace]
    exact (((hWeak ω.val).comp hs.tendsto_atTop).sub_const _).div_const A
  obtain ⟨v, w, j, hj, hv, hb, hw, hwSmall, hwTrace, hParity⟩ :=
    exists_subseq_integralDensity_flatFillings_of_trace p b hM hVar hInt hTraceWeak
  let f := probabilityAreaDensity v
  have hf : HasTorusRelativeDensity V f := by
    refine ⟨ae_integer_probabilityAreaDensity hv, fun ω hω => ?_⟩
    let o : SmoothTorusOneForm basis := ⟨ω, hω⟩
    show areaDensityBoundary o.val o.property f = _
    rw [areaDensityBoundary_eq_normalized f o, areaProbabilityDensity_probabilityAreaDensity, hb,
      hLabelV, ← hRef]
    change A * ((_ - _) / A) = _
    rw [mul_comm A, div_mul_cancel₀ _ hA.ne']
  let g := densityParityFilling f hf.1
  let τ := IndicatorFilling.project (latticeArea basis) g
  let W := probabilityAreaDensity ∘ w
  have hCont := (lipschitzWith_probabilityAreaDensity basis).continuous
  refine ⟨V, ℓ ∘ j, z, τ, W, hV, hℓ.comp hj, hVM, hLabelV, fun n => hLabel (j n), ?_,
    ⟨f, hf, rfl⟩, ?_, fun n => ae_integer_probabilityAreaDensity (hw n), ?_, ?_⟩
  · exact fun ω => ((hWeak ω).comp hs.tendsto_atTop).comp hj.tendsto_atTop
  · let a (n : ℕ) := densityParityFilling (u (j n)) (hu (j n)).1
    have hAeq (n : ℕ) : probabilityAreaDensity (densityParity (p (j n))) = (a n).val := by
      rw [← areaProbabilityDensity_densityParity, probabilityAreaDensity_areaProbabilityDensity]
      rfl
    have hGeq : probabilityAreaDensity (densityParity v) = g.val := by
      rw [show v = areaProbabilityDensity basis f from (areaProbabilityDensity_probabilityAreaDensity v).symm]
      rw [← areaProbabilityDensity_densityParity, probabilityAreaDensity_areaProbabilityDensity]
      rfl
    have hT := (hCont.tendsto (densityParity v)).comp hParity
    change Tendsto (fun n => probabilityAreaDensity (densityParity (p (j n)))) atTop
      (𝓝 (probabilityAreaDensity (densityParity v))) at hT
    simp_rw [hAeq, hGeq] at hT
    have hC : Continuous (IndicatorFilling.project (latticeArea basis)) :=
      isQuotientMap_quotient_mk'.continuous
    have h := (hC.tendsto g).comp (tendsto_subtype_rng.mpr hT : Tendsto a atTop (𝓝 g))
    change Tendsto (fun n => IndicatorFilling.project (latticeArea basis) (a n)) atTop (𝓝 τ) at h
    change Tendsto (fun n => σ (ℓ (j n))) atTop (𝓝 τ)
    simpa only [a, hClass] using h
  · simpa only [W, probabilityAreaDensity_zero] using (hCont.tendsto 0).comp hwSmall
  · intro n ω
    rw [areaDensityBoundary_eq_normalized, show areaProbabilityDensity basis (W n) = w n from
      areaProbabilityDensity_probabilityAreaDensity _, hwTrace, hTrace]
    change A * ((_ - _) / A - (_ - _) / A) =
      vectorMeasureOneFormEval (U (ℓ (j n))) ω.val - vectorMeasureOneFormEval V ω.val
    rw [← sub_div, mul_comm A, div_mul_cancel₀ _ hA.ne']
    ring

end MinMax.FlatTorus
