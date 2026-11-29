import MinMax.FlatTorus.TorusLoopFamilyReference
import MinMax.VolumeSpectrum.IntegralDensityParity

/-!
# The mod-two class of torus density boundaries

For a represented torus cycle, subtract the linear reference of its
lattice label before taking the parity of an integer density. The
result is well-defined up to complement.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology

variable {basis : LatticeBasis}

/-- The parity of an integer torus density as an indicator filling. -/
noncomputable def densityParityFilling (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) : IndicatorFilling (latticeArea basis) :=
  ⟨densityParity u, ae_densityParity_eq_zero_or_one u hu⟩

private theorem integral_sub_sub_two_eq_areaDensityBoundary (u v w : Lp ℝ 1 (latticeArea basis))
    (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
    (∫ q, (u q - v q - 2 * w q) * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
      areaDensityBoundary ω hω u - areaDensityBoundary ω hω v - 2 * areaDensityBoundary ω hω w := by
  have hEq : (fun q => (u q - v q - 2 * w q) * exteriorDerivativeCoefficient ω q)
      =ᵐ[latticeArea basis] fun q => (u - v - (2 : ℝ) • w) q * exteriorDerivativeCoefficient ω q := by
    filter_upwards [Lp.coeFn_sub u v, Lp.coeFn_sub (u - v) ((2 : ℝ) • w), Lp.coeFn_smul (2 : ℝ) w]
      with q huv hsub hw
    rw [hsub, Pi.sub_apply, huv, Pi.sub_apply, hw, Pi.smul_apply, smul_eq_mul]
  rw [integral_congr_ae hEq, ← areaDensityBoundary_apply ω hω (u - v - (2 : ℝ) • w), map_sub, map_sub,
    map_smul, smul_eq_mul]

/-- Two indicator fillings define the same class exactly when their
boundary difference is twice the boundary of an integer density. -/
theorem indicatorFilling_project_eq_iff_even_areaDensityBoundary
    (u v : IndicatorFilling (latticeArea basis)) :
    IndicatorFilling.project (latticeArea basis) u = IndicatorFilling.project (latticeArea basis) v ↔
      ∃ w : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, w q = k) ∧
        ∀ ω : ContinuousOneForm basis, ∀ hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)),
          areaDensityBoundary ω hω u.val - areaDensityBoundary ω hω v.val = 2 * areaDensityBoundary ω hω w := by
  rw [indicatorFilling_project_eq_iff_even_distributional_boundary]
  constructor
  · rintro ⟨w, hw, hwi, hb⟩
    let hp := (memLp_one_iff_integrable).mpr hw
    let W := hp.toLp w
    have ha : (⇑W : Torus basis → ℝ) =ᵐ[latticeArea basis] w := hp.coeFn_toLp
    refine ⟨W, ?_, fun ω hω => ?_⟩
    · filter_upwards [ha, hwi] with q hq hInt
      exact hq ▸ hInt
    · apply sub_eq_zero.mp
      rw [← integral_sub_sub_two_eq_areaDensityBoundary u.val v.val W ω hω]
      rw [integral_congr_ae (ha.mono fun q hq => by rw [hq]), hb ω hω]
  · rintro ⟨w, hwi, hb⟩
    refine ⟨w, L1.integrable_coeFn w, hwi, fun ω hω => ?_⟩
    rw [integral_sub_sub_two_eq_areaDensityBoundary u.val v.val w ω hω, hb ω hω, sub_self]

private theorem ae_integerDensity_sub {u v : Lp ℝ 1 (latticeArea basis)}
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (hv : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, v q = k) :
    ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, (u - v) q = k := by
  filter_upwards [hu, hv, Lp.coeFn_sub u v] with q ⟨i, hi⟩ ⟨j, hj⟩ hq
  exact ⟨i - j, by rw [hq, Pi.sub_apply, hi, hj, Int.cast_sub]⟩

/-- Taking parity identifies precisely the integer densities whose
boundary difference is twice an integer boundary. -/
theorem densityParityFilling_project_eq_iff_even_areaDensityBoundary
    (u v : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (hv : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, v q = k) :
    IndicatorFilling.project (latticeArea basis) (densityParityFilling u hu) =
      IndicatorFilling.project (latticeArea basis) (densityParityFilling v hv) ↔
        ∃ w : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, w q = k) ∧
          ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
            areaDensityBoundary ω hω u - areaDensityBoundary ω hω v = 2 * areaDensityBoundary ω hω w := by
  obtain ⟨a, ha, haEq⟩ := exists_integralDensity_parity_decomposition u hu
  obtain ⟨b, hb, hbEq⟩ := exists_integralDensity_parity_decomposition v hv
  rw [indicatorFilling_project_eq_iff_even_areaDensityBoundary]
  change (∃ w : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, w q = k) ∧
    ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
      areaDensityBoundary ω hω (densityParity u) - areaDensityBoundary ω hω (densityParity v) =
        2 * areaDensityBoundary ω hω w) ↔ _
  constructor
  · rintro ⟨w, hw, hEq⟩
    refine ⟨w - (b - a), ae_integerDensity_sub hw (ae_integerDensity_sub hb ha), fun ω hω => ?_⟩
    have h := hEq ω hω
    nth_rewrite 1 [haEq, hbEq]
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    linarith
  · rintro ⟨w, hw, hEq⟩
    refine ⟨w - (a - b), ae_integerDensity_sub hw (ae_integerDensity_sub ha hb), fun ω hω => ?_⟩
    have h := hEq ω hω
    nth_rewrite 1 [haEq, hbEq] at h
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at h ⊢
    linarith

/-- An integer density fills a torus measure relative to the linear
reference of its total vector. -/
def HasTorusRelativeDensity (U : VectorMeasure (Torus basis) Plane) (u : Lp ℝ 1 (latticeArea basis)) : Prop :=
  (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) ∧
    ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
      areaDensityBoundary ω hω u = vectorMeasureOneFormEval U ω - latticeReferenceEval (U univ) ω

/-- The unoriented parity class of an integer density relative to the
linear lattice reference. -/
def HasTorusDensityParity (U : VectorMeasure (Torus basis) Plane)
    (σ : IndicatorFilling.ComplementQuotient (latticeArea basis)) : Prop :=
  ∃ (u : Lp ℝ 1 (latticeArea basis)) (h : HasTorusRelativeDensity U u),
    IndicatorFilling.project (latticeArea basis) (densityParityFilling u h.1) = σ

theorem exists_hasTorusRelativeDensity_of_represents {H : Set (Torus basis)}
    {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane} (hD : D.Represents U) :
    ∃ u, HasTorusRelativeDensity U u := exists_integralDensity_loopFamily_sub_latticeReference hD

/-- For a fixed lattice label, equality of density parity classes is
equivalent to an even integer-density boundary difference. -/
theorem hasTorusDensityParity_eq_iff_even_areaDensityBoundary
    {U V : VectorMeasure (Torus basis) Plane} (hLabel : U univ = V univ)
    {σ τ : IndicatorFilling.ComplementQuotient (latticeArea basis)}
    (hσ : HasTorusDensityParity U σ) (hτ : HasTorusDensityParity V τ) :
    σ = τ ↔ ∃ w : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, w q = k) ∧
      ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
        vectorMeasureOneFormEval U ω - vectorMeasureOneFormEval V ω = 2 * areaDensityBoundary ω hω w := by
  obtain ⟨u, hu, rfl⟩ := hσ
  obtain ⟨v, hv, rfl⟩ := hτ
  rw [densityParityFilling_project_eq_iff_even_areaDensityBoundary u v hu.1 hv.1]
  have he (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
      areaDensityBoundary ω hω u - areaDensityBoundary ω hω v =
        vectorMeasureOneFormEval U ω - vectorMeasureOneFormEval V ω := by
    rw [hu.2 ω hω, hv.2 ω hω, hLabel]
    ring
  simp_rw [he]

theorem hasTorusDensityParity_unique {U : VectorMeasure (Torus basis) Plane}
    {σ τ : IndicatorFilling.ComplementQuotient (latticeArea basis)}
    (hσ : HasTorusDensityParity U σ) (hτ : HasTorusDensityParity U τ) : σ = τ := by
  apply (hasTorusDensityParity_eq_iff_even_areaDensityBoundary rfl hσ hτ).mpr
  refine ⟨0, ?_, fun ω hω => by rw [sub_self, map_zero, mul_zero]⟩
  exact (Lp.coeFn_zero ℝ 1 (latticeArea basis)).mono fun _ hq => ⟨0, by rw [hq, Pi.zero_apply, Int.cast_zero]⟩

set_option maxHeartbeats 700000 in
/-- Vanishing integer flat fillings preserve the limiting density parity
class once the lattice label has stabilized. -/
theorem hasTorusDensityParity_of_vanishing_integer_fillings
    (U : ℕ → VectorMeasure (Torus basis) Plane) (V : VectorMeasure (Torus basis) Plane)
    (σ : ℕ → IndicatorFilling.ComplementQuotient (latticeArea basis))
    (τ : IndicatorFilling.ComplementQuotient (latticeArea basis))
    (hσ : ∀ n, HasTorusDensityParity (U n) (σ n)) (hτ : Tendsto σ atTop (𝓝 τ))
    (hLabel : ∀ᶠ n in atTop, U n univ = V univ)
    (w : ℕ → Lp ℝ 1 (latticeArea basis))
    (hw : ∀ n, ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, w n q = k) (hW : Tendsto w atTop (𝓝 0))
    (hBd : ∀ n (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
      areaDensityBoundary ω hω (w n) = vectorMeasureOneFormEval (U n) ω - vectorMeasureOneFormEval V ω) :
    HasTorusDensityParity V τ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hLabel
  let k (n : ℕ) := n + N
  have hk : StrictMono k := fun _ _ h => Nat.add_lt_add_right h N
  have hL (n : ℕ) : U (k n) univ = V univ := hN (k n) (Nat.le_add_left _ _)
  choose u hu hU using hσ
  let v (n : ℕ) := u (k n) - w (k n)
  have hv (n : ℕ) : HasTorusRelativeDensity V (v n) := by
    refine ⟨ae_integerDensity_sub (hu (k n)).1 (hw (k n)), fun ω hω => ?_⟩
    change areaDensityBoundary ω hω (u (k n) - w (k n)) = _
    rw [map_sub, (hu (k n)).2 ω hω, hBd (k n) ω hω, hL n]
    ring
  let a (n : ℕ) := densityParityFilling (u (k n)) (hu (k n)).1
  let b (n : ℕ) := densityParityFilling (v n) (hv n).1
  let μ := latticeArea basis
  have hμ : μ univ ≠ 0 := by
    rw [show μ univ = ENNReal.ofReal |signedLatticeArea basis| from latticeArea_univ basis]
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (signedLatticeArea_ne_zero basis))).ne'
  have hClass (n : ℕ) : IndicatorFilling.project μ (b n) = IndicatorFilling.project μ (b 0) :=
    hasTorusDensityParity_unique ⟨v n, hv n, rfl⟩ ⟨v 0, hv 0, rfl⟩
  have hDist (n : ℕ) : dist (a n) (b n) ≤ ‖w (k n)‖ := by
    change dist (densityParity (u (k n))) (densityParity (u (k n) - w (k n))) ≤ _
    have hp := (lipschitzWith_densityParity (μ := μ)).dist_le_mul (u (k n)) (u (k n) - w (k n))
    have he : u (k n) - (u (k n) - w (k n)) = w (k n) := by abel
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, he] using hp
  have hSmall : Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) hDist (by
      simpa only [norm_zero, Function.comp_apply] using (hW.comp hk.tendsto_atTop).norm)
  have hT := IndicatorFilling.tendsto_project_of_dist_tendsto_zero μ hμ a b (b 0) hClass hSmall
  have hSeq (n : ℕ) : IndicatorFilling.project μ (a n) = σ (k n) := hU (k n)
  simp_rw [hSeq] at hT
  let := IndicatorFilling.t2Space_complementQuotient μ hμ
  exact ⟨v 0, hv 0, tendsto_nhds_unique hT (hτ.comp hk.tendsto_atTop)⟩

end MinMax.FlatTorus
