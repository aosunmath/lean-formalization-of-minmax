import MinMax.FlatTorus.FourierFilling
import MinMax.VolumeSpectrum.IntervalVariation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Directional distributional bounds for Fourier fillings

On each closed lattice line, the directional frequency range bounds the number
of jumps of the negative sublevel indicator. Averaging the closed-line estimates
using translation invariance gives a bound for directional test derivatives on
the torus with flat area.
-/

namespace MinMax.FlatTorus.LatticePolygon

open Filter MeasureTheory Set

variable {basis : LatticeBasis} (P : LatticePolygon basis)

theorem integrable_negativeIndicator_mul {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun x => negativeIndicator f x * g x) μ := by
  rw [negativeIndicator_mul_eq_indicator]
  exact (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
    (measurableSet_lt hf.measurable measurable_const)

private theorem fourierLine_zero_bound (f : P.continuousRealFourierSpace)
    (w : lattice basis) (x : Torus basis)
    (hnonzero : ∃ t, f.val (x + latticeLine basis w t) ≠ 0) :
    {t | f.val (x + latticeLine basis w t) = 0}.Finite ∧
      ({t | f.val (x + latticeLine basis w t) = 0}.ncard : ℝ) ≤
        P.directionalWidth (clockwiseQuarterTurn w) / |signedLatticeArea basis| := by
  obtain ⟨g, hg⟩ := f.property
  have heq (y : Torus basis) : f.val y = 0 ↔ g.val.val y = 0 := by
    rw [← hg, P.toContinuousReal_apply]
    refine ⟨fun h => Complex.ext ?_ ?_, fun h => by rw [h, Complex.zero_re]⟩
    · simpa only [Complex.zero_re] using h
    · simpa only [Complex.zero_im] using (P.mem_realFourierSpace_iff g.val).mp g.property y
  simp_rw [heq]
  obtain ⟨t, ht⟩ := hnonzero
  exact P.latticeLine_zero_bound_directionalWidth g.val.property w x
    ⟨t, fun hz => ht ((heq _).mpr hz)⟩

/-- Closed lattice-line variation is controlled by the rotated support width
divided by the covolume. The identically zero restrictions have zero variation. -/
theorem fourierLine_circleIntegral_le (f : P.continuousRealFourierSpace)
    (w : lattice basis) (x : Torus basis) {ψ δ : UnitAddCircle → ℝ}
    (hδ : Continuous δ)
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ψ (s : UnitAddCircle)) (δ t) t)
    {K : ℝ} (hK : 0 ≤ K) (hψ : ∀ t, |ψ t| ≤ K) :
    |∫ t : UnitAddCircle, negativeIndicator f.val (x + latticeLine basis w t) * δ t| ≤
      (P.directionalWidth (clockwiseQuarterTurn w) / |signedLatticeArea basis|) * K := by
  have hw : 0 ≤ P.directionalWidth (clockwiseQuarterTurn w) / |signedLatticeArea basis| := by
    rw [← P.frequencyRange_eq_directionalWidth]
    exact mul_nonneg (by norm_num) (by exact_mod_cast P.maxFrequency_nonneg w)
  by_cases hnonzero : ∃ t, f.val (x + latticeLine basis w t) ≠ 0
  · obtain ⟨hfinite, hbound⟩ := P.fourierLine_zero_bound f w x hnonzero
    refine (negativeIndicator_circleIntegral_le
      (f.val.continuous.comp (continuous_const.add (continuous_latticeLine basis w)))
      hfinite hnonzero hδ hderiv hK hψ).trans ?_
    exact mul_le_mul_of_nonneg_right hbound hK
  · push Not at hnonzero
    simpa only [negativeIndicator, hnonzero, lt_irrefl, ite_false, zero_mul,
      integral_zero, intervalIntegral.integral_zero, abs_zero] using mul_nonneg hw hK

/-- The same directional bound applies to a test vanishing at the endpoints
of an interval of length at most one in a lifted lattice line. -/
theorem fourierLine_shortIntervalIntegral_le (f : P.continuousRealFourierSpace)
    (w : lattice basis) (x : Torus basis) {ψ ψ' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt ψ (ψ' t) t) (hc : Continuous ψ')
    {K a b : ℝ} (hK : 0 ≤ K) (hab : a < b) (hlen : b ≤ a + 1)
    (hψ : ∀ t ∈ Icc a b, |ψ t| ≤ K) (ha : ψ a = 0) (hb : ψ b = 0) :
    |∫ t in a..b, negativeIndicator f.val (x + latticeLine basis w (t : UnitAddCircle)) * ψ' t| ≤
      (P.directionalWidth (clockwiseQuarterTurn w) / |signedLatticeArea basis|) * K := by
  have hw : 0 ≤ P.directionalWidth (clockwiseQuarterTurn w) / |signedLatticeArea basis| := by
    rw [← P.frequencyRange_eq_directionalWidth]
    exact mul_nonneg (by norm_num) (by exact_mod_cast P.maxFrequency_nonneg w)
  by_cases hnonzero : ∃ t, f.val (x + latticeLine basis w t) ≠ 0
  · obtain ⟨hfinite, hbound⟩ := P.fourierLine_zero_bound f w x hnonzero
    refine (negativeIndicator_shortIntervalIntegral_le
      (f.val.continuous.comp (continuous_const.add (continuous_latticeLine basis w)))
      hfinite hderiv hc hK hab hlen hψ ha hb).trans ?_
    exact mul_le_mul_of_nonneg_right hbound hK
  · push Not at hnonzero
    simpa only [negativeIndicator, hnonzero, lt_irrefl, ite_false, zero_mul,
      integral_zero, intervalIntegral.integral_zero, abs_zero] using mul_nonneg hw hK

/-- A bound on the test that is constant along each lattice line can be
averaged over the torus. This retains the mass of the transverse support. -/
theorem integral_negativeIndicator_latticeDerivative_le_weighted (f : P.continuousRealFourierSpace)
    (w : lattice basis) {ψ δ B : Torus basis → ℝ} (hδ : Continuous δ)
    (hderiv : ∀ (x : Torus basis) (t : ℝ),
      HasDerivAt (fun s : ℝ => ψ (x + latticeLine basis w (s : UnitAddCircle)))
        (δ (x + latticeLine basis w (t : UnitAddCircle))) t)
    (hB : Continuous B) (hinv : ∀ x t, B (x + latticeLine basis w t) = B x)
    (hψ : ∀ x, |ψ x| ≤ B x) :
    |∫ x, negativeIndicator f.val x * δ x ∂latticeArea basis| ≤
      P.directionalWidth (clockwiseQuarterTurn w) * ∫ x, B x ∂latticeProbability basis := by
  let F : Torus basis → ℝ := fun x => negativeIndicator f.val x * δ x
  let μ := latticeProbability basis
  let L : Torus basis × UnitAddCircle → Torus basis :=
    fun p => p.1 + latticeLine basis w p.2
  have hL : Continuous L := continuous_fst.add
    ((continuous_latticeLine basis w).comp continuous_snd)
  have hint : Integrable (F ∘ L) (μ.prod (volume : Measure UnitAddCircle)) :=
    integrable_negativeIndicator_mul (f.val.continuous.comp hL) (hδ.comp hL)
  have haverage : (∫ x, F x ∂μ) = ∫ x, (∫ t : UnitAddCircle, F (L (x, t))) ∂μ := by
    change _ = ∫ x, (∫ t : UnitAddCircle, (F ∘ L) (x, t)) ∂μ
    rw [← integral_prod _ hint, integral_prod_symm _ hint]
    simp only [Function.comp_apply]
    simp only [L, integral_add_right_eq_self]
    change _ = ∫ _ : UnitAddCircle, (∫ x, F x ∂μ)
    simp [Measure.real]
  let C := P.directionalWidth (clockwiseQuarterTurn w) / |signedLatticeArea basis|
  have hBint : Integrable B μ :=
    hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound : |∫ x, F x ∂μ| ≤ C * ∫ x, B x ∂μ := by
    rw [haverage, ← Real.norm_eq_abs, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hBint.const_mul C)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs]
    refine P.fourierLine_circleIntegral_le f w x
      (ψ := fun t => ψ (L (x, t))) (δ := fun t => δ (L (x, t)))
      (hδ.comp (continuous_const.add (continuous_latticeLine basis w))) (hderiv x)
      ((abs_nonneg _).trans (hψ x)) ?_
    intro t
    exact (hψ (L (x, t))).trans_eq (hinv x t)
  change |∫ x, F x ∂latticeArea basis| ≤ _
  rw [latticeArea, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
    abs_mul, abs_abs]
  calc
    _ ≤ |signedLatticeArea basis| * (C * ∫ x, B x ∂μ) :=
      mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = _ := by
      rw [← mul_assoc]
      dsimp [C, μ]
      rw [mul_div_cancel₀ _ (abs_ne_zero.mpr (signedLatticeArea_ne_zero basis))]

/-- For a uniformly bounded test, averaging over the lattice lines gives the
global directional distributional bound. -/
theorem integral_negativeIndicator_latticeDerivative_le (f : P.continuousRealFourierSpace)
    (w : lattice basis) {ψ δ : Torus basis → ℝ} (hδ : Continuous δ)
    (hderiv : ∀ (x : Torus basis) (t : ℝ),
      HasDerivAt (fun s : ℝ => ψ (x + latticeLine basis w (s : UnitAddCircle)))
        (δ (x + latticeLine basis w (t : UnitAddCircle))) t)
    {K : ℝ} (hK : 0 ≤ K) (hψ : ∀ x, |ψ x| ≤ K) :
    |∫ x, negativeIndicator f.val x * δ x ∂latticeArea basis| ≤
      P.directionalWidth (clockwiseQuarterTurn w) * K := by
  simpa only [integral_const, probReal_univ, one_smul, max_eq_left hK] using
    P.integral_negativeIndicator_latticeDerivative_le_weighted f w hδ hderiv
      (B := fun _ => max K 0) continuous_const (fun _ _ => rfl)
      (fun x => (hψ x).trans (le_max_left _ _))

theorem hasDerivAt_latticeLine_of_hasFDerivAt
    {ψ : Torus basis → ℝ} {dψ : Torus basis → Plane →L[ℝ] ℝ}
    (hderiv : ∀ x : Plane, HasFDerivAt (fun y : Plane => ψ (y : Torus basis))
      (dψ (x : Torus basis)) x) (w : lattice basis) (x : Torus basis) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ψ (x + latticeLine basis w (s : UnitAddCircle)))
      (dψ (x + latticeLine basis w (t : UnitAddCircle)) w) t := by
  obtain ⟨y, rfl⟩ : ∃ y : Plane, (y : Torus basis) = x := QuotientAddGroup.mk_surjective x
  have hline : HasDerivAt (fun s : ℝ => y + s • (w : Plane)) (w : Plane) t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (w : Plane)).const_add y
  simp only [latticeLine_coe, ← QuotientAddGroup.mk_add]
  exact (hderiv (y + t • (w : Plane))).comp_hasDerivAt t hline

/-- The directional bound holds for every Euclidean direction for a test
whose pullback to the covering plane has a continuous derivative. -/
theorem integral_negativeIndicator_derivative_le (f : P.continuousRealFourierSpace)
    {ψ : Torus basis → ℝ} {dψ : Torus basis → Plane →L[ℝ] ℝ} (hc : Continuous dψ)
    (hderiv : ∀ x : Plane, HasFDerivAt (fun y : Plane => ψ (y : Torus basis))
      (dψ (x : Torus basis)) x)
    {K : ℝ} (hK : 0 ≤ K) (hψ : ∀ x, |ψ x| ≤ K) (v : Plane) :
    |∫ x, negativeIndicator f.val x * dψ x v ∂latticeArea basis| ≤
      P.directionalWidth (clockwiseQuarterTurn v) * K := by
  let G (u : Plane) (x : Torus basis) := negativeIndicator f.val x * dψ x u
  have hcont (u : Plane) : Continuous (fun x => dψ x u) :=
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp hc
  have hint (u : Plane) : Integrable (G u) (latticeArea basis) :=
    integrable_negativeIndicator_mul f.val.continuous (hcont u)
  let D : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∫ x, G u x ∂latticeArea basis
      map_add' := fun u w => by
        simp only [G, map_add, mul_add]
        exact integral_add (hint u) (hint w)
      map_smul' := fun r u => by
        change (∫ x, G (r • u) x ∂latticeArea basis) = r * (∫ x, G u x ∂latticeArea basis)
        simp only [G, map_smul, smul_eq_mul, mul_left_comm (negativeIndicator f.val _)]
        exact integral_const_mul r _ }
  apply P.abs_linear_le_directionalWidth_of_lattice D.toContinuousLinearMap _ v
  intro w
  exact P.integral_negativeIndicator_latticeDerivative_le f w (hcont w)
    (hasDerivAt_latticeLine_of_hasFDerivAt hderiv w) hK hψ

/-- The divergence test integrals defining the variational perimeter are bounded
uniformly for all vector fields of norm at most one. -/
theorem integral_negativeIndicator_divergence_le (f : P.continuousRealFourierSpace)
    {V : Torus basis → Plane} {dV : Torus basis → Plane →L[ℝ] Plane} (hc : Continuous dV)
    (hderiv : ∀ x : Plane, HasFDerivAt (fun y : Plane => V (y : Torus basis))
      (dV (x : Torus basis)) x)
    (hV : ∀ x, ‖V x‖ ≤ 1) :
    let e : Fin 2 → Plane := fun i => EuclideanSpace.single i 1
    |∫ x, negativeIndicator f.val x * (∑ i, (dV x (e i)) i) ∂latticeArea basis| ≤
      ∑ i, P.directionalWidth (clockwiseQuarterTurn (e i)) := by
  intro e
  let proj (i : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have hcomponent (i : Fin 2) :
      |∫ x, negativeIndicator f.val x * (dV x (e i)) i ∂latticeArea basis| ≤
        P.directionalWidth (clockwiseQuarterTurn (e i)) := by
    have hci : Continuous (fun x => (proj i).comp (dV x)) := hc.const_clm_comp (proj i)
    have hdi (x : Plane) : HasFDerivAt (fun y : Plane => (V (y : Torus basis)) i)
        ((proj i).comp (dV (x : Torus basis))) x :=
      (proj i).hasFDerivAt.comp x (hderiv x)
    have hVi (x : Torus basis) : |(V x) i| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (V x) i).trans (hV x)
    simpa only [ContinuousLinearMap.comp_apply, proj, PiLp.proj_apply, mul_one] using
      P.integral_negativeIndicator_derivative_le f hci hdi zero_le_one hVi (e i)
  have hint (i : Fin 2) :
      Integrable (fun x => negativeIndicator f.val x * (dV x (e i)) i) (latticeArea basis) :=
    integrable_negativeIndicator_mul f.val.continuous
      ((proj i).continuous.comp (hc.clm_apply continuous_const))
  simp only [Fin.sum_univ_two, mul_add, integral_add (hint 0) (hint 1)]
  exact (abs_add_le _ _).trans (add_le_add (hcomponent 0) (hcomponent 1))

end MinMax.FlatTorus.LatticePolygon
