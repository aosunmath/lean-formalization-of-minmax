import MinMax.FlatTorus.FourierCurrent
import MinMax.VolumeSpectrum.IndicatorCover
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# The distributional boundary kernel for flat-torus fillings

An integrable density with zero distributional derivative is constant
almost everywhere. Translation of smooth periodic tests and Haar
averaging prove this directly on the lattice quotient.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Differentiate a translated periodic test inside its pairing with an integrable density. -/
theorem hasDerivAt_integral_mul_translate {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis))
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) (v : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, u x * ψ (x + ((s • v : Plane) : Torus basis)) ∂latticeProbability basis)
      (∫ x, u x * testDerivative ψ (x + ((t • v : Plane) : Torus basis)) v ∂latticeProbability basis) t := by
  let μ := latticeProbability basis
  let z (t : ℝ) : Torus basis := ((t • v : Plane) : Torus basis)
  let T (t : ℝ) : C(Torus basis, ℝ) :=
    ⟨fun x => ψ (x + z t), ψ.continuous.comp (continuous_id.add continuous_const)⟩
  let d : C(Torus basis, ℝ) :=
    ⟨fun x => testDerivative ψ x v, (continuous_testDerivative hψ).clm_apply continuous_const⟩
  let F (t : ℝ) (x : Torus basis) := u x * ψ (x + z t)
  let D (t : ℝ) (x : Torus basis) := u x * d (x + z t)
  have hF (t : ℝ) : Integrable (F t) μ := hu.mul_bdd (T t).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => (T t).norm_coe_le_norm x)
  have hD (t : ℝ) : AEStronglyMeasurable (D t) μ := hu.aestronglyMeasurable.mul
    ((d.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
  have hpoint (x : Torus basis) (t : ℝ) : HasDerivAt (fun s => F s x) (D t x) t := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hline : HasDerivAt (fun s : ℝ => p + s • v) v t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add p
    simpa only [F, D, d, ContinuousMap.coe_mk, z, ← QuotientAddGroup.mk_add, Function.comp_apply] using
      (((hasFDerivAt_testDerivative hψ (p + t • v)).comp_hasDerivAt t hline).const_mul (u (p : Torus basis)))
  change HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, D t x ∂μ) t
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (s := univ) univ_mem (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) (hF t) (hD t)
    (bound := fun x => ‖u x‖ * ‖d‖) ?_ (hu.norm.mul_const _) ?_).2
  · filter_upwards with x
    intro s _
    change ‖u x * d (x + z s)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (d.norm_coe_le_norm _) (norm_nonneg _)
  · exact Eventually.of_forall fun x s _ => hpoint x s

/-- Translate a periodic test by the image of a plane vector. -/
def translateTest {E : Type*} [TopologicalSpace E] (ψ : C(Torus basis, E)) (v : Plane) :
    C(Torus basis, E) :=
  ⟨fun x => ψ (x + (v : Torus basis)), ψ.continuous.comp (continuous_id.add continuous_const)⟩

theorem contDiff_translateTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : C(Torus basis, E)} (hψ : ContDiff ℝ 1 (fun x : Plane => ψ (x : Torus basis))) (v : Plane) :
    ContDiff ℝ 1 (fun x : Plane => translateTest ψ v (x : Torus basis)) := by
  change ContDiff ℝ 1 (fun x : Plane => ψ ((x : Torus basis) + (v : Torus basis)))
  simp only [← QuotientAddGroup.mk_add]
  exact hψ.comp (contDiff_id.add (contDiff_const (c := v)))

theorem translateTest_mem {ψ : C(Torus basis, ℝ)} (hψ : ψ ∈ differentiableTestAlgebra basis) (v : Plane) :
    translateTest ψ v ∈ differentiableTestAlgebra basis :=
  contDiff_translateTest hψ v

theorem norm_translateTest_le {E : Type*} [NormedAddCommGroup E] (ψ : C(Torus basis, E)) (v : Plane) :
    ‖translateTest ψ v‖ ≤ ‖ψ‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg ψ)).mpr fun _ => ψ.norm_coe_le_norm _

theorem testDerivative_translateTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : C(Torus basis, E))
    (v : Plane) (x : Torus basis) :
    testDerivative (translateTest ψ v) x = testDerivative ψ (x + (v : Torus basis)) := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_add, testDerivative_coe, testDerivative_coe]
  simp only [translateTest, ContinuousMap.coe_mk, ← QuotientAddGroup.mk_add]
  exact fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : Plane => ψ (y : Torus basis)) (x := p) v

private theorem integral_mul_translate_eq {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis))
    (hzero : ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis → ∀ v : Plane,
      ∫ x, u x * testDerivative ψ x v ∂latticeProbability basis = 0)
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) (y : Torus basis) :
    (∫ x, u x * ψ (x + y) ∂latticeProbability basis) =
      ∫ x, u x * ψ x ∂latticeProbability basis := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
  let μ := latticeProbability basis
  let z (t : ℝ) : Torus basis := ((t • v : Plane) : Torus basis)
  let T (t : ℝ) : C(Torus basis, ℝ) :=
    ⟨fun x => ψ (x + z t), ψ.continuous.comp (continuous_id.add continuous_const)⟩
  let F (t : ℝ) (x : Torus basis) := u x * ψ (x + z t)
  have hT (t : ℝ) : T t ∈ differentiableTestAlgebra basis := translateTest_mem hψ (t • v)
  have hTd (t : ℝ) (x : Torus basis) : testDerivative (T t) x = testDerivative ψ (x + z t) :=
    testDerivative_translateTest ψ (t • v) x
  have hInt (t : ℝ) : HasDerivAt (fun s => ∫ x, F s x ∂μ) 0 t := by
    rw [← hzero (T t) (hT t) v]
    simpa only [hTd] using hasDerivAt_integral_mul_translate hu ψ hψ v t
  have hconst := is_const_of_deriv_eq_zero (fun t => (hInt t).differentiableAt)
    (fun t => (hInt t).deriv) (1 : ℝ) 0
  simpa only [F, z, μ, one_smul, zero_smul, QuotientAddGroup.mk_zero, add_zero] using hconst

/-- Haar averaging annihilates the directional derivative of a periodic test. -/
theorem integral_testDerivative_probability_eq_zero (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) (v : Plane) :
    ∫ x, testDerivative ψ x v ∂latticeProbability basis = 0 := by
  have h := hasDerivAt_integral_mul_translate (u := fun _ => 1) (integrable_const _) ψ hψ v 0
  simp only [one_mul, zero_smul, QuotientAddGroup.mk_zero, add_zero, integral_add_right_eq_self] at h
  exact h.deriv.symm.trans (deriv_const _ _)

private theorem integral_mul_eq_average_mul_integral {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis))
    (hzero : ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis → ∀ v : Plane,
      ∫ x, u x * testDerivative ψ x v ∂latticeProbability basis = 0)
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) :
    (∫ x, u x * ψ x ∂latticeProbability basis) =
      (∫ x, u x ∂latticeProbability basis) * (∫ x, ψ x ∂latticeProbability basis) := by
  let μ := latticeProbability basis
  let F (p : Torus basis × Torus basis) := u p.1 * ψ (p.1 + p.2)
  have hF : Integrable F (μ.prod μ) := (hu.comp_fst μ).mul_bdd
    (ψ.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
    (Eventually.of_forall fun p => ψ.norm_coe_le_norm (p.1 + p.2))
  calc
    (∫ x, u x * ψ x ∂μ) = ∫ y, (∫ x, F (x, y) ∂μ) ∂μ := by
      simp only [F, μ, integral_mul_translate_eq hu hzero ψ hψ, integral_const, probReal_univ, one_smul]
    _ = ∫ x, (∫ y, F (x, y) ∂μ) ∂μ := (integral_prod_symm F hF).symm.trans (integral_prod F hF)
    _ = _ := by
      simp only [F, μ, integral_const_mul, integral_add_left_eq_self, integral_mul_const]

private theorem ae_eq_zero_of_smooth_test_integrals_eq_zero {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis))
    (h : ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
      ∫ x, u x * ψ x ∂latticeProbability basis = 0) :
    u =ᵐ[latticeProbability basis] 0 := by
  let μ := latticeProbability basis
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hu
  intro K hK
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hcut (n : ℕ) := exists_differentiableCutoff hK Metric.isOpen_thickening
    (Metric.self_subset_thickening (hδ n) K)
  choose ψ hψ hψsupp hψone hψbound using hcut
  rw [← integral_indicator hK.isClosed.measurableSet]
  have hlim : Tendsto (fun n : ℕ => ∫ x, u x * ψ n x ∂μ) atTop
      (𝓝 (∫ x, K.indicator u x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
    · exact fun n => hu.aestronglyMeasurable.mul (ψ n).continuous.aestronglyMeasurable
    · exact hu.norm
    · intro n
      filter_upwards with x
      have hBound : ‖ψ n x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (hψbound n x).1]
        exact (hψbound n x).2
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hBound (norm_nonneg _)).trans_eq (mul_one _)
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      by_cases hx : x ∈ K
      · exact Eventually.of_forall fun n => by simp only [indicator_of_mem hx, hψone n hx, Pi.one_apply, mul_one]
      · have hx' : x ∉ closure K := by simpa only [hK.isClosed.closure_eq] using hx
        filter_upwards [hδlim.eventually (Metric.eventually_notMem_thickening_of_infEDist_pos hx')] with n hn
        have hz : ψ n x = 0 := by
          by_contra hne
          exact hn (hψsupp n (subset_tsupport _ hne))
        simp only [indicator_of_notMem hx, hz, mul_zero]
  have hfun : (fun n : ℕ => ∫ x, u x * ψ n x ∂μ) = fun _ => (0 : ℝ) := funext fun n => h (ψ n) (hψ n)
  rw [hfun] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- A distributionally constant integrable function equals its Haar average
almost everywhere on the flat torus. -/
theorem ae_eq_average_of_zero_distributional_derivative {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis))
    (hzero : ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis → ∀ v : Plane,
      ∫ x, u x * testDerivative ψ x v ∂latticeProbability basis = 0) :
    u =ᵐ[latticeProbability basis] fun _ => ∫ x, u x ∂latticeProbability basis := by
  let μ := latticeProbability basis
  let c := ∫ x, u x ∂μ
  let w (x : Torus basis) := u x - c
  have hw : Integrable w μ := hu.sub (integrable_const _)
  have h (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) :
      ∫ x, w x * ψ x ∂μ = 0 := by
    simp only [w, sub_mul]
    rw [integral_sub (hu.mul_bdd ψ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => ψ.norm_coe_le_norm x))
      ((ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul c),
      integral_mul_eq_average_mul_integral hu hzero ψ hψ, integral_const_mul, sub_self]
  filter_upwards [ae_eq_zero_of_smooth_test_integrals_eq_zero hw h] with x hx
  exact sub_eq_zero.mp hx

/-- A periodic scalar test in direction `v` is a boundary test whose
uniform norm is at most the test norm times the length of `v`. -/
theorem exists_exteriorDerivative_eq_testDerivative (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) (v : Plane) :
    ∃ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) ∧
      ‖ω‖ ≤ ‖ψ‖ * ‖v‖ ∧ ∀ x, exteriorDerivativeCoefficient ω x = testDerivative ψ x v := by
  obtain ⟨ℓ, hnorm, hℓ⟩ := exists_exterior_contraction_with_norm v
  let ω : ContinuousOneForm basis := ⟨fun x => ψ x • ℓ, ψ.continuous.smul continuous_const⟩
  have hψ' : ContDiff ℝ 1 (fun p : Plane => ψ (p : Torus basis)) := hψ
  refine ⟨ω, hψ'.smul contDiff_const, ?_, fun x => ?_⟩
  · apply (ContinuousMap.norm_le ω (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    intro x
    change ‖ψ x • ℓ‖ ≤ _
    rw [norm_smul, hnorm]
    exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm x) (norm_nonneg v)
  have hd (a b : Plane) : testDerivative ω x a b = testDerivative ψ x a * ℓ b := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [testDerivative_coe, testDerivative_coe]
    have h := ((hasFDerivAt_testDerivative hψ p).smul_const ℓ).fderiv
    rw [testDerivative_coe] at h
    exact congrArg (fun D : Plane →L[ℝ] (Plane →L[ℝ] ℝ) => D a b) h
  rw [exteriorDerivativeCoefficient, hd, hd]
  exact hℓ (testDerivative ψ x)

/-- Constancy with respect to normalized flat area. -/
theorem ae_eq_average_of_zero_normalized_boundary {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis))
    (hzero : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      ∫ x, u x * exteriorDerivativeCoefficient ω x ∂latticeProbability basis = 0) :
    u =ᵐ[latticeProbability basis] fun _ => ∫ x, u x ∂latticeProbability basis := by
  apply ae_eq_average_of_zero_distributional_derivative hu
  intro ψ hψ v
  obtain ⟨ω, hω, _, he⟩ := exists_exteriorDerivative_eq_testDerivative ψ hψ v
  simpa only [he] using hzero ω hω

/-- An integrable top-degree density with zero boundary on all smooth
periodic one-forms equals its Haar average almost everywhere. -/
theorem ae_eq_average_of_zero_distributional_boundary {u : Torus basis → ℝ}
    (hu : Integrable u (latticeArea basis))
    (hzero : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      ∫ x, u x * exteriorDerivativeCoefficient ω x ∂latticeArea basis = 0) :
    u =ᵐ[latticeArea basis] fun _ => ∫ x, u x ∂latticeProbability basis := by
  have hArea : ENNReal.ofReal |signedLatticeArea basis| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (signedLatticeArea_ne_zero basis))).ne'
  have hu' : Integrable u (latticeProbability basis) :=
    (integrable_smul_measure hArea ENNReal.ofReal_ne_top).mp hu
  change u =ᵐ[ENNReal.ofReal |signedLatticeArea basis| • latticeProbability basis]
    fun _ => ∫ x, u x ∂latticeProbability basis
  apply (Measure.ae_ennreal_smul_measure_iff hArea).mpr
  apply ae_eq_average_of_zero_normalized_boundary hu'
  intro ω hω
  have h := hzero ω hω
  simp only [latticeArea, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (abs_ne_zero.mpr (signedLatticeArea_ne_zero basis))

/-- The average exterior derivative of a smooth periodic one-form is zero. -/
theorem integral_exteriorDerivativeCoefficient_probability_eq_zero (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
    ∫ x, exteriorDerivativeCoefficient ω x ∂latticeProbability basis = 0 := by
  have hψ (i : Fin 2) : formComponent i ω ∈ differentiableTestAlgebra basis :=
    (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).contDiff.comp hω
  have hI (i j : Fin 2) : Integrable (fun x => testDerivative (formComponent i ω) x (coordinateVector j))
      (latticeProbability basis) := by
    have hc : Continuous (fun x => testDerivative (formComponent i ω) x (coordinateVector j)) :=
      (continuous_testDerivative (hψ i)).clm_apply continuous_const
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [exteriorDerivativeCoefficient, ← testDerivative_formComponent _ ω hω]
  rw [integral_sub (hI 1 0) (hI 0 1), integral_testDerivative_probability_eq_zero _ (hψ 1),
    integral_testDerivative_probability_eq_zero _ (hψ 0), sub_zero]

/-- The integral of the exterior derivative of a smooth periodic one-form is zero. -/
theorem integral_exteriorDerivativeCoefficient_eq_zero (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
    ∫ x, exteriorDerivativeCoefficient ω x ∂latticeArea basis = 0 := by
  rw [latticeArea, integral_smul_measure, integral_exteriorDerivativeCoefficient_probability_eq_zero ω hω,
    smul_zero]

/-- Two integrable integer-valued densities with the same boundary differ by
an integer constant. Their signed areas differ by that multiple of the torus area. -/
theorem exists_int_of_same_distributional_boundary {u v : Torus basis → ℝ}
    (hu : Integrable u (latticeArea basis)) (hv : Integrable v (latticeArea basis))
    (huInt : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, u x = k)
    (hvInt : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, v x = k)
    (hzero : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      ∫ x, (u x - v x) * exteriorDerivativeCoefficient ω x ∂latticeArea basis = 0) :
    ∃ k : ℤ, (∀ᵐ x ∂latticeArea basis, u x - v x = k) ∧
      ((∫ x, u x ∂latticeArea basis) - (∫ x, v x ∂latticeArea basis)) /
        (latticeArea basis).real univ = k := by
  let μ := latticeArea basis
  have hArea : μ univ ≠ 0 := by
    rw [latticeArea_univ]
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (signedLatticeArea_ne_zero basis))).ne'
  let _ : NeZero μ := ⟨fun he => hArea (by simp [he])⟩
  let c := ∫ x, (u x - v x) ∂latticeProbability basis
  have hc : ∀ᵐ x ∂μ, u x - v x = c :=
    ae_eq_average_of_zero_distributional_boundary (hu.sub hv) hzero
  obtain ⟨x, hx, ⟨m, hm⟩, ⟨n, hn⟩⟩ := (hc.and (huInt.and hvInt)).exists
  have he : c = ((m - n : ℤ) : ℝ) := by rw [← hx, hm, hn, Int.cast_sub]
  have h : (fun x => u x - v x) =ᵐ[μ] fun _ => ((m - n : ℤ) : ℝ) := hc.mono fun x hx => hx.trans he
  refine ⟨m - n, h, ?_⟩
  rw [← integral_sub hu hv, integral_congr_ae h, integral_const, smul_eq_mul]
  exact mul_div_cancel_left₀ _ (ENNReal.toReal_pos hArea (measure_ne_top μ univ)).ne'

/-- Two indicator fillings agree or are complementary if the difference of
their boundaries is twice the boundary of an integer-valued integrable
top-degree density. -/
theorem ae_eq_or_complement_of_even_distributional_boundary {u v w : Torus basis → ℝ}
    (hu : Integrable u (latticeArea basis)) (hv : Integrable v (latticeArea basis))
    (hw : Integrable w (latticeArea basis))
    (huIndicator : ∀ᵐ x ∂latticeArea basis, u x = 0 ∨ u x = 1)
    (hvIndicator : ∀ᵐ x ∂latticeArea basis, v x = 0 ∨ v x = 1)
    (hwIntegral : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, w x = k)
    (hzero : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      ∫ x, (u x - v x - 2 * w x) * exteriorDerivativeCoefficient ω x ∂latticeArea basis = 0) :
    u =ᵐ[latticeArea basis] v ∨ u =ᵐ[latticeArea basis] fun x => 1 - v x := by
  let f (x : Torus basis) := u x - v x - 2 * w x
  let c := ∫ x, f x ∂latticeProbability basis
  have hc : f =ᵐ[latticeArea basis] fun _ => c :=
    ae_eq_average_of_zero_distributional_boundary ((hu.sub hv).sub (hw.const_mul 2)) hzero
  by_cases heven : ∃ k : ℤ, c = 2 * (k : ℝ)
  · obtain ⟨k, hk⟩ := heven
    left
    filter_upwards [huIndicator, hvIndicator, hwIntegral, hc] with x hu₀ hv₀ ⟨j, hj⟩ hx
    have he : u x - v x = ((2 * (j + k) : ℤ) : ℝ) := by
      change u x - v x - 2 * w x = c at hx
      rw [hj, hk] at hx
      push_cast
      linarith
    rcases hu₀ with hu₀ | hu₀ <;> rcases hv₀ with hv₀ | hv₀
    · rw [hu₀, hv₀]
    · exfalso
      rw [hu₀, hv₀, zero_sub] at he
      have hi : (-1 : ℤ) = 2 * (j + k) := by exact_mod_cast he
      omega
    · exfalso
      rw [hu₀, hv₀, sub_zero] at he
      have hi : (1 : ℤ) = 2 * (j + k) := by exact_mod_cast he
      omega
    · rw [hu₀, hv₀]
  · right
    filter_upwards [huIndicator, hvIndicator, hwIntegral, hc] with x hu₀ hv₀ ⟨j, hj⟩ hx
    have hne : u x ≠ v x := by
      intro he
      apply heven
      refine ⟨-j, ?_⟩
      change u x - v x - 2 * w x = c at hx
      rw [he, sub_self, hj, zero_sub] at hx
      push_cast
      linarith
    rcases hu₀ with hu₀ | hu₀ <;> rcases hv₀ with hv₀ | hv₀ <;> simp_all

/-- The measurable complement quotient identifies precisely the pairs of
indicator fillings whose boundary difference is twice the distributional
boundary of an integrable integer-valued top-degree density. -/
theorem indicatorFilling_project_eq_iff_even_distributional_boundary
    (u v : IndicatorFilling (latticeArea basis)) :
    IndicatorFilling.project (latticeArea basis) u = IndicatorFilling.project (latticeArea basis) v ↔
      ∃ w : Torus basis → ℝ, Integrable w (latticeArea basis) ∧
        (∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, w x = k) ∧
        ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
          ∫ x, (u.val x - v.val x - 2 * w x) * exteriorDerivativeCoefficient ω x ∂latticeArea basis = 0 := by
  let μ := latticeArea basis
  rw [IndicatorFilling.project_eq_iff]
  have hv : Integrable v.val μ := L1.integrable_coeFn v.val
  have hcomp : (IndicatorFilling.complement μ v).val =ᵐ[μ] fun x => 1 - v.val x := by
    let one := Lp.const 1 μ (1 : ℝ)
    filter_upwards [Lp.coeFn_sub one v.val, Lp.coeFn_const (p := 1) (μ := μ) (1 : ℝ)] with x hx hone
    change (one - v.val) x = 1 - v.val x
    change one x = 1 at hone
    rw [hx, Pi.sub_apply, hone]
  constructor
  · rintro (rfl | he)
    · refine ⟨fun _ => 0, integrable_const _, Eventually.of_forall fun _ => ⟨0, Int.cast_zero.symm⟩, ?_⟩
      intro ω _
      simp
    · refine ⟨fun x => -v.val x, hv.neg, ?_, fun ω hω => ?_⟩
      · filter_upwards [v.property] with x hx
        rcases hx with hx | hx
        · exact ⟨0, by simp [hx]⟩
        · exact ⟨-1, by simp [hx]⟩
      · have h : (fun x => (u.val x - v.val x - 2 * -v.val x) * exteriorDerivativeCoefficient ω x)
            =ᵐ[μ] exteriorDerivativeCoefficient ω := by
          filter_upwards [hcomp] with x hx
          change (IndicatorFilling.complement μ v).val x = 1 - v.val x at hx
          rw [he, hx]
          ring
        rw [integral_congr_ae h, integral_exteriorDerivativeCoefficient_eq_zero ω hω]
  · rintro ⟨w, hw, hwi, hω⟩
    rcases ae_eq_or_complement_of_even_distributional_boundary (L1.integrable_coeFn u.val) hv hw
      u.property v.property hwi hω with hu | hu
    · exact Or.inl (Subtype.ext (Lp.ext hu))
    · exact Or.inr (Subtype.ext (Lp.ext (hu.trans hcomp.symm)))

end MinMax.FlatTorus
