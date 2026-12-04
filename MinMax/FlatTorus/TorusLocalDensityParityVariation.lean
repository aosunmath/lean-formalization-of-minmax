import MinMax.FlatTorus.TorusWeightedVariation
import MinMax.FlatTorus.TorusDensityBoundary
import MinMax.FlatTorus.TorusVariationWeakLimits
import MinMax.VolumeSpectrum.IntegralDensityParity

/-!
# Local contraction of density variation under scalar Lipschitz maps

A finite measure controlling distributional derivatives on an open subset
continues to control them after applying a scalar `1`-Lipschitz map.  The
bound is local in the support of the test and therefore has no dependence on
the distance of that support from the complement of the open set.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology

variable {basis : LatticeBasis}

private noncomputable def localScalarCovectorForm
    (ψ : C(Torus basis, ℝ)) (a : Plane) : ContinuousOneForm basis :=
  ⟨fun x => ψ x • innerSL ℝ a, ψ.continuous.smul continuous_const⟩

private theorem exteriorDerivative_localScalarCovectorForm
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis)
    (a : Plane) (x : Torus basis) :
    exteriorDerivativeCoefficient (localScalarCovectorForm ψ a) x =
      testDerivative ψ x (clockwiseQuarterTurn a) := by
  let ℓ := innerSL ℝ a
  have hDeriv (v w : Plane) :
      testDerivative (localScalarCovectorForm ψ a) x v w =
        testDerivative ψ x v * ℓ w := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [testDerivative_coe, testDerivative_coe]
    have h := ((hasFDerivAt_testDerivative hψ p).smul_const ℓ).fderiv
    rw [testDerivative_coe] at h
    exact congrArg (fun D : Plane →L[ℝ] (Plane →L[ℝ] ℝ) => D v w) h
  have ha (i : Fin 2) : ℓ (coordinateVector i) = a i := by
    simp [ℓ, coordinateVector, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  have ha' : clockwiseQuarterTurn a =
      a 1 • coordinateVector 0 - a 0 • coordinateVector 1 := by
    ext i
    fin_cases i <;>
      simp [coordinateVector, clockwiseQuarterTurn, PiLp.smul_apply, PiLp.sub_apply]
  rw [exteriorDerivativeCoefficient, hDeriv, hDeriv, ha, ha, ha', map_sub,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- A measure controls one directional derivative on an open set when it
bounds every smooth test supported in that set. -/
def TorusDirectionalVariationControlledOn (u : Torus basis → ℝ) (v : Plane)
    (ν : Measure (Torus basis)) (O : Set (Torus basis)) : Prop :=
  ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
    tsupport (fun x => ψ x) ⊆ O →
      ‖∫ x, u x * testDerivative ψ x v ∂latticeProbability basis‖ ≤
        ∫ x, ‖ψ x‖ ∂ν

private theorem testDerivative_mul_local (χ q : C(Torus basis, ℝ))
    (hχ : χ ∈ differentiableTestAlgebra basis)
    (hq : q ∈ differentiableTestAlgebra basis) (x : Torus basis) :
    testDerivative (⇑(χ * q) : Torus basis → ℝ) x =
      q x • testDerivative χ x + χ x • testDerivative q x := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [testDerivative_coe]
  have hC := hasFDerivAt_testDerivative
    (show ContDiff ℝ 1 (fun p : Plane => χ (p : Torus basis)) from hχ) p
  have hQ := hasFDerivAt_testDerivative
    (show ContDiff ℝ 1 (fun p : Plane => q (p : Torus basis)) from hq) p
  change fderiv ℝ ((fun y : Plane => χ (y : Torus basis)) *
    (fun y : Plane => q (y : Torus basis))) p = _
  simpa only [add_comm] using (hC.mul hQ).fderiv

private theorem testDerivative_eq_zero_off_tsupport_local
    (q : C(Torus basis, ℝ)) {x : Torus basis}
    (hx : x ∉ tsupport fun y => q y) : testDerivative q x = 0 := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hzero :
      (fun y : Plane => q (y : Torus basis)) =ᶠ[𝓝 p] fun _ => 0 :=
    QuotientAddGroup.continuous_mk.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hx)
  rw [testDerivative_coe, hzero.fderiv_eq]
  simp

private theorem testDerivative_eq_zero_of_eqOn_open
    (χ : C(Torus basis, ℝ)) (V : Set (Torus basis)) (hV : IsOpen V)
    (hχ : EqOn χ 1 (closure V)) {x : Torus basis} (hx : x ∈ V) :
    testDerivative χ x = 0 := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  have htorus : χ =ᶠ[𝓝 (p : Torus basis)] (1 : Torus basis → ℝ) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact hχ (subset_closure hy)
  have hplane :
      (fun y : Plane => χ (y : Torus basis)) =ᶠ[𝓝 p] fun _ => 1 :=
    QuotientAddGroup.continuous_mk.continuousAt.eventually htorus
  rw [testDerivative_coe, hplane.fderiv_eq]
  simp

set_option maxHeartbeats 1400000 in
/-- Scalar `1`-Lipschitz composition preserves the same local controlling
measure, with no loss depending on the support's distance to the boundary. -/
theorem TorusDirectionalVariationControlledOn.comp_lipschitz
    {u : Torus basis → ℝ} {v : Plane} {ν : Measure (Torus basis)}
    [IsFiniteMeasure ν] {O : Set (Torus basis)} (hO : IsOpen O)
    (hV : TorusDirectionalVariationControlledOn u v ν O)
    (hu : Integrable u (latticeProbability basis)) {φ : ℝ → ℝ}
    (hφ : LipschitzWith 1 φ) (hφ₀ : φ 0 = 0) :
    TorusDirectionalVariationControlledOn (φ ∘ u) v ν O := by
  intro ψ hψ hψO
  let K : Set (Torus basis) := tsupport fun x => ψ x
  have hK : IsCompact K := IsClosed.isCompact (isClosed_tsupport (fun x => ψ x))
  obtain ⟨V, hVopen, hKV, hVO⟩ :=
    hK.exists_isOpen_closure_subset (hO.mem_nhdsSet.mpr hψO)
  obtain ⟨χ, hχ, hχO, hχOne, hχRange⟩ :=
    exists_differentiableCutoff (isClosed_closure.isCompact : IsCompact (closure V)) hO hVO
  let μ := latticeProbability basis
  let d (x : Torus basis) := u x * testDerivative χ x v
  have hdCont : Continuous (fun x : Torus basis => testDerivative χ x v) :=
    (continuous_testDerivative
      (show ContDiff ℝ 1 (fun p : Plane => χ (p : Torus basis)) from hχ)).clm_apply
        continuous_const
  have hd : Integrable d μ := integral_mul_continuousMap_integrable hu ⟨_, hdCont⟩
  let ρ : Measure (Torus basis) :=
    μ.withDensity fun x => ENNReal.ofReal ‖d x‖
  let _ : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hd.norm.hasFiniteIntegral
  let τ : Measure (Torus basis) := ν + ρ
  let _ : IsFiniteMeasure τ := inferInstance
  let uχ (x : Torus basis) := χ x * u x
  have huχ : Integrable uχ μ := by
    simpa only [uχ, mul_comm] using integral_mul_continuousMap_integrable hu χ
  have hGlobal : TorusDirectionalVariationControlled uχ v τ := by
    intro q hq
    have hχq : χ * q ∈ differentiableTestAlgebra basis := mul_mem hχ hq
    have hSupport : tsupport (fun x => (χ * q) x) ⊆ O :=
      (tsupport_mul_subset_left (f := fun x => χ x) (g := fun x => q x)).trans hχO
    have hLocal := hV (χ * q) hχq hSupport
    let A (x : Torus basis) := uχ x * testDerivative q x v
    let E (x : Torus basis) := d x * q x
    have hA : Integrable A μ := by
      exact integral_mul_continuousMap_integrable huχ
        ⟨fun x => testDerivative q x v,
          (continuous_testDerivative
            (show ContDiff ℝ 1 (fun p : Plane => q (p : Torus basis)) from hq)).clm_apply
              continuous_const⟩
    have hE : Integrable E μ := integral_mul_continuousMap_integrable hd q
    have hSum :
        (∫ x, u x * testDerivative (χ * q) x v ∂μ) =
          (∫ x, A x ∂μ) + ∫ x, E x ∂μ := by
      rw [← integral_add hA hE]
      apply integral_congr_ae
      filter_upwards with x
      rw [testDerivative_mul_local χ q hχ hq]
      simp only [add_apply, smul_apply, smul_eq_mul, A, E, d]
      ring
    have hν : (∫ x, ‖(χ * q) x‖ ∂ν) ≤ ∫ x, ‖q x‖ ∂ν := by
      apply integral_mono
      · exact ((χ * q).continuous.norm).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact q.continuous.norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · intro x
        change ‖χ x * q x‖ ≤ ‖q x‖
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (by
          rw [Real.norm_eq_abs, abs_of_nonneg (hχRange x).1]
          exact (hχRange x).2)
    have hρmeas : AEMeasurable (fun x => ENNReal.ofReal ‖d x‖) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable hd.norm.aemeasurable
    have hρ : ‖∫ x, E x ∂μ‖ ≤ ∫ x, ‖q x‖ ∂ρ := by
      calc
        _ ≤ ∫ x, ‖E x‖ ∂μ := norm_integral_le_integral_norm E
        _ = ∫ x, ‖q x‖ ∂ρ := by
          rw [integral_withDensity_eq_integral_toReal_smul₀ hρmeas
            (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
          apply integral_congr_ae
          filter_upwards with x
          simp only [E, norm_mul, ENNReal.toReal_ofReal (norm_nonneg (d x)), smul_eq_mul,
            mul_comm]
    have hτint : Integrable (fun x => ‖q x‖) τ :=
      q.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ‖∫ x, A x ∂μ‖ ≤ ∫ x, ‖q x‖ ∂τ
    calc
      _ = ‖(∫ x, u x * testDerivative (χ * q) x v ∂μ) - ∫ x, E x ∂μ‖ := by
        rw [hSum, add_sub_cancel_right]
      _ ≤ ‖∫ x, u x * testDerivative (χ * q) x v ∂μ‖ + ‖∫ x, E x ∂μ‖ :=
        norm_sub_le _ _
      _ ≤ (∫ x, ‖(χ * q) x‖ ∂ν) + ∫ x, ‖q x‖ ∂ρ := add_le_add hLocal hρ
      _ ≤ (∫ x, ‖q x‖ ∂ν) + ∫ x, ‖q x‖ ∂ρ := add_le_add hν le_rfl
      _ = ∫ x, ‖q x‖ ∂τ := by
        change Integrable (fun x => ‖q x‖) (ν + ρ) at hτint
        rw [integral_add_measure hτint.left_of_add_measure hτint.right_of_add_measure]
  have hComp := hGlobal.comp_lipschitz huχ hφ hφ₀ ψ hψ
  have hPair :
      (∫ x, (φ ∘ u) x * testDerivative ψ x v ∂μ) =
        ∫ x, (φ ∘ uχ) x * testDerivative ψ x v ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K
    · have hχx : χ x = 1 := hχOne (subset_closure (hKV hx))
      simp [uχ, hχx]
    · rw [testDerivative_eq_zero_off_tsupport_local ψ hx]
      simp
  have hρzero : (∫ x, ‖ψ x‖ ∂ρ) = 0 := by
    have hρmeas : AEMeasurable (fun x => ENNReal.ofReal ‖d x‖) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable hd.norm.aemeasurable
    rw [integral_withDensity_eq_integral_toReal_smul₀ hρmeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases hx : x ∈ K
    · have hdχ : testDerivative χ x = 0 :=
        testDerivative_eq_zero_of_eqOn_open χ V hVopen hχOne (hKV hx)
      simp [d, hdχ]
    · have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hψx]
  have hτint : Integrable (fun x => ‖ψ x‖) τ :=
    ψ.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hPair]
  refine hComp.trans_eq ?_
  change Integrable (fun x => ‖ψ x‖) (ν + ρ) at hτint
  change (∫ x, ‖ψ x‖ ∂(ν + ρ)) = ∫ x, ‖ψ x‖ ∂ν
  rw [integral_add_measure hτint.left_of_add_measure hτint.right_of_add_measure,
    hρzero, add_zero]

/-- The distance-to-even-integers extension of parity contracts local
directional variation with the identical controlling measure. -/
theorem torusDirectionalVariationControlledOn_densityParityValue
    {u : Torus basis → ℝ} {v : Plane} {ν : Measure (Torus basis)}
    [IsFiniteMeasure ν] {O : Set (Torus basis)} (hO : IsOpen O)
    (hV : TorusDirectionalVariationControlledOn u v ν O)
    (hu : Integrable u (latticeProbability basis)) :
    TorusDirectionalVariationControlledOn (densityParityValue ∘ u) v ν O :=
  hV.comp_lipschitz hO hu lipschitzWith_densityParityValue densityParityValue_zero

/-- A locally represented vector-measure boundary controls every rotated
unit direction by the restriction-free variation measure. -/
theorem torusDirectionalVariationControlledOn_of_local_boundary
    (u : Lp ℝ 1 (latticeProbability basis))
    (W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure W.variation]
    {O : Set (Torus basis)}
    (hLocal : ∀ ω : SmoothTorusOneForm basis,
      tsupport (fun x => ω.val x) ⊆ O →
        densityBoundaryTrace basis u ω = vectorMeasureOneFormEval W ω.val)
    (a : Plane) (ha : ‖a‖ ≤ 1) :
    TorusDirectionalVariationControlledOn u (clockwiseQuarterTurn a) W.variation O := by
  intro ψ hψ hψO
  let ω : ContinuousOneForm basis := localScalarCovectorForm ψ a
  have hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) := by
    exact (show ContDiff ℝ 1 (fun p : Plane => ψ (p : Torus basis)) from hψ).smul
      contDiff_const
  have hωO : tsupport (fun x => ω x) ⊆ O := by
    exact (tsupport_smul_subset_left (fun x => ψ x) (fun _ => innerSL ℝ a)).trans hψO
  have hEq :
      (∫ x, u x * testDerivative ψ x (clockwiseQuarterTurn a)
        ∂latticeProbability basis) = vectorMeasureOneFormEval W ω := by
    rw [← hLocal ⟨ω, hω⟩ hωO]
    change (∫ x, u x * testDerivative ψ x (clockwiseQuarterTurn a)
      ∂latticeProbability basis) =
        ∫ x, u x * exteriorDerivativeCoefficient ω x ∂latticeProbability basis
    apply integral_congr_ae
    filter_upwards with x
    rw [show ω = localScalarCovectorForm ψ a from rfl,
      exteriorDerivative_localScalarCovectorForm ψ hψ a]
  rw [hEq, Real.norm_eq_abs]
  let η : C(Torus basis, ℝ) := ⟨fun x => ‖ψ x‖, ψ.continuous.norm⟩
  apply abs_vectorMeasureOneFormEval_le_integral W η
    (fun x => show 0 ≤ ‖ψ x‖ from norm_nonneg _) ω
  intro x
  change ‖ψ x • innerSL ℝ a‖ ≤ ‖ψ x‖
  rw [norm_smul, innerSL_apply_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) ha

/-- If an `L¹` density has a locally represented finite boundary, then its
distance-to-even-integers parity has the same local directional control. -/
theorem torusDensityParity_directionalVariationControlledOn_of_local_boundary
    (u : Lp ℝ 1 (latticeProbability basis))
    (W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure W.variation]
    {O : Set (Torus basis)} (hO : IsOpen O)
    (hLocal : ∀ ω : SmoothTorusOneForm basis,
      tsupport (fun x => ω.val x) ⊆ O →
        densityBoundaryTrace basis u ω = vectorMeasureOneFormEval W ω.val)
    (a : Plane) (ha : ‖a‖ ≤ 1) :
    TorusDirectionalVariationControlledOn (densityParity u)
      (clockwiseQuarterTurn a) W.variation O := by
  have hU := torusDirectionalVariationControlledOn_of_local_boundary u W hLocal a ha
  have hP := hU.comp_lipschitz hO (L1.integrable_coeFn u)
    lipschitzWith_densityParityValue densityParityValue_zero
  intro ψ hψ hψO
  have h := hP ψ hψ hψO
  calc
    ‖∫ x, densityParity u x * testDerivative ψ x (clockwiseQuarterTurn a)
        ∂latticeProbability basis‖ =
        ‖∫ x, (densityParityValue ∘ u) x *
          testDerivative ψ x (clockwiseQuarterTurn a) ∂latticeProbability basis‖ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [coeFn_densityParity u] with x hx
      rw [hx]
      rfl
    _ ≤ ∫ x, ‖ψ x‖ ∂W.variation := h

end MinMax.FlatTorus
