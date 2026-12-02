import MinMax.FlatTorus.TorusDensityRelaxation

/-!
# Integral densities of closed finite arc chains

The lift of an open arc is compared with the two straight endpoint
connectors and one lattice reference. The endpoint contributions cancel
for finite chains that vanish on exact forms.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

private theorem exists_projected_triangle_boundary_density (a t z : Plane) :
    ∃ u : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) ∧
      ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
        areaDensityBoundary ω hω u =
          translatedReferenceLoopEval a t ω + translatedReferenceLoopEval (a + t) z ω -
            translatedReferenceLoopEval a (t + z) ω := by
  obtain ⟨f, _, hfi, _, hZ, _, hBoundary⟩ := exists_integral_planar_triangle_filling a t z
  let hLp := (memLp_one_iff_integrable).mpr hfi
  let v := hLp.toLp f
  have hv : (⇑v : Plane → ℝ) =ᵐ[volume] f := hLp.coeFn_toLp
  refine ⟨projectPlanarDensityL1 basis v, ae_projectPlanarDensityL1_integer basis v
    (hv.mono fun p hp => hp ▸ hZ p), ?_⟩
  intro ω hω
  let ω₀ (p : Plane) := ω (p : Torus basis)
  let d : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
  have hD (p : Plane) : d (p : Torus basis) = planarExteriorDerivativeCoefficient ω₀ p := by
    simp only [d, ContinuousMap.coe_mk, exteriorDerivativeCoefficient, testDerivative_coe,
      planarExteriorDerivativeCoefficient, ω₀]
  rw [areaDensityBoundary_apply]
  change (∫ q, projectPlanarDensityL1 basis v q * d q ∂latticeArea basis) = _
  rw [integral_projectPlanarDensityL1_mul basis v d]
  simp_rw [hD]
  rw [integral_congr_ae (hv.mono fun p hp => congrArg (· * planarExteriorDerivativeCoefficient ω₀ p) hp),
    hBoundary ω₀ hω]
  simp only [planeSegmentEval, translatedReferenceLoopEval, add_sub_cancel_left, ω₀]
  rw [show a + t + z - a = t + z by abel]

private theorem translatedReferenceLoopEval_lattice_shift (z : lattice basis) (p : Plane)
    (ω : ContinuousOneForm basis) :
    translatedReferenceLoopEval (z : Plane) p ω = translatedReferenceLoopEval 0 p ω := by
  have hz : ((z : Plane) : Torus basis) = 0 :=
    (QuotientAddGroup.eq_zero_iff (N := (lattice basis).toAddSubgroup) (z : Plane)).mpr z.property
  unfold translatedReferenceLoopEval
  apply intervalIntegral.integral_congr
  intro t _
  change ω (((z : Plane) + t • p : Plane) : Torus basis) p = ω ((0 + t • p : Plane) : Torus basis) p
  rw [zero_add, QuotientAddGroup.mk_add, hz, zero_add]

private theorem exists_arc_density_relative_to_endpoints
    {a b : Torus basis} (γ : Path a b) (x p q : Plane)
    (hx : (x : Torus basis) = a) (hp : (p : Torus basis) = a) (hq : (q : Torus basis) = b)
    {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    ∃ z : lattice basis, torusPathVectorMeasure x γ hx univ = (z : Plane) + (q - p) ∧
      ∃ u : Lp ℝ 1 (latticeArea basis), (∀ᵐ s ∂latticeArea basis, ∃ k : ℤ, u s = k) ∧
        ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun w : Plane => ω (w : Torus basis))),
          areaDensityBoundary ω hω u =
            vectorMeasureOneFormEval (torusPathVectorMeasure x γ hx) ω - latticeReferenceEval (z : Plane) ω -
              (translatedReferenceLoopEval 0 q ω - translatedReferenceLoopEval 0 p ω) := by
  rw [torusPathVectorMeasure_eq_of_same_source x p γ hx hp]
  let y := liftTorusPath basis p γ hp 1
  have hyq : (y : Torus basis) = (q : Torus basis) := (coe_liftTorusPath_one basis p γ hp).trans hq.symm
  let z : lattice basis := ⟨y - q, QuotientAddGroup.eq_iff_sub_mem.mp hyq⟩
  have hzq : (z : Plane) + q = y := sub_add_cancel y q
  obtain ⟨u, hu, _, hU⟩ := exists_integralDensity_torusPath_sub_chord p γ hp hγ
  obtain ⟨v, hv, hV⟩ := exists_projected_triangle_boundary_density (basis := basis) 0 p (y - p)
  obtain ⟨w, hw, hW⟩ := exists_projected_triangle_boundary_density (basis := basis) 0 (z : Plane) q
  obtain ⟨r, hr, _, hR⟩ := exists_integralDensity_latticeReference_sub_straight z
  refine ⟨z, ?_, u + v - w - r, ?_, ?_⟩
  · rw [torusPathVectorMeasure_univ p γ hp hγ]
    change y - p = (z : Plane) + (q - p)
    rw [← hzq]
    abel
  · filter_upwards [hu, hv, hw, hr, Lp.coeFn_add u v, Lp.coeFn_sub (u + v) w, Lp.coeFn_sub (u + v - w) r]
      with s ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ hAdd hSub hSub'
    exact ⟨i + j - k - l, by
      rw [hSub', Pi.sub_apply, hSub, Pi.sub_apply, hAdd, Pi.add_apply, hi, hj, hk, hl,
        Int.cast_sub, Int.cast_sub, Int.cast_add]⟩
  · intro ω hω
    rw [map_sub, map_sub, map_add, areaDensityBoundary_apply ω hω u, areaDensityBoundary_apply ω hω r,
      hU ω hω, hV ω hω, hW ω hω, hR ω hω, zero_add, zero_add, add_sub_cancel, hzq,
      translatedReferenceLoopEval_lattice_shift z q ω]
    ring

/-- Evaluate a finite integer endpoint chain against a function into an additive group. -/
noncomputable def endpointEval {E : Type*} [AddCommGroup E] (w : Torus basis → E) :
    (Torus basis →₀ ℤ) →+ E :=
  Finsupp.liftAddHom fun x =>
    { toFun := fun k => k • w x
      map_zero' := zero_zsmul _
      map_add' := fun i j => add_zsmul _ i j }

@[simp] theorem endpointEval_single {E : Type*} [AddCommGroup E] (w : Torus basis → E)
    (x : Torus basis) (k : ℤ) : endpointEval w (Finsupp.single x k) = k • w x :=
  Finsupp.liftAddHom_apply_single _ x k

private theorem endpointChain_eq_zero_of_exact_tests (d : Torus basis →₀ ℤ)
    (h : ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis → endpointEval ψ d = 0) : d = 0 := by
  classical
  ext x
  by_cases hx : x ∈ d.support
  · let U := ((↑(d.support.erase x)) : Set (Torus basis))ᶜ
    have hOpen : IsOpen U := (Finset.finite_toSet _).isClosed.isOpen_compl
    have hxU : ({x} : Set (Torus basis)) ⊆ U := by simp [U]
    obtain ⟨χ, hχ, hSupport, hOne, _⟩ := exists_differentiableCutoff isCompact_singleton hOpen hxU
    have hχx : χ x = 1 := hOne (mem_singleton x)
    have hχZero (y : Torus basis) (hy : y ∈ d.support) (hyx : y ≠ x) : χ y = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hyχ
      exact hSupport hyχ (Finset.mem_erase.mpr ⟨hyx, hy⟩)
    have hValue := h χ hχ
    change (∑ y ∈ d.support, d y • χ y) = 0 at hValue
    rw [Finset.sum_eq_single x (fun y hy hyx => by rw [hχZero y hy hyx, zsmul_zero])
      (fun h => (h hx).elim), hχx, zsmul_eq_mul, mul_one] at hValue
    simpa only [Finsupp.coe_zero, Pi.zero_apply, Int.cast_eq_zero] using hValue
  · simpa only [Finsupp.coe_zero, Pi.zero_apply] using Finsupp.notMem_support_iff.mp hx

private theorem ArcGeneratedMeasure.exists_endpoint_chain
    {H : Set (Torus basis)} {U : VectorMeasure (Torus basis) Plane} (hU : ArcGeneratedMeasure H U)
    (p : Torus basis → Plane) (hp : ∀ x, (p x : Torus basis) = x) :
    ∃ (d : Torus basis →₀ ℤ) (z : lattice basis) (u : Lp ℝ 1 (latticeArea basis)),
      IsFiniteMeasure U.variation ∧ (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) ∧
      U univ = (z : Plane) + endpointEval p d ∧
      (∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
        vectorMeasureOneFormEval U (testDerivative ψ) = endpointEval ψ d) ∧
      ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun w : Plane => ω (w : Torus basis))),
        areaDensityBoundary ω hω u = vectorMeasureOneFormEval U ω - latticeReferenceEval (z : Plane) ω -
          endpointEval (fun x => translatedReferenceLoopEval 0 (p x) ω) d := by
  induction hU with
  | zero =>
    refine ⟨0, 0, 0, ?_, ?_, by simp, fun ψ _ => by simp, fun ω _ => by simp [latticeReferenceEval]⟩
    · rw [VectorMeasure.variation_zero]
      infer_instance
    · filter_upwards [Lp.coeFn_zero ℝ 1 (latticeArea basis)] with q hq
      exact ⟨0, by simpa only [Pi.zero_apply, Int.cast_zero] using hq⟩
  | @arc x a b γ hx K hγ hinj _ =>
    obtain ⟨z, hz, u, hu, hTrace⟩ := exists_arc_density_relative_to_endpoints γ x (p a) (p b) hx (hp a) (hp b) hγ
    refine ⟨Finsupp.single b 1 - Finsupp.single a 1, z, u, ?_, hu, ?_, ?_, ?_⟩
    · constructor
      rw [variation_torusPathVectorMeasure_univ_eq_length_of_injOn x γ hx hγ hinj,
        ← eVariationOn_liftTorusPath basis x γ hx,
        ← ofReal_integral_planePathVelocity_norm_eq_length (lipschitzWith_liftTorusPath basis x γ hx hγ)]
      exact ENNReal.ofReal_lt_top
    · simpa only [map_sub, endpointEval_single, one_zsmul] using hz
    · intro ψ hψ
      simpa only [map_sub, endpointEval_single, one_zsmul] using
        vectorMeasureOneFormEval_torusPath_exact x γ hx hγ ψ hψ
    · intro ω hω
      simpa only [map_sub, endpointEval_single, one_zsmul] using hTrace ω hω
  | @add A B _ _ ihA ihB =>
    obtain ⟨d, z, u, hFinA, hu, hz, hExactA, hEvalA⟩ := ihA
    obtain ⟨e, w, v, hFinB, hv, hw, hExactB, hEvalB⟩ := ihB
    let _ := hFinA
    let _ := hFinB
    refine ⟨d + e, z + w, u + v, isFiniteMeasure_of_le _ VectorMeasure.variation_add_le,
      ?_, ?_, ?_, ?_⟩
    · filter_upwards [hu, hv, Lp.coeFn_add u v] with q ⟨i, hi⟩ ⟨j, hj⟩ hq
      exact ⟨i + j, by rw [hq, Pi.add_apply, hi, hj, Int.cast_add]⟩
    · rw [add_apply, hz, hw, Submodule.coe_add, map_add]
      abel
    · intro ψ hψ
      let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
      have he : vectorMeasureOneFormEval (A + B) (testDerivative ψ) =
          vectorMeasureOneFormEval A (testDerivative ψ) + vectorMeasureOneFormEval B (testDerivative ψ) :=
        vectorMeasureOneFormEval_add A B ω.continuous.measurable ω.norm_coe_le_norm
      rw [he, hExactA ψ hψ, hExactB ψ hψ, map_add]
    · intro ω hω
      rw [map_add, hEvalA ω hω, hEvalB ω hω,
        vectorMeasureOneFormEval_add A B ω.continuous.measurable ω.norm_coe_le_norm,
        Submodule.coe_add, latticeReferenceEval_add, map_add]
      ring
  | @neg A _ ih =>
    obtain ⟨d, z, u, hFin, hu, hz, hExact, hEval⟩ := ih
    refine ⟨-d, -z, -u, VectorMeasure.variation_neg A ▸ hFin, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hu, Lp.coeFn_neg u] with q ⟨i, hi⟩ hq
      exact ⟨-i, by rw [hq, Pi.neg_apply, hi, Int.cast_neg]⟩
    · rw [neg_apply, hz, Submodule.coe_neg, map_neg, neg_add]
    · intro ψ hψ
      rw [vectorMeasureOneFormEval_neg, hExact ψ hψ, map_neg]
    · intro ω hω
      rw [map_neg, hEval ω hω, vectorMeasureOneFormEval_neg, Submodule.coe_neg, map_neg]
      simp only [latticeReferenceEval, map_neg, Finsupp.neg_apply, neg_mul]
      ring

/-- The finite oriented endpoint chain of an arc-generated measure is
uniquely determined by evaluation on exact forms. -/
theorem ArcGeneratedMeasure.existsUnique_endpoint_chain
    {H : Set (Torus basis)} {U : VectorMeasure (Torus basis) Plane} (hU : ArcGeneratedMeasure H U) :
    ∃! d : Torus basis →₀ ℤ, ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
      vectorMeasureOneFormEval U (testDerivative ψ) = endpointEval ψ d := by
  choose p hp using (show ∀ q : Torus basis, ∃ x : Plane, (x : Torus basis) = q from
    QuotientAddGroup.mk_surjective)
  obtain ⟨d, _, _, _, _, _, hExact, _⟩ := hU.exists_endpoint_chain p hp
  refine ⟨d, hExact, fun e he => sub_eq_zero.mp (endpointChain_eq_zero_of_exact_tests (e - d) ?_)⟩
  intro ψ hψ
  rw [map_sub, ← he ψ hψ, ← hExact ψ hψ, sub_self]

/-- Every arc-generated measure vanishing on exact forms has an integral
relative density and a lattice label. -/
theorem ArcGeneratedMeasure.exists_relativeDensity_of_closed
    {H : Set (Torus basis)} {U : VectorMeasure (Torus basis) Plane} (hU : ArcGeneratedMeasure H U)
    (hClosed : ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
      vectorMeasureOneFormEval U (testDerivative ψ) = 0) :
    IsFiniteMeasure U.variation ∧ ∃ z : lattice basis, U univ = (z : Plane) ∧
      ∃ u : Lp ℝ 1 (latticeArea basis), HasTorusRelativeDensity U u := by
  choose p hp using (show ∀ q : Torus basis, ∃ x : Plane, (x : Torus basis) = q from
    QuotientAddGroup.mk_surjective)
  obtain ⟨d, z, u, hFin, hu, hz, hExact, hEval⟩ := hU.exists_endpoint_chain p hp
  have hd : d = 0 := endpointChain_eq_zero_of_exact_tests d fun ψ hψ =>
    (hExact ψ hψ).symm.trans (hClosed ψ hψ)
  refine ⟨hFin, z, ?_, u, hu, ?_⟩
  · simpa only [hd, map_zero, add_zero] using hz
  · intro ω hω
    rw [show U univ = (z : Plane) by simpa only [hd, map_zero, add_zero] using hz]
    simpa only [hd, map_zero, sub_zero] using hEval ω hω

end MinMax.FlatTorus
