import MinMax.FlatTorus.AffinePerimeterSymmetry
import MinMax.FlatTorus.ParallelogramDensity
import MinMax.FlatTorus.TorusAreaTrace

/-!
# Affine transport of area densities and their boundaries

The exterior derivative of a pulled back one-form acquires the determinant
sign of the affine linear part. Hence the signed area density and its
distributional boundary transform by the geometric pushforward rule.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set Topology
open scoped InnerProductSpace

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private noncomputable def pullbackCovector (g : G) : (Plane →L[ℝ] ℝ) →L[ℝ] Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap

/-- Pull a one-form back along the affine symmetry in the flat torus trivialization. -/
noncomputable def pullbackOneForm (g : G) (ω : ContinuousOneForm basis) : ContinuousOneForm basis :=
  ⟨fun x => A.pullbackCovector g (ω (A.smulHomeomorph g x)),
    (A.pullbackCovector g).continuous.comp (ω.continuous.comp (A.smulHomeomorph g).continuous)⟩

theorem contDiff_pullbackOneForm (g : G) (ω : SmoothTorusOneForm basis) :
    ContDiff ℝ 1 (fun x : Plane => A.pullbackOneForm g ω.val (x : Torus basis)) := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  have he (x : Plane) : A.pullbackOneForm g ω.val (x : Torus basis) =
      A.pullbackCovector g (ω.val ((A.linear g x + t : Plane) : Torus basis)) :=
    congrArg (fun q => A.pullbackCovector g (ω.val q)) (A.smul_homeomorph_lift g t ht x)
  simp_rw [he]
  exact (A.pullbackCovector g).contDiff.comp
    (ω.property.comp ((A.linear g).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add contDiff_const))

/-- The pullback of a smooth test remains a smooth test. -/
noncomputable def pullbackSmoothOneForm (g : G) (ω : SmoothTorusOneForm basis) : SmoothTorusOneForm basis :=
  ⟨A.pullbackOneForm g ω.val, A.contDiff_pullbackOneForm g ω⟩

private theorem testDerivative_pullbackOneForm (g : G) (ω : SmoothTorusOneForm basis)
    (x : Torus basis) (v w : Plane) :
    testDerivative (A.pullbackOneForm g ω.val) x v w =
      testDerivative ω.val (A.smulHomeomorph g x) (A.linear g v) (A.linear g w) := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  have he (x : Plane) : A.pullbackOneForm g ω.val (x : Torus basis) =
      A.pullbackCovector g (ω.val ((A.linear g x + t : Plane) : Torus basis)) :=
    congrArg (fun q => A.pullbackCovector g (ω.val q)) (A.smul_homeomorph_lift g t ht x)
  rw [testDerivative_coe, A.smul_homeomorph_lift g t ht p]
  simp_rw [he]
  have hY := ((A.linear g).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := p)).add_const t
  have hF := (A.pullbackCovector g).hasFDerivAt.comp p
    ((hasFDerivAt_testDerivative ω.property (A.linear g p + t)).comp p hY)
  exact congrArg (fun D : Plane →L[ℝ] Plane →L[ℝ] ℝ => D v w) hF.fderiv

private theorem parallelogramDet_of_linear_images (L : Plane →ₗ[ℝ] Plane) :
    parallelogramDet (L (coordinateVector 0)) (L (coordinateVector 1)) = LinearMap.det L := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, parallelogramDet]
  have he (i j : Fin 2) :
      LinearMap.toMatrix b b L i j = L (coordinateVector j) i := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    change (L ((EuclideanSpace.basisFun (Fin 2) ℝ) j)) i = (L (coordinateVector j)) i
    rw [EuclideanSpace.basisFun_apply]
  rw [he, he, he, he]
  ring

/-- Exterior differentiation of the affine pullback multiplies the area
coefficient by the determinant of the linear part. -/
theorem exteriorDerivativeCoefficient_pullbackOneForm (g : G) (ω : SmoothTorusOneForm basis)
    (x : Torus basis) :
    exteriorDerivativeCoefficient (A.pullbackOneForm g ω.val) x =
      LinearMap.det (A.linear g).toLinearMap * exteriorDerivativeCoefficient ω.val (A.smulHomeomorph g x) := by
  simp only [exteriorDerivativeCoefficient, testDerivative_pullbackOneForm]
  rw [alternating_apply_eq_det]
  congr 1
  exact parallelogramDet_of_linear_images (A.linear g).toLinearMap

/-- The boundary action of a transported density is the pullback boundary
action with the sign dictated by the ambient orientation and density factor. -/
theorem integral_affine_density_boundary (g : G) (ω : SmoothTorusOneForm basis)
    (u : Torus basis → ℝ) (s : ℝ) :
    (∫ x, (s * u (A.smulHomeomorph g⁻¹ x)) * exteriorDerivativeCoefficient ω.val x ∂latticeArea basis) =
      (s * LinearMap.det (A.linear g).toLinearMap) *
        ∫ x, u x * exteriorDerivativeCoefficient (A.pullbackOneForm g ω.val) x ∂latticeArea basis := by
  let _ := A.torusMulAction
  have hInv (x : Torus basis) : A.smulHomeomorph g⁻¹ (A.smulHomeomorph g x) = x := inv_smul_smul g x
  have hmp : MeasurePreserving (A.smulHomeomorph g).toMeasurableEquiv
      (latticeArea basis) (latticeArea basis) := A.measurePreserving_flatArea_torusMulAction g
  have hi := hmp.integral_comp' (fun x => (s * u (A.smulHomeomorph g⁻¹ x)) * exteriorDerivativeCoefficient ω.val x)
  change (∫ x, (s * u (A.smulHomeomorph g⁻¹ (A.smulHomeomorph g x))) *
    exteriorDerivativeCoefficient ω.val (A.smulHomeomorph g x) ∂latticeArea basis) = _ at hi
  rw [← hi]
  let δ := LinearMap.det (A.linear g).toLinearMap
  have hδ : δ * δ = 1 := by
    rcases det_isometry_eq_one_or_neg_one (A.linear g) with h | h <;>
      change LinearMap.det (A.linear g).toLinearMap * LinearMap.det (A.linear g).toLinearMap = 1 <;> rw [h] <;> norm_num
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [hInv, exteriorDerivativeCoefficient_pullbackOneForm]
  change _ = (s * δ) * (u x * (δ * exteriorDerivativeCoefficient ω.val (A.smulHomeomorph g x)))
  ring_nf
  linear_combination s * u x * exteriorDerivativeCoefficient ω.val (A.smulHomeomorph g x) * hδ.symm

private theorem frequencyDirection_smul (a : ℝ) (z : Plane) :
    frequencyDirection basis (a • z) = a • frequencyDirection basis z := by
  rw [frequencyDirection, clockwiseQuarterTurn_smul, smul_comm]
  rfl

private theorem injective_frequencyDirection :
    Injective (frequencyDirection basis) := by
  intro v w h
  have h' : clockwiseQuarterTurn v = clockwiseQuarterTurn w :=
    smul_right_injective Plane (inv_ne_zero (signedLatticeArea_ne_zero basis)) h
  ext i
  fin_cases i
  · have he := congrArg (fun x : Plane => x 1) h'
    exact neg_injective he
  · exact congrArg (fun x : Plane => x 0) h'

/-- In frequency coordinates, a linear symmetry acts on the corresponding
primal directions with its determinant sign. -/
theorem linear_primal_direction_of_frequency_eigenvalue (g : G) (z : Plane) (s : ℝ)
    (h : A.linear g (frequencyDirection basis z) = s • frequencyDirection basis z) :
    A.linear g z = (s * LinearMap.det (A.linear g).toLinearMap) • z := by
  let L := A.linear g
  let δ := LinearMap.det L.toLinearMap
  have hMap : frequencyDirection basis (L z) = δ • L (frequencyDirection basis z) := by
    apply ext_inner_right ℝ
    intro y
    obtain ⟨w, rfl⟩ := L.surjective y
    rw [inner_frequencyDirection, real_inner_smul_left, L.inner_map_map, inner_frequencyDirection]
    exact detInBasis_map_map basis L.toLinearMap w z
  apply injective_frequencyDirection
  rw [hMap, h, frequencyDirection_smul, smul_smul, mul_comm]

private theorem translatedReferenceLoopEval_pullback (g : G) (z : Plane) (ω : ContinuousOneForm basis) :
    translatedReferenceLoopEval 0 z (A.pullbackOneForm g ω) = A.affineReferenceLoopEval g z ω := by
  simp only [translatedReferenceLoopEval, affineReferenceLoopEval, pullbackOneForm, pullbackCovector,
    ContinuousMap.coe_mk, zero_add, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply]
  rfl

private theorem parity_signed_add_even (n m : ℤ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ j : ℤ, s * (n : ℝ) + 2 * (m : ℝ) = j ∧
      densityParityValue (j : ℝ) = densityParityValue (n : ℝ) := by
  rcases hs with rfl | rfl
  · refine ⟨n + 2 * m, by push_cast; ring, ?_⟩
    simp only [densityParityValue_intCast]
    exact congrArg (fun k : ℤ => (k : ℝ)) (by omega)
  · refine ⟨-n + 2 * m, by push_cast; ring, ?_⟩
    simp only [densityParityValue_intCast]
    have hm : (-n + 2 * m) % 2 = n % 2 := by omega
    exact congrArg (fun k : ℤ => (k : ℝ)) hm

set_option maxHeartbeats 600000 in
/-- An affine image of an integral filling with invariant parity can be
corrected by twice the reference parallelogram. The corrected filling has
the signed affine boundary and the expected half-area phase. -/
theorem exists_affine_halfArea_density (g : G) {t : Plane}
    (ht : (t : Torus basis) = A.translation g) (z : lattice basis)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hFrequency : A.linear g (frequencyDirection basis (z : Plane)) = s • frequencyDirection basis (z : Plane))
    (U : SmoothTorusOneForm basis → ℝ)
    (u : Torus basis → ℝ) (hu : Integrable u (latticeArea basis))
    (hInt : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, u x = k)
    (hInvariant : ∀ᵐ x ∂latticeArea basis,
      densityParityValue (u (A.smulHomeomorph g⁻¹ x)) = densityParityValue (u x))
    (hbd : ∀ ω : SmoothTorusOneForm basis,
      (∫ x, u x * exteriorDerivativeCoefficient ω.val x ∂latticeArea basis) =
        U ω - 2 * translatedReferenceLoopEval 0 (z : Plane) ω.val) :
    ∃ v : Torus basis → ℝ, Integrable v (latticeArea basis) ∧
      (∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, v x = k) ∧
      (∀ᵐ x ∂latticeArea basis, densityParityValue (v x) = densityParityValue (u x)) ∧
      (∀ ω : SmoothTorusOneForm basis,
        (∫ x, v x * exteriorDerivativeCoefficient ω.val x ∂latticeArea basis) =
          (s * LinearMap.det (A.linear g).toLinearMap) * U (A.pullbackSmoothOneForm g ω) -
            2 * translatedReferenceLoopEval 0 (z : Plane) ω.val) ∧
      areaExp ((∫ x, v x ∂latticeProbability basis) / 2) =
        areaExp ((-signedLatticeArea basis * detInBasis basis (z : Plane) t) / |signedLatticeArea basis|) *
          areaExp (s * (∫ x, u x ∂latticeProbability basis) / 2) := by
  let ε := s * LinearMap.det (A.linear g).toLinearMap
  have hε : ε = 1 ∨ ε = -1 := by
    dsimp only [ε]
    rcases hs with h | h <;> rcases det_isometry_eq_one_or_neg_one (A.linear g) with hd | hd <;> simp [h, hd]
  have hL := A.linear_primal_direction_of_frequency_eigenvalue g (z : Plane) s hFrequency
  obtain ⟨b, _, hb, hIntB, hAreaB, hBoundaryB⟩ :=
    A.exists_integralDensity_of_affine_reference_displacement g ht z hε hL
  let μ := latticeArea basis
  let e := A.smulHomeomorph g⁻¹
  let f (x : Torus basis) := s * u (e x)
  let v (x : Torus basis) := f x + 2 * b x
  have hmpA : MeasurePreserving e.toMeasurableEquiv μ μ := A.measurePreserving_flatArea_torusMulAction g⁻¹
  have hmp : MeasurePreserving e.toMeasurableEquiv (latticeProbability basis) (latticeProbability basis) :=
    A.measurePreserving_torusMulAction g⁻¹
  have hf : Integrable f μ := (hmpA.integrable_comp_of_integrable hu).const_mul s
  have hv : Integrable v μ := hf.add (hb.const_mul 2)
  have hIntV : ∀ᵐ x ∂μ, ∃ k : ℤ, v x = k ∧ densityParityValue (v x) = densityParityValue (u x) := by
    filter_upwards [hmpA.quasiMeasurePreserving.ae hInt, hInvariant] with x ⟨n, hn⟩ hp
    obtain ⟨m, hm⟩ := hIntB x
    change u (e x) = (n : ℝ) at hn
    obtain ⟨j, hj, hparity⟩ := parity_signed_add_even n m s hs
    have he : v x = j := by simpa only [v, f, hn, hm] using hj
    refine ⟨j, he, ?_⟩
    rw [he, hparity, ← hn]
    exact hp
  refine ⟨v, hv, hIntV.mono (fun _ ⟨k, hk, _⟩ => ⟨k, hk⟩),
    hIntV.mono (fun _ ⟨_, _, hp⟩ => hp), ?_, ?_⟩
  · intro ω
    let d : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω.val,
      LatticePolygon.continuous_exteriorDerivativeCoefficient ω.val ω.property⟩
    have he : (∫ x, v x * d x ∂μ) = (∫ x, f x * d x ∂μ) + 2 * ∫ x, b x * d x ∂μ := by
      have hf' := integral_mul_continuousMap_integrable hf d
      have hb' := integral_mul_continuousMap_integrable hb d
      simp only [v, add_mul, mul_assoc]
      rw [integral_add hf' (hb'.const_mul 2), integral_const_mul]
    change (∫ x, v x * d x ∂μ) = _
    rw [he]
    have hF : (∫ x, f x * d x ∂μ) =
        ε * (U (A.pullbackSmoothOneForm g ω) - 2 * A.affineReferenceLoopEval g (z : Plane) ω.val) := by
      change (∫ x, (s * u (A.smulHomeomorph g⁻¹ x)) * exteriorDerivativeCoefficient ω.val x
        ∂latticeArea basis) = _
      rw [A.integral_affine_density_boundary g ω u s]
      change ε * (∫ x, u x * exteriorDerivativeCoefficient (A.pullbackSmoothOneForm g ω).val x ∂μ) = _
      rw [hbd, pullbackSmoothOneForm, A.translatedReferenceLoopEval_pullback]
    have hB := hBoundaryB ω.val ω.property
    change (∫ x, b x * d x ∂μ) = ε * A.affineReferenceLoopEval g (z : Plane) ω.val -
      translatedReferenceLoopEval 0 (z : Plane) ω.val at hB
    rw [hF, hB]
    ring
  · let π := latticeProbability basis
    have hArea : ENNReal.ofReal |signedLatticeArea basis| ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (abs_pos.mpr (signedLatticeArea_ne_zero basis))).ne'
    have hfπ : Integrable f π := (integrable_smul_measure hArea ENNReal.ofReal_ne_top).mp hf
    have hbπ : Integrable b π := (integrable_smul_measure hArea ENNReal.ofReal_ne_top).mp hb
    have hMeanF : (∫ x, f x ∂π) = s * ∫ x, u x ∂π := by
      simp only [f, integral_const_mul]
      exact congrArg (s * ·) (hmp.integral_comp' u)
    have hMeanB : (∫ x, b x ∂π) =
        (-signedLatticeArea basis * detInBasis basis (z : Plane) t) / |signedLatticeArea basis| := by
      rw [latticeArea, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at hAreaB
      apply (eq_div_iff (abs_ne_zero.mpr (signedLatticeArea_ne_zero basis))).mpr
      simpa only [π, mul_comm] using hAreaB
    have hMean : (∫ x, v x ∂π) / 2 = (∫ x, b x ∂π) + s * (∫ x, u x ∂π) / 2 := by
      change (∫ x, (f x + 2 * b x) ∂π) / 2 = _
      rw [integral_add hfπ (hbπ.const_mul 2), hMeanF, integral_const_mul]
      ring
    rw [hMean, areaExp_add, hMeanB]

end MinMax.FlatTorus.AffineTorusAction
