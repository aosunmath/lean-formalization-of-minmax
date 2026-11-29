import MinMax.FlatTorus.TorusReferenceFilling

/-!
# Additivity of lattice reference loops modulo integer boundaries

Projecting the triangle with ordered vertices `0`, `z`, `z + w`
relates the three reference loops. Collinear vectors give exact additivity.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

private theorem planeSegmentEval_lattice_translate (z w : lattice basis) (ω : ContinuousOneForm basis) :
    planeSegmentEval (z : Plane) ((z : Plane) + w) (fun p : Plane => ω (p : Torus basis)) =
      translatedReferenceLoopEval 0 (w : Plane) ω := by
  have hz : ((z : Plane) : Torus basis) = 0 :=
    (QuotientAddGroup.eq_zero_iff (N := (lattice basis).toAddSubgroup) (z : Plane)).mpr z.property
  simp only [planeSegmentEval, add_sub_cancel_left, translatedReferenceLoopEval, zero_add]
  apply intervalIntegral.integral_congr
  intro t _
  change ω ((((z : Plane) + t • (w : Plane)) : Plane) : Torus basis) w =
    ω ((t • (w : Plane) : Plane) : Torus basis) w
  rw [QuotientAddGroup.mk_add, hz, zero_add]

/-- The sum of two straight lattice references minus the reference of their
sum bounds the projected triangle, with mass at most its Euclidean area. -/
theorem exists_integralDensity_reference_add (z w : lattice basis) :
    ∃ U : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, U q = k) ∧
      ‖U‖ ≤ |parallelogramDet (z : Plane) (w : Plane)| / 2 ∧
      ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
        (∫ q, U q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
          translatedReferenceLoopEval 0 (z : Plane) ω + translatedReferenceLoopEval 0 (w : Plane) ω -
            translatedReferenceLoopEval 0 ((z : Plane) + w) ω := by
  obtain ⟨f, _, hf, _, hZ, hMass, hBd⟩ := exists_integral_planar_triangle_filling 0 (z : Plane) (w : Plane)
  let hLp := (memLp_one_iff_integrable).mpr hf
  let u := hLp.toLp f
  have hu : (⇑u : Plane → ℝ) =ᵐ[volume] f := hLp.coeFn_toLp
  refine ⟨projectPlanarDensityL1 basis u, ae_projectPlanarDensityL1_integer basis u
    (hu.mono fun p hp => hp ▸ hZ p), (norm_projectPlanarDensityL1_le basis u).trans ?_, fun ω hω => ?_⟩
  · rw [L1.norm_eq_integral_norm, integral_congr_ae (hu.mono fun _ hp => congrArg norm hp), hMass]
  · let ω₀ (p : Plane) := ω (p : Torus basis)
    let d : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
      LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
    have hD (p : Plane) : d (p : Torus basis) = planarExteriorDerivativeCoefficient ω₀ p := by
      simp only [d, ContinuousMap.coe_mk, exteriorDerivativeCoefficient, testDerivative_coe,
        planarExteriorDerivativeCoefficient, ω₀]
    change (∫ q, projectPlanarDensityL1 basis u q * d q ∂latticeArea basis) = _
    rw [integral_projectPlanarDensityL1_mul basis u d]
    simp_rw [hD]
    rw [integral_congr_ae (hu.mono fun p hp => congrArg (· * planarExteriorDerivativeCoefficient ω₀ p) hp),
      hBd ω₀ hω, zero_add, planeSegmentEval_lattice_translate z w]
    simp only [planeSegmentEval, translatedReferenceLoopEval, sub_zero, ω₀]

private theorem parallelogramDet_lattice_zsmul (z : lattice basis) (m n : ℤ) :
    parallelogramDet (↑(m • z) : Plane) (↑(n • z) : Plane) = 0 := by
  change parallelogramDet (m • (z : Plane)) (n • (z : Plane)) = 0
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  simp only [parallelogramDet, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Traversing the lattice vector `n • z` evaluates as `n` traversals of `z`. -/
theorem translatedReferenceLoopEval_origin_zsmul (z : lattice basis) (n : ℤ) (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
    translatedReferenceLoopEval 0 (↑(n • z) : Plane) ω = (n : ℝ) * translatedReferenceLoopEval 0 (z : Plane) ω := by
  let e : ℤ →+ ℝ :=
    { toFun m := translatedReferenceLoopEval 0 (↑(m • z) : Plane) ω
      map_zero' := by simp [translatedReferenceLoopEval]
      map_add' := fun m k => by
        obtain ⟨U, _, hMass, hBd⟩ := exists_integralDensity_reference_add (m • z) (k • z)
        have hU : U = 0 := by
          rw [parallelogramDet_lattice_zsmul z m k, abs_zero, zero_div] at hMass
          exact norm_le_zero_iff.mp hMass
        have hb := hBd ω hω
        have hZero : (∫ q, (0 : Lp ℝ 1 (latticeArea basis)) q * exteriorDerivativeCoefficient ω q
            ∂latticeArea basis) = 0 := by
          rw [integral_congr_ae ((Lp.coeFn_zero ℝ 1 (latticeArea basis)).mono fun q hq =>
            show (0 : Lp ℝ 1 (latticeArea basis)) q * exteriorDerivativeCoefficient ω q = (0 : ℝ) by
              rw [hq, Pi.zero_apply, zero_mul]), integral_zero]
        rw [hU, hZero] at hb
        have he := sub_eq_zero.mp hb.symm
        rw [add_zsmul]
        exact he.symm }
  have he := e.map_zsmul n (1 : ℤ)
  simpa only [smul_eq_mul, mul_one, one_smul, zsmul_eq_mul, e, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using he

/-- The linear reference action obtained from the two lattice basis loops. -/
noncomputable def latticeReferenceEval (z : Plane) (ω : ContinuousOneForm basis) : ℝ :=
  basis.repr z 0 * translatedReferenceLoopEval 0 (basis 0) ω +
    basis.repr z 1 * translatedReferenceLoopEval 0 (basis 1) ω

theorem latticeReferenceEval_add (z w : Plane) (ω : ContinuousOneForm basis) :
    latticeReferenceEval (z + w) ω = latticeReferenceEval z ω + latticeReferenceEval w ω := by
  simp only [latticeReferenceEval, map_add, Finsupp.add_apply, add_mul]
  ring

theorem continuous_latticeReferenceEval (ω : ContinuousOneForm basis) :
    Continuous (fun z : Plane => latticeReferenceEval z ω) :=
  ((basis.coord 0).continuous_of_finiteDimensional.mul continuous_const).add
    ((basis.coord 1).continuous_of_finiteDimensional.mul continuous_const)

/-- A straight reference of arbitrary lattice winding can be replaced by
the linear reference on the two basis loops using a single triangle. -/
theorem exists_integralDensity_latticeReference_sub_straight (z : lattice basis) :
    let a := basis.repr (z : Plane) 0 • basis 0
    let b := basis.repr (z : Plane) 1 • basis 1
    ∃ U : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, U q = k) ∧
      ‖U‖ ≤ ‖a‖ * ‖b‖ / 2 ∧
      ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
        (∫ q, U q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
          latticeReferenceEval (z : Plane) ω - translatedReferenceLoopEval 0 (z : Plane) ω := by
  let β : Module.Basis (Fin 2) ℤ (lattice basis) := basis.restrictScalars ℤ
  let a : lattice basis := β.repr z 0 • β 0
  let b : lattice basis := β.repr z 1 • β 1
  have hβ (i : Fin 2) : ((β.repr z i : ℤ) : ℝ) = basis.repr (z : Plane) i :=
    basis.restrictScalars_repr_apply ℤ z i
  have hbasis (i : Fin 2) : (β i : Plane) = basis i := basis.restrictScalars_apply ℤ i
  have hcomp (i : Fin 2) : (↑(β.repr z i • β i) : Plane) = basis.repr (z : Plane) i • basis i := by
    change β.repr z i • (β i : Plane) = _
    rw [← Int.cast_smul_eq_zsmul ℝ, hβ i, hbasis i]
  have hsum : (a : Plane) + b = (z : Plane) := congrArg Subtype.val
    ((Fin.sum_univ_two (fun i => β.repr z i • β i)).symm.trans (β.sum_repr z))
  obtain ⟨U, hInt, hMass, hBd⟩ := exists_integralDensity_reference_add a b
  refine ⟨U, hInt, ?_, fun ω hω => ?_⟩
  · have hm := hMass.trans (div_le_div_of_nonneg_right (abs_parallelogramDet_le (a : Plane) (b : Plane)) (by norm_num))
    simpa only [a, b, hcomp] using hm
  · rw [hBd ω hω, hsum]
    have he (i : Fin 2) : translatedReferenceLoopEval 0 (↑(β.repr z i • β i) : Plane) ω =
        basis.repr (z : Plane) i * translatedReferenceLoopEval 0 (basis i) ω := by
      calc
        _ = ((β.repr z i : ℤ) : ℝ) * translatedReferenceLoopEval 0 (↑(β i) : Plane) ω :=
          translatedReferenceLoopEval_origin_zsmul (β i) (β.repr z i) ω hω
        _ = _ := by rw [hβ i, hbasis i]
    rw [latticeReferenceEval, show (a : Plane) = ↑(β.repr z 0 • β 0) from rfl,
      show (b : Plane) = ↑(β.repr z 1 • β 1) from rfl, he 0, he 1]

/-- The distributional boundary on a given test, using unnormalized flat area. -/
noncomputable def areaDensityBoundary (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) : Lp ℝ 1 (latticeArea basis) →L[ℝ] ℝ :=
  let d : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
  integralAgainstBoundedTest (latticeArea basis) d d.continuous.aestronglyMeasurable
    (Eventually.of_forall d.norm_coe_le_norm)

theorem areaDensityBoundary_apply (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) (u : Lp ℝ 1 (latticeArea basis)) :
    areaDensityBoundary ω hω u = ∫ q, u q * exteriorDerivativeCoefficient ω q ∂latticeArea basis :=
  rfl

/-- Relative to the linear basis reference, every Lipschitz torus loop has
an integer filling bounded quadratically in length and linearly in the
distance of the chosen lift of its base point from the origin. -/
theorem exists_uniform_integralDensity_torusLoop_sub_latticeReference (basis : LatticeBasis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Plane) {a : Torus basis} (γ : Path a a) (hx : (x : Torus basis) = a)
      {K : ℝ≥0}, LipschitzWith K γ →
      let L := (eVariationOn γ univ).toReal
      ∃ U : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, U q = k) ∧
        ‖U‖ ≤ C * L ^ 2 + ‖x‖ * L ∧
        ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
          areaDensityBoundary ω hω U = vectorMeasureOneFormEval (torusPathVectorMeasure x γ hx) ω -
            latticeReferenceEval (torusPathVectorMeasure x γ hx univ) ω := by
  let c (i : Fin 2) : Plane →L[ℝ] ℝ := ⟨basis.coord i, (basis.coord i).continuous_of_finiteDimensional⟩
  let A (i : Fin 2) : ℝ := ‖c i‖ * ‖basis i‖
  have hA (i : Fin 2) : 0 ≤ A i := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨1 / 4 + A 0 * A 1 / 2, by positivity, ?_⟩
  intro x a γ hx K hγ
  let F := liftTorusPath basis x γ hx
  let L := (eVariationOn γ univ).toReal
  obtain ⟨hz, u, hui, hum, hub⟩ := exists_integralDensity_torusLoop_sub_translatedReference x γ hx hγ
  let z : lattice basis := ⟨F 1 - x, hz⟩
  obtain ⟨v, hvi, hvm, hvb⟩ := exists_integralDensity_translatedReference_sub_origin x z
  obtain ⟨w, hwi, hwm, hwb⟩ := exists_integralDensity_latticeReference_sub_straight z
  have hF := lipschitzWith_liftTorusPath basis x γ hx hγ
  have hFin : eVariationOn F univ ≠ ∞ := by
    rw [← ofReal_integral_planePathVelocity_norm_eq_length hF]
    exact ENNReal.ofReal_ne_top
  have hzL : ‖(z : Plane)‖ ≤ L := by
    have he := ENNReal.toReal_mono hFin (eVariationOn.edist_le F (mem_univ 1) (mem_univ 0))
    rw [← dist_edist, dist_eq_norm, show F 0 = x from liftTorusPath_zero basis x γ hx,
      eVariationOn_liftTorusPath basis x γ hx] at he
    exact he
  have hc (i : Fin 2) : ‖basis.repr (z : Plane) i • basis i‖ ≤ A i * L := by
    calc
      _ = ‖c i z‖ * ‖basis i‖ := norm_smul _ _
      _ ≤ (‖c i‖ * L) * ‖basis i‖ := mul_le_mul_of_nonneg_right
        (((c i).le_opNorm (z : Plane)).trans (mul_le_mul_of_nonneg_left hzL (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by dsimp [A]; ring
  refine ⟨u + v - w, ?_, ?_, ?_⟩
  · filter_upwards [hui, hvi, hwi, Lp.coeFn_add u v, Lp.coeFn_sub (u + v) w]
      with q ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ha hs
    exact ⟨i + j - k, by rw [hs, Pi.sub_apply, ha, Pi.add_apply, hi, hj, hk, Int.cast_sub, Int.cast_add]⟩
  · have hwL := hwm.trans (div_le_div_of_nonneg_right
      (mul_le_mul (hc 0) (hc 1) (norm_nonneg _) (mul_nonneg (hA 0) ENNReal.toReal_nonneg)) (by norm_num))
    calc
      ‖u + v - w‖ ≤ (‖u‖ + ‖v‖) + ‖w‖ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ L ^ 2 / 4 + ‖x‖ * L + (A 0 * L) * (A 1 * L) / 2 :=
        add_le_add (add_le_add hum (hvm.trans (mul_le_mul_of_nonneg_left hzL (norm_nonneg _)))) hwL
      _ = _ := by ring
  · intro ω hω
    rw [map_sub, map_add, areaDensityBoundary_apply ω hω u, areaDensityBoundary_apply ω hω v,
      areaDensityBoundary_apply ω hω w, hub ω hω, hvb ω hω, hwb ω hω,
      torusPathVectorMeasure_univ x γ hx hγ]
    change _ - translatedReferenceLoopEval x (z : Plane) ω + _ - _ =
      _ - latticeReferenceEval (z : Plane) ω
    ring

end MinMax.FlatTorus
