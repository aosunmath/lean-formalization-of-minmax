import MinMax.FlatTorus.TorusDensityProjection

/-!
# Integer densities for projected parallelograms

Off the degenerate case, the linear parametrization carries the unit
square to an oriented planar parallelogram. Change of variables and
lattice periodization realize its torus integral by an integer density.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private noncomputable def parallelogramLinearMap (t z : Plane) : Plane →ₗ[ℝ] Plane where
  toFun x := x 0 • t + x 1 • z
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' r x := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

private theorem det_parallelogramLinearMap (t z : Plane) :
    LinearMap.det (parallelogramLinearMap t z) = parallelogramDet t z := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix e, Matrix.det_fin_two]
  have he (i j : Fin 2) :
      LinearMap.toMatrix e e (parallelogramLinearMap t z) i j = (![t, z] j) i := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    fin_cases j <;> simp [e, parallelogramLinearMap, EuclideanSpace.basisFun_apply]
  simp only [he, Matrix.cons_val_zero, Matrix.cons_val_one, parallelogramDet]
  ring

private noncomputable def rectangularCoordinates : (ℝ × ℝ) ≃ᵐ Plane :=
  (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem rectangularCoordinates_volume_preserving : MeasurePreserving rectangularCoordinates volume volume := by
  exact (PiLp.volume_preserving_toLp (ι := Fin 2)).comp (volume_preserving_piFinTwo (fun _ => ℝ)).symm

/-- The oriented projected parallelogram is represented by integration
against an integrable integer density on the flat torus. -/
theorem exists_projectedParallelogram_density (t z : Plane) :
    ∃ f : Torus basis → ℝ,
      Measurable f ∧ Integrable f (latticeArea basis) ∧ (∀ q, ∃ n : ℤ, f q = n) ∧
        ∀ ψ : C(Torus basis, ℝ), projectedParallelogramEval t z ψ =
          ∫ q, f q * ψ q ∂latticeArea basis := by
  let δ := parallelogramDet t z
  by_cases hδ : δ = 0
  · refine ⟨fun _ => 0, measurable_const, integrable_const _, fun _ => ⟨0, Int.cast_zero.symm⟩, fun ψ => ?_⟩
    simp [projectedParallelogramEval, show parallelogramDet t z = 0 from hδ]
  let L := parallelogramLinearMap t z
  have hL : LinearMap.det L ≠ 0 := by rw [det_parallelogramLinearMap]; exact hδ
  let e := (L.equivOfDetNeZero hL).toContinuousLinearEquiv.toHomeomorph
  let T := rectangularCoordinates.trans e.toMeasurableEquiv
  let K : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1
  let K' : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let S : Set Plane := T '' K
  have hS : MeasurableSet S := T.measurableEmbedding.measurableSet_image'
    (measurableSet_Ioc.prod measurableSet_Ioc)
  have hT (p : ℝ × ℝ) : T p = p.1 • t + p.2 • z := by
    rfl
  have hTc : Continuous T := by
    rw [show (T : (ℝ × ℝ) → Plane) = (fun p => p.1 • t + p.2 • z) from funext hT]
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  let k := ENNReal.ofReal |δ⁻¹|
  have hscaled : Measure.map T volume = k • (volume : Measure Plane) := by
    change Measure.map ((e : Plane → Plane) ∘ rectangularCoordinates) volume = _
    rw [← Measure.map_map e.continuous.measurable rectangularCoordinates.measurable,
      rectangularCoordinates_volume_preserving.map_eq]
    change Measure.map L volume = k • (volume : Measure Plane)
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL, det_parallelogramLinearMap]
  have hpres : MeasurePreserving T ((volume : Measure (ℝ × ℝ)).restrict K)
      (k • (volume : Measure Plane).restrict S) := by
    have hp : MeasurePreserving T volume (k • (volume : Measure Plane)) := ⟨T.measurable, hscaled⟩
    rw [← Measure.restrict_smul]
    exact hp.restrict_image_emb T.measurableEmbedding K
  let ε : ℤ := if 0 < δ then 1 else -1
  have hε : (ε : ℝ) = |δ⁻¹| * δ := by
    rcases lt_or_gt_of_ne hδ with hneg | hpos
    · have hInv : δ⁻¹ < 0 := inv_lt_zero.mpr hneg
      have hNot : ¬ 0 < δ := not_lt_of_ge hneg.le
      rw [abs_of_neg hInv, neg_mul, inv_mul_cancel₀ hδ]
      simp [ε, hNot]
    · rw [abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hδ]
      simp [ε, hpos]
  let F : Plane → ℝ := S.indicator fun _ => (ε : ℝ)
  have hF : Measurable F := measurable_const.indicator hS
  have hKsub : K ⊆ K' := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hFc : HasCompactSupport F := by
    have hC : IsCompact (T '' K') := (isCompact_Icc.prod isCompact_Icc).image hTc
    refine HasCompactSupport.of_support_subset_isCompact hC fun x hx => image_mono hKsub ?_
    by_contra! hout
    exact hx (indicator_of_notMem hout _)
  have hFbound (x : Plane) : ‖F x‖ ≤ ‖(ε : ℝ)‖ := by
    by_cases hx : x ∈ S <;> simp [F, hx]
  have hFint : Integrable F volume := (memLp_one_iff_integrable).mp
    (hFc.memLp_of_bound hF.aestronglyMeasurable ‖(ε : ℝ)‖ (Eventually.of_forall hFbound))
  refine ⟨projectPlanarDensity basis F, measurable_projectPlanarDensity basis hF,
    integrable_projectPlanarDensity basis hF hFc hFbound,
    projectPlanarDensity_integer basis hFc (fun x => ?_), fun ψ => ?_⟩
  · by_cases hx : x ∈ S
    · exact ⟨ε, indicator_of_mem hx _⟩
    · exact ⟨0, by simp [F, hx]⟩
  · rw [integral_projectPlanarDensity_mul basis hFint hF]
    let g (x : Plane) := ψ (x : Torus basis)
    have hg : Continuous g := ψ.continuous.comp QuotientAddGroup.continuous_mk
    have hInt : Integrable (fun p : ℝ × ℝ => δ * g (T p))
        (((volume : Measure ℝ).restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
      refine (integrable_const (‖δ‖ * ‖ψ‖)).mono'
        ((continuous_const.mul (hg.comp hTc)).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm _) (norm_nonneg _)
    calc
      projectedParallelogramEval t z ψ =
          ∫ p : ℝ × ℝ, δ * g (T p) ∂((volume : Measure (ℝ × ℝ)).restrict K) := by
        simp only [projectedParallelogramEval, intervalIntegral.integral_of_le zero_le_one]
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (integral_prod _ hInt).symm
      _ = ∫ x, δ * g x ∂(k • (volume : Measure Plane).restrict S) :=
        hpres.integral_comp T.measurableEmbedding (fun x => δ * g x)
      _ = (ε : ℝ) * ∫ x in S, g x ∂volume := by
        rw [integral_smul_measure, integral_const_mul, smul_eq_mul, ← mul_assoc]
        simp only [k, ENNReal.toReal_ofReal (abs_nonneg _), ← hε]
      _ = ∫ x : Plane, F x * ψ (x : Torus basis) := by
        rw [← integral_const_mul, ← integral_indicator hS]
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ S <;> simp [F, g, hx]

namespace AffineTorusAction

variable {G : Type*} [Group G] (A : AffineTorusAction G basis)

/-- An integer top-degree torus density realizes the signed area and the
boundary of the parallelogram used to compare affine reference loops. -/
theorem exists_integralDensity_of_affine_reference_displacement (g : G) {t : Plane}
    (ht : (t : Torus basis) = A.translation g) (z : lattice basis) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hL : A.linear g (z : Plane) = ε • (z : Plane)) :
    ∃ f : Torus basis → ℝ,
      Measurable f ∧ Integrable f (latticeArea basis) ∧ (∀ x, ∃ n : ℤ, f x = n) ∧
        (∫ x, f x ∂latticeArea basis) = -signedLatticeArea basis * detInBasis basis (z : Plane) t ∧
        ∀ (ω : ContinuousOneForm basis), ContDiff ℝ 1 (fun x : Plane => ω (x : Torus basis)) →
          (∫ x, f x * exteriorDerivativeCoefficient ω x ∂latticeArea basis) =
            ε * A.affineReferenceLoopEval g (z : Plane) ω - translatedReferenceLoopEval 0 (z : Plane) ω := by
  obtain ⟨f, hf, hfi, hInt, hEval⟩ := exists_projectedParallelogram_density (basis := basis) t (z : Plane)
  refine ⟨f, hf, hfi, hInt, ?_, fun ω hω => ?_⟩
  · have h := hEval (1 : C(Torus basis, ℝ))
    rw [projectedParallelogramEval_one_eq_neg_lattice_phase] at h
    simpa only [ContinuousMap.one_apply, mul_one] using h.symm
  · let d : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
      LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
    change (∫ x, f x * d x ∂latticeArea basis) = _
    rw [← hEval d]
    exact A.projectedParallelogramEval_exteriorDerivative_of_affine g ht z hε hL ω hω

end AffineTorusAction

end MinMax.FlatTorus
