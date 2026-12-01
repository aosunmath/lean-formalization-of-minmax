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

/-- The signed indicator of the image of a planar affine map. A map with
zero determinant gives the zero two-dimensional density. -/
noncomputable def planarAffineImageDensity (a t z : Plane) (K : Set (ℝ × ℝ)) : Plane → ℝ :=
  if parallelogramDet t z = 0 then 0 else
    ((fun p : ℝ × ℝ => a + (p.1 • t + p.2 • z)) '' K).indicator
      (fun _ => if 0 < parallelogramDet t z then 1 else -1)

/-- The signed indicator of an affine image integrates by change of
variables with the signed determinant. -/
theorem planarAffineImageDensity_spec (a t z : Plane) (K : Set (ℝ × ℝ))
    (hK : MeasurableSet K) (hKb : Bornology.IsBounded K) :
    let f := planarAffineImageDensity a t z K
    Measurable f ∧ Integrable f volume ∧ HasCompactSupport f ∧
      (∀ x, ∃ n : ℤ, f x = n) ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      (∫ x, ‖f x‖) = |parallelogramDet t z| * (volume K).toReal ∧
      Function.support f ⊆ (fun p : ℝ × ℝ => a + (p.1 • t + p.2 • z)) '' K ∧
      ∀ ψ : Plane → ℝ, (∫ x, f x * ψ x) =
        ∫ p in K, parallelogramDet t z * ψ (a + (p.1 • t + p.2 • z)) := by
  dsimp only
  let δ := parallelogramDet t z
  by_cases hδ : δ = 0
  · rw [planarAffineImageDensity, ite_eq_left (show parallelogramDet t z = 0 from hδ)]
    refine ⟨measurable_const, integrable_zero _ _ _, HasCompactSupport.zero, fun _ => ⟨0, by simp⟩,
      fun _ => by simp, ?_, ?_, fun ψ => ?_⟩ <;> simp [show parallelogramDet t z = 0 from hδ]
  let L := parallelogramLinearMap t z
  have hL : LinearMap.det L ≠ 0 := by rw [det_parallelogramLinearMap]; exact hδ
  let e := (L.equivOfDetNeZero hL).toContinuousLinearEquiv.toHomeomorph
  let A := Homeomorph.addLeft a
  let T := rectangularCoordinates.trans (e.toMeasurableEquiv.trans A.toMeasurableEquiv)
  let S : Set Plane := T '' K
  have hS : MeasurableSet S := T.measurableEmbedding.measurableSet_image' hK
  have hT (p : ℝ × ℝ) : T p = a + (p.1 • t + p.2 • z) := rfl
  have hTc : Continuous T := by
    rw [show (T : (ℝ × ℝ) → Plane) = (fun p => a + (p.1 • t + p.2 • z)) from funext hT]
    exact continuous_const.add ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
  let k := ENNReal.ofReal |δ⁻¹|
  have hlin : Measure.map (rectangularCoordinates.trans e.toMeasurableEquiv) volume = k • (volume : Measure Plane) := by
    change Measure.map ((e : Plane → Plane) ∘ rectangularCoordinates) volume = _
    rw [← Measure.map_map e.continuous.measurable rectangularCoordinates.measurable,
      rectangularCoordinates_volume_preserving.map_eq]
    change Measure.map L volume = k • (volume : Measure Plane)
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL, det_parallelogramLinearMap]
  have hscaled : Measure.map T volume = k • (volume : Measure Plane) := by
    change Measure.map ((A : Plane → Plane) ∘ (rectangularCoordinates.trans e.toMeasurableEquiv)) volume = _
    rw [← Measure.map_map A.continuous.measurable (rectangularCoordinates.trans e.toMeasurableEquiv).measurable,
      hlin, Measure.map_smul k A.continuous.measurable.aemeasurable]
    change k • Measure.map (a + ·) volume = _
    rw [(measurePreserving_add_left volume a).map_eq]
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
  have hFs : Function.support F ⊆ S := fun x hx => by
    by_contra! hout
    exact hx (indicator_of_notMem hout _)
  have hFc : HasCompactSupport F := by
    have hC : IsCompact (T '' closure K) := hKb.isCompact_closure.image hTc
    exact HasCompactSupport.of_support_subset_isCompact hC (hFs.trans (image_mono subset_closure))
  have hεnorm : ‖(ε : ℝ)‖ = 1 := by
    by_cases h : 0 < δ <;> simp [ε, h]
  have hFbound (x : Plane) : ‖F x‖ ≤ 1 := by
    by_cases hx : x ∈ S <;> simp [F, hx, hεnorm]
  have hFint : Integrable F volume := (memLp_one_iff_integrable).mp
    (hFc.memLp_of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall hFbound))
  have hEval (ψ : Plane → ℝ) : (∫ x, F x * ψ x) = ∫ p in K, δ * ψ (T p) := by
    calc
      _ = (ε : ℝ) * ∫ x in S, ψ x ∂volume := by
        rw [← integral_const_mul, ← integral_indicator hS]
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ S <;> simp [F, hx]
      _ = ∫ x, δ * ψ x ∂(k • (volume : Measure Plane).restrict S) := by
        rw [integral_smul_measure, integral_const_mul, smul_eq_mul, ← mul_assoc]
        simp only [k, ENNReal.toReal_ofReal (abs_nonneg _), ← hε]
      _ = _ := (hpres.integral_comp T.measurableEmbedding (fun x => δ * ψ x)).symm
  have hDef : planarAffineImageDensity a t z K = F := by
    rw [planarAffineImageDensity, ite_eq_right (show parallelogramDet t z ≠ 0 from hδ)]
    have hImage : (fun p : ℝ × ℝ => a + (p.1 • t + p.2 • z)) '' K = S :=
      congrArg (fun f : (ℝ × ℝ) → Plane => f '' K) (funext hT).symm
    rw [hImage]
    by_cases h : 0 < parallelogramDet t z
    · have h' : 0 < δ := h
      simp [F, ε, h, h']
    · have h' : ¬ 0 < δ := h
      simp [F, ε, h, h']
  rw [hDef]
  refine ⟨hF, hFint, hFc, fun x => ?_, hFbound, ?_, ?_, fun ψ => by simpa only [hT] using hEval ψ⟩
  · by_cases hx : x ∈ S
    · exact ⟨ε, indicator_of_mem hx _⟩
    · exact ⟨0, by simp [F, hx]⟩
  · have hsign (x : Plane) : ‖F x‖ = (ε : ℝ) * F x := by
      by_cases hx : x ∈ S
      · by_cases h : 0 < δ <;> simp [F, hx, ε, h]
      · simp [F, hx]
    have hεδ : (ε : ℝ) * δ = |δ| := by
      by_cases h : 0 < δ
      · simp [ε, h, abs_of_pos h]
      · simp [ε, h, abs_of_nonpos (le_of_not_gt h)]
    have hArea := hEval (fun _ => 1)
    simp only [mul_one, integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul] at hArea
    calc
      _ = (ε : ℝ) * ∫ x, F x := by simp_rw [hsign, integral_const_mul]
      _ = _ := by rw [hArea, mul_left_comm (ε : ℝ), hεδ, mul_comm]
  · simpa only [S, show (T : (ℝ × ℝ) → Plane) = _ from funext hT] using hFs

/-- A bounded measurable region swept by a plane affine map defines an
integer density carried by the image. Its mass is the absolute Jacobian
times the parameter area. -/
theorem exists_supported_planarDensity_of_affine_image (a t z : Plane) (K : Set (ℝ × ℝ))
    (hK : MeasurableSet K) (hKb : Bornology.IsBounded K) :
    ∃ f : Plane → ℝ, Measurable f ∧ Integrable f volume ∧ HasCompactSupport f ∧
      (∀ x, ∃ n : ℤ, f x = n) ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      (∫ x, ‖f x‖) = |parallelogramDet t z| * (volume K).toReal ∧
      Function.support f ⊆ (fun p : ℝ × ℝ => a + (p.1 • t + p.2 • z)) '' K ∧
      ∀ ψ : Plane → ℝ, (∫ x, f x * ψ x) =
        ∫ p in K, parallelogramDet t z * ψ (a + (p.1 • t + p.2 • z)) :=
  ⟨planarAffineImageDensity a t z K, planarAffineImageDensity_spec a t z K hK hKb⟩

/-- A bounded measurable region swept by a plane affine map defines an
integer density with mass equal to the absolute Jacobian times the area. -/
theorem exists_planarDensity_of_affine_image (a t z : Plane) (K : Set (ℝ × ℝ))
    (hK : MeasurableSet K) (hKb : Bornology.IsBounded K) :
    ∃ f : Plane → ℝ, Measurable f ∧ Integrable f volume ∧ HasCompactSupport f ∧
      (∀ x, ∃ n : ℤ, f x = n) ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      (∫ x, ‖f x‖) = |parallelogramDet t z| * (volume K).toReal ∧
      ∀ ψ : Plane → ℝ, (∫ x, f x * ψ x) =
        ∫ p in K, parallelogramDet t z * ψ (a + (p.1 • t + p.2 • z)) := by
  obtain ⟨f, hf, hfi, hfs, hz, hb, hm, _, he⟩ := exists_supported_planarDensity_of_affine_image a t z K hK hKb
  exact ⟨f, hf, hfi, hfs, hz, hb, hm, he⟩

/-- The oriented projected parallelogram is represented by an integer
torus density of mass at most the area of the planar parallelogram. -/
theorem exists_projectedParallelogram_density_with_mass_bound (t z : Plane) :
    ∃ f : Torus basis → ℝ,
      Measurable f ∧ Integrable f (latticeArea basis) ∧ (∀ q, ∃ n : ℤ, f q = n) ∧
        (∫ q, ‖f q‖ ∂latticeArea basis) ≤ |parallelogramDet t z| ∧
        ∀ ψ : C(Torus basis, ℝ), projectedParallelogramEval t z ψ =
          ∫ q, f q * ψ q ∂latticeArea basis := by
  let K : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1
  have hK : Bornology.IsBounded K := (isCompact_Icc.prod isCompact_Icc).isBounded.subset
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  obtain ⟨F, hF, hFint, hFc, hFintZ, hFbound, hMass, hEval⟩ :=
    exists_planarDensity_of_affine_image 0 t z K (measurableSet_Ioc.prod measurableSet_Ioc) hK
  have hKarea : (volume K).toReal = 1 := by
    simp [K, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  refine ⟨projectPlanarDensity basis F, measurable_projectPlanarDensity basis hF,
    integrable_projectPlanarDensity basis hF hFc hFbound, projectPlanarDensity_integer basis hFc hFintZ,
    (integral_norm_projectPlanarDensity_le_of_integrable basis hF hFint).trans_eq ?_,
    fun ψ => ?_⟩
  · rw [hMass, hKarea, mul_one]
  rw [integral_projectPlanarDensity_mul basis hFint hF, hEval]
  simp only [zero_add, projectedParallelogramEval, intervalIntegral.integral_of_le zero_le_one, K,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  let g (p : ℝ × ℝ) : ℝ := parallelogramDet t z * ψ ((p.1 • t + p.2 • z : Plane) : Torus basis)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hq : Continuous (fun p : ℝ × ℝ => (((p.1 • t + p.2 • z) : Plane) : Torus basis)) :=
    QuotientAddGroup.continuous_mk.comp
      ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
  have hInt : Integrable g (μ.prod μ) := by
    refine (integrable_const (‖parallelogramDet t z‖ * ‖ψ‖)).mono'
      ((continuous_const.mul (ψ.continuous.comp hq)).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    change ‖parallelogramDet t z * ψ ((p.1 • t + p.2 • z : Plane) : Torus basis)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm _) (norm_nonneg _)
  exact (integral_prod g hInt).symm

/-- The projected parallelogram pairs with continuous tests through an
integrable integer density on the flat torus. -/
theorem exists_projectedParallelogram_density (t z : Plane) :
    ∃ f : Torus basis → ℝ,
      Measurable f ∧ Integrable f (latticeArea basis) ∧ (∀ q, ∃ n : ℤ, f q = n) ∧
        ∀ ψ : C(Torus basis, ℝ), projectedParallelogramEval t z ψ =
          ∫ q, f q * ψ q ∂latticeArea basis := by
  obtain ⟨f, hf, hInt, hZ, _, hEval⟩ := exists_projectedParallelogram_density_with_mass_bound (basis := basis) t z
  exact ⟨f, hf, hInt, hZ, hEval⟩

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
