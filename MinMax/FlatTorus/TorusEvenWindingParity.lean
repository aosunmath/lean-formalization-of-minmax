import MinMax.FlatTorus.TorusParityMass
import MinMax.FlatTorus.TorusReferenceFilling

/-!
# Moving even winding references

Moving each basis loop changes the reference boundary by the boundary
of an integer strip. Even lattice coefficients preserve the density
parity while allowing the reference support to be moved away from a
given region.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private noncomputable abbrev ReferenceParameter := (volume : Measure ℝ).restrict (Ioc 0 1)

private def translatedLoopPoint (x z : Plane) (t : ℝ) : Torus basis :=
  ((x + t • z : Plane) : Torus basis)

private theorem continuous_translatedLoopPoint (x z : Plane) :
    Continuous (translatedLoopPoint (basis := basis) x z) :=
  QuotientAddGroup.continuous_mk.comp (continuous_const.add (continuous_id.smul continuous_const))

private noncomputable def translatedLoopParameter (x z : Plane) : Measure (Torus basis) :=
  ReferenceParameter.map (translatedLoopPoint x z)

private instance (x z : Plane) : IsFiniteMeasure (translatedLoopParameter (basis := basis) x z) := by
  unfold translatedLoopParameter
  let _ : IsFiniteMeasure ReferenceParameter := ⟨by simp [ReferenceParameter, Real.volume_Ioc]⟩
  infer_instance

private noncomputable def translatedLoopMeasure (x z : Plane) : VectorMeasure (Torus basis) Plane :=
  (translatedLoopParameter x z).withDensityᵥ (fun _ => z)

private instance (x z : Plane) : IsFiniteMeasure (translatedLoopMeasure (basis := basis) x z).variation := by
  unfold translatedLoopMeasure
  have h : Integrable (fun _ : Torus basis => z) (translatedLoopParameter x z) := integrable_const z
  rw [Measure.variation_withDensityᵥ h]
  exact isFiniteMeasure_withDensity (hasFiniteIntegral_iff_enorm.mp h.2).ne

private theorem translatedLoopMeasure_eval (x z : Plane) (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (translatedLoopMeasure x z) ω = translatedReferenceLoopEval x z ω := by
  have h : Integrable (fun _ : Torus basis => z) (translatedLoopParameter x z) := integrable_const z
  unfold translatedLoopMeasure
  rw [vectorMeasureOneFormEval_eq_integral_of_density measurable_const h rfl ω.continuous.measurable
    ω.norm_coe_le_norm]
  rw [translatedLoopParameter, integral_map (continuous_translatedLoopPoint x z).measurable.aemeasurable
    ((ω.continuous.clm_apply continuous_const).aestronglyMeasurable)]
  rw [translatedReferenceLoopEval, intervalIntegral.integral_of_le zero_le_one]
  rfl

private theorem translatedLoopMeasure_variation_compl_zero (x z : Plane) {S : Set (Torus basis)}
    (hS : MeasurableSet S) (hSupport : range (translatedLoopPoint x z) ⊆ S) :
    (translatedLoopMeasure x z).variation Sᶜ = 0 := by
  have h : Integrable (fun _ : Torus basis => z) (translatedLoopParameter x z) := integrable_const z
  rw [translatedLoopMeasure, Measure.variation_withDensityᵥ h, withDensity_apply _ hS.compl, lintegral_const]
  have hEmpty : translatedLoopPoint x z ⁻¹' Sᶜ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact ht (hSupport (mem_range_self t))
  have hμ : translatedLoopParameter x z Sᶜ = 0 := by
    rw [translatedLoopParameter, Measure.map_apply (continuous_translatedLoopPoint x z).measurable hS.compl,
      hEmpty, measure_empty]
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hμ, mul_zero]

private noncomputable def axesSupport (r : UnitAddCircle) : Set (Torus basis) :=
  {p | ((latticeCoordinateHomeomorph basis).symm p).1 = r ∨
    ((latticeCoordinateHomeomorph basis).symm p).2 = r}

private theorem isClosed_axesSupport (r : UnitAddCircle) : IsClosed (axesSupport (basis := basis) r) :=
  (isClosed_eq (continuous_fst.comp (latticeCoordinateHomeomorph basis).symm.continuous) continuous_const).union
    (isClosed_eq (continuous_snd.comp (latticeCoordinateHomeomorph basis).symm.continuous) continuous_const)

private theorem latticeCoordinateHomeomorph_symm_coe (s t : ℝ) :
    (latticeCoordinateHomeomorph basis).symm ((s • basis 0 + t • basis 1 : Plane) : Torus basis) =
      ((s : UnitAddCircle), (t : UnitAddCircle)) := by
  apply (latticeCoordinateHomeomorph basis).injective
  rw [Homeomorph.apply_symm_apply]
  change _ = latticeLine basis (latticeBasisVector basis 0) (s : UnitAddCircle) +
    latticeLine basis (latticeBasisVector basis 1) (t : UnitAddCircle)
  rw [latticeLine_coe, latticeLine_coe, ← QuotientAddGroup.mk_add]
  rfl

private theorem range_translatedLoopPoint_subset_axesSupport (r : ℝ) (i : Fin 2) :
    range (translatedLoopPoint (basis := basis) (r • basis 0 + r • basis 1) (basis i)) ⊆
      axesSupport (basis := basis) (r : UnitAddCircle) := by
  rintro _ ⟨t, rfl⟩
  fin_cases i
  · have h : (r • basis 0 + r • basis 1) + t • basis 0 = (r + t) • basis 0 + r • basis 1 := by
      rw [add_smul]
      abel
    right
    change ((latticeCoordinateHomeomorph basis).symm
      (((r • basis 0 + r • basis 1) + t • basis 0 : Plane) : Torus basis)).2 = _
    rw [h, latticeCoordinateHomeomorph_symm_coe]
  · have h : (r • basis 0 + r • basis 1) + t • basis 1 = r • basis 0 + (r + t) • basis 1 := by
      rw [add_smul]
      abel
    left
    change ((latticeCoordinateHomeomorph basis).symm
      (((r • basis 0 + r • basis 1) + t • basis 1 : Plane) : Torus basis)).1 = _
    rw [h, latticeCoordinateHomeomorph_symm_coe]

private noncomputable def shiftedReferenceMeasure (z : lattice basis) (r : ℝ) :
    VectorMeasure (Torus basis) Plane :=
  let x := r • basis 0 + r • basis 1
  let a := (basis.restrictScalars ℤ).repr z
  (2 * (a 0 : ℝ)) • translatedLoopMeasure x (basis 0) +
    (2 * (a 1 : ℝ)) • translatedLoopMeasure x (basis 1)

private instance (z : lattice basis) (r : ℝ) : IsFiniteMeasure (shiftedReferenceMeasure z r).variation := by
  dsimp only [shiftedReferenceMeasure]
  exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le

private theorem shiftedReferenceMeasure_eval (z : lattice basis) (r : ℝ) (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (shiftedReferenceMeasure z r) ω =
      2 * (((basis.restrictScalars ℤ).repr z 0 : ℝ) *
        translatedReferenceLoopEval (r • basis 0 + r • basis 1) (basis 0) ω +
      ((basis.restrictScalars ℤ).repr z 1 : ℝ) *
        translatedReferenceLoopEval (r • basis 0 + r • basis 1) (basis 1) ω) := by
  unfold shiftedReferenceMeasure
  rw [vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm,
    vectorMeasureOneFormEval_smul, vectorMeasureOneFormEval_smul, translatedLoopMeasure_eval, translatedLoopMeasure_eval]
  ring

/-- The reference action at an even lattice label is represented by a
finite sum of two oriented basis-loop measures. -/
theorem exists_vectorMeasure_latticeReference_of_even (z : lattice basis) :
    ∃ R : VectorMeasure (Torus basis) Plane, IsFiniteMeasure R.variation ∧
      ∀ ω : ContinuousOneForm basis,
        vectorMeasureOneFormEval R ω = latticeReferenceEval ((2 : ℝ) • (z : Plane)) ω := by
  refine ⟨shiftedReferenceMeasure z 0, inferInstance, fun ω => ?_⟩
  have hRepr (i : Fin 2) : (((basis.restrictScalars ℤ).repr z i : ℤ) : ℝ) =
      basis.repr (z : Plane) i :=
    basis.restrictScalars_repr_apply ℤ z i
  rw [shiftedReferenceMeasure_eval, latticeReferenceEval, map_smul]
  simp only [Finsupp.smul_apply, smul_eq_mul, zero_add, zero_smul, hRepr]
  ring

private theorem shiftedReferenceMeasure_variation_compl_zero (z : lattice basis) (r : ℝ) :
    (shiftedReferenceMeasure z r).variation (axesSupport (basis := basis) (r : UnitAddCircle))ᶜ = 0 := by
  have hS := (isClosed_axesSupport (basis := basis) (r : UnitAddCircle)).measurableSet
  have h (i : Fin 2) :=
    translatedLoopMeasure_variation_compl_zero (r • basis 0 + r • basis 1) (basis i) hS
      (range_translatedLoopPoint_subset_axesSupport r i)
  apply le_antisymm _ bot_le
  let V (i : Fin 2) : VectorMeasure (Torus basis) Plane :=
    (2 * ((basis.restrictScalars ℤ).repr z i : ℝ)) • translatedLoopMeasure (r • basis 0 + r • basis 1) (basis i)
  change (V 0 + V 1).variation _ ≤ 0
  have hLe : (V 0 + V 1).variation ≤ (V 0).variation + (V 1).variation := VectorMeasure.variation_add_le
  have he := Measure.le_iff'.mp hLe (axesSupport (basis := basis) (r : UnitAddCircle))ᶜ
  dsimp only [V] at he
  simp only [Measure.add_apply, VectorMeasure.variation_smul, Measure.smul_apply, h 0, h 1, smul_zero, add_zero] at he
  exact he

set_option maxHeartbeats 950000 in
private theorem exists_even_shiftedReferenceDensity (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] (z : lattice basis) (hz : U univ = (2 : ℝ) • (z : Plane))
    (u : Lp ℝ 1 (latticeArea basis)) (hu : HasTorusRelativeDensity U u) (r : ℝ) :
    ∃ v : Lp ℝ 1 (latticeArea basis), densityParity v = densityParity u ∧
      ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property v =
        vectorMeasureOneFormEval (U - shiftedReferenceMeasure z r) ω.val := by
  let x := r • basis 0 + r • basis 1
  let a := (basis.restrictScalars ℤ).repr z
  let e (i : Fin 2) := latticeBasisVector basis i
  obtain ⟨P₀, hp₀, -, hP₀⟩ := exists_integralDensity_translatedReference_sub_origin x (e 0)
  obtain ⟨P₁, hp₁, -, hP₁⟩ := exists_integralDensity_translatedReference_sub_origin x (e 1)
  let b : Lp ℝ 1 (latticeArea basis) := (a 0 : ℝ) • P₀ + (a 1 : ℝ) • P₁
  have hb : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, b q = k := by
    filter_upwards [hp₀, hp₁, Lp.coeFn_smul (a 0 : ℝ) P₀, Lp.coeFn_smul (a 1 : ℝ) P₁,
      Lp.coeFn_add ((a 0 : ℝ) • P₀) ((a 1 : ℝ) • P₁)] with q ⟨m, hm⟩ ⟨n, hn⟩ h₀ h₁ hSum
    refine ⟨a 0 * m + a 1 * n, ?_⟩
    change (((a 0 : ℝ) • P₀ + (a 1 : ℝ) • P₁) q) = _
    rw [hSum, Pi.add_apply, h₀, h₁, Pi.smul_apply, Pi.smul_apply, hm, hn, smul_eq_mul, smul_eq_mul]
    push_cast
    rfl
  let v := u - (2 : ℝ) • b
  have hParity : densityParity v = densityParity u := (densityParity_sub_two_smul u b hu.1 hb).2
  refine ⟨v, hParity, fun ω => ?_⟩
  have h₀ : areaDensityBoundary ω.val ω.property P₀ =
      translatedReferenceLoopEval x (basis 0) ω.val - translatedReferenceLoopEval 0 (basis 0) ω.val :=
    hP₀ ω.val ω.property
  have h₁ : areaDensityBoundary ω.val ω.property P₁ =
      translatedReferenceLoopEval x (basis 1) ω.val - translatedReferenceLoopEval 0 (basis 1) ω.val :=
    hP₁ ω.val ω.property
  have hRepr (i : Fin 2) : basis.repr (U univ) i = 2 * (a i : ℝ) := by
    rw [hz, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact congrArg (fun r : ℝ => 2 * r) (basis.restrictScalars_repr_apply ℤ z i).symm
  rw [show v = u - (2 : ℝ) • ((a 0 : ℝ) • P₀ + (a 1 : ℝ) • P₁) from rfl]
  rw [map_sub, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    h₀, h₁, hu.2 ω.val ω.property]
  let _ : IsFiniteMeasure (-(shiftedReferenceMeasure z r)).variation := by
    rw [VectorMeasure.variation_neg]
    infer_instance
  rw [sub_eq_add_neg U (shiftedReferenceMeasure z r),
    vectorMeasureOneFormEval_add _ _ ω.val.continuous.measurable ω.val.norm_coe_le_norm,
    vectorMeasureOneFormEval_neg, shiftedReferenceMeasure_eval, latticeReferenceEval, hRepr, hRepr]
  ring

private theorem restrict_eq_zero_of_variation_null (R : VectorMeasure (Torus basis) Plane)
    {S : Set (Torus basis)} (hS : MeasurableSet S) (hR : R.variation S = 0) : R.restrict S = 0 := by
  apply VectorMeasure.ext
  intro E hE
  rw [VectorMeasure.restrict_apply _ hS hE, zero_apply]
  apply enorm_eq_zero.mp
  apply le_antisymm _ bot_le
  exact (VectorMeasure.enorm_measure_le_variation R (E ∩ S)).trans
    ((measure_mono inter_subset_right).trans_eq hR)

private theorem axesSupport_three_inter_eq_empty :
    (axesSupport (basis := basis) ((0 : ℝ) : UnitAddCircle) ∩
      axesSupport (basis := basis) ((1 / 3 : ℝ) : UnitAddCircle)) ∩
        axesSupport (basis := basis) ((2 / 3 : ℝ) : UnitAddCircle) = ∅ := by
  have hI : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
  have hJ : (1 / 3 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
  have hK : (2 / 3 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
  have h₀₁ : ((0 : ℝ) : UnitAddCircle) ≠ ((1 / 3 : ℝ) : UnitAddCircle) :=
    fun h => (by norm_num : (0 : ℝ) ≠ 1 / 3) ((AddCircle.coe_eq_coe_iff_of_mem_Ico hI hJ).mp h)
  have h₀₂ : ((0 : ℝ) : UnitAddCircle) ≠ ((2 / 3 : ℝ) : UnitAddCircle) :=
    fun h => (by norm_num : (0 : ℝ) ≠ 2 / 3) ((AddCircle.coe_eq_coe_iff_of_mem_Ico hI hK).mp h)
  have h₁₂ : ((1 / 3 : ℝ) : UnitAddCircle) ≠ ((2 / 3 : ℝ) : UnitAddCircle) :=
    fun h => (by norm_num : (1 / 3 : ℝ) ≠ 2 / 3) ((AddCircle.coe_eq_coe_iff_of_mem_Ico hJ hK).mp h)
  apply eq_empty_iff_forall_notMem.mpr
  rintro p ⟨⟨h₀, h₁⟩, h₂⟩
  simp only [axesSupport, mem_ofPred_eq] at h₀ h₁ h₂
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> grind

set_option maxHeartbeats 1300000 in
private theorem mappedParityFilling_boundaryVariation_le_of_even_label
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : VectorMeasure (Torus basis) Plane →ₗ[ℝ] VectorMeasure (Torus basis) E)
    (hRestrict : ∀ (R : VectorMeasure (Torus basis) Plane) {S : Set (Torus basis)},
      MeasurableSet S → F (R.restrict S) = (F R).restrict S)
    (hParity : ∀ (u : Lp ℝ 1 (latticeArea basis)) (U W : VectorMeasure (Torus basis) Plane)
      [IsFiniteMeasure U.variation] [IsFiniteMeasure W.variation],
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val) →
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (densityParity u) =
        vectorMeasureOneFormEval W ω.val) → (F W).variation ≤ (F U).variation)
    (U W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] [IsFiniteMeasure W.variation]
    (z : lattice basis) (hz : U univ = (2 : ℝ) • (z : Plane))
    (f : IndicatorFilling (latticeArea basis))
    (hU : HasTorusDensityParity U (IndicatorFilling.project (latticeArea basis) f))
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val) : (F W).variation ≤ (F U).variation := by
  obtain ⟨u, hu, hσ⟩ := hU
  have hDom (r : ℝ) :
      (F W).variation.restrict (axesSupport (basis := basis) (r : UnitAddCircle))ᶜ ≤
        (F U).variation.restrict (axesSupport (basis := basis) (r : UnitAddCircle))ᶜ := by
    let S := axesSupport (basis := basis) (r : UnitAddCircle)
    have hS := (isClosed_axesSupport (basis := basis) (r : UnitAddCircle)).measurableSet.compl
    let R := shiftedReferenceMeasure z r
    obtain ⟨v, hP, hv⟩ := exists_even_shiftedReferenceDensity U z hz u hu r
    let _ : IsFiniteMeasure (U - R).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have hLe : (F W).variation ≤ (F (U - R)).variation := by
      rcases (IndicatorFilling.project_eq_iff (latticeArea basis)).mp hσ with he | he
      · apply hParity v (U - R) W hv
        intro ω
        rw [hP, show densityParity u = f.val from congrArg Subtype.val he, hW ω]
      · let _ : IsFiniteMeasure (-W).variation := by rw [VectorMeasure.variation_neg]; infer_instance
        have hNeg : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (densityParity v) =
            vectorMeasureOneFormEval (-W) ω.val := by
          intro ω
          rw [hP, show densityParity u = (IndicatorFilling.complement (latticeArea basis) f).val from
            congrArg Subtype.val he, areaDensityBoundary_complement f ω, hW ω, vectorMeasureOneFormEval_neg]
        simpa only [map_neg, VectorMeasure.variation_neg] using hParity v (U - R) (-W) hv hNeg
    have hZero : R.restrict Sᶜ = 0 :=
      restrict_eq_zero_of_variation_null R hS (shiftedReferenceMeasure_variation_compl_zero z r)
    have hEq : (F (U - R)).variation.restrict Sᶜ = (F U).variation.restrict Sᶜ := by
      rw [← VectorMeasure.variation_restrict hS, ← VectorMeasure.variation_restrict hS,
        ← hRestrict (U - R) hS, VectorMeasure.restrict_sub, hZero, sub_zero, hRestrict U hS]
    exact (Measure.restrict_mono (le_refl Sᶜ) hLe).trans_eq hEq
  let S₀ := axesSupport (basis := basis) ((0 : ℝ) : UnitAddCircle)
  let S₁ := axesSupport (basis := basis) ((1 / 3 : ℝ) : UnitAddCircle)
  let S₂ := axesSupport (basis := basis) ((2 / 3 : ℝ) : UnitAddCircle)
  have hS₀ : MeasurableSet S₀ := (isClosed_axesSupport _).measurableSet
  have hS₁ : MeasurableSet S₁ := (isClosed_axesSupport _).measurableSet
  have hCovered : (S₀ ∩ S₁) ⊆ S₂ᶜ := by
    intro p hp h₂
    have he : p ∈ (S₀ ∩ S₁) ∩ S₂ := ⟨hp, h₂⟩
    rw [show (S₀ ∩ S₁) ∩ S₂ = ∅ from axesSupport_three_inter_eq_empty] at he
    exact he
  have hSub (r : ℝ) (E : Set (Torus basis)) (hE : MeasurableSet E)
      (h : E ⊆ (axesSupport (basis := basis) (r : UnitAddCircle))ᶜ) :
      (F W).variation E ≤ (F U).variation E := by
    have he := Measure.le_iff.mp (hDom r) E hE
    rwa [Measure.restrict_apply hE, Measure.restrict_apply hE, inter_eq_left.mpr h] at he
  apply Measure.le_iff.mpr
  intro E hE
  have h₀ := hSub 0 (E \ S₀) (hE.diff hS₀) (sdiff_subset_compl _ _)
  have h₁ := hSub (1 / 3) ((E ∩ S₀) \ S₁) ((hE.inter hS₀).diff hS₁) (sdiff_subset_compl _ _)
  have h₂ := hSub (2 / 3) ((E ∩ S₀) ∩ S₁) ((hE.inter hS₀).inter hS₁)
    ((show (E ∩ S₀) ∩ S₁ ⊆ S₀ ∩ S₁ from fun _ h => ⟨h.1.2, h.2⟩).trans hCovered)
  calc
    (F W).variation E = (F W).variation ((E ∩ S₀) ∩ S₁) + (F W).variation ((E ∩ S₀) \ S₁) + (F W).variation (E \ S₀) := by
      rw [measure_inter_add_sdiff _ hS₁, measure_inter_add_sdiff _ hS₀]
    _ ≤ (F U).variation ((E ∩ S₀) ∩ S₁) + (F U).variation ((E ∩ S₀) \ S₁) + (F U).variation (E \ S₀) :=
      add_le_add (add_le_add h₂ h₁) h₀
    _ = (F U).variation E := by rw [measure_inter_add_sdiff _ hS₁, measure_inter_add_sdiff _ hS₀]

/-- At any even winding, the boundary variation of the parity filling is
dominated by the variation of a finite-mass representative of its class. -/
theorem parityFilling_boundaryVariation_le_of_even_label (U W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure W.variation]
    (z : lattice basis) (hz : U univ = (2 : ℝ) • (z : Plane))
    (f : IndicatorFilling (latticeArea basis))
    (hU : HasTorusDensityParity U (IndicatorFilling.project (latticeArea basis) f))
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val) : W.variation ≤ U.variation :=
  mappedParityFilling_boundaryVariation_le_of_even_label LinearMap.id (fun _ _ _ => rfl)
    torusAreaDensityParityBoundary_variation_le U W z hz f hU hW

/-- At any even winding, parity also contracts the variation of each
scalar projection of the representative. -/
theorem parityFilling_projectionVariation_le_of_even_label (U W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure W.variation]
    (z : lattice basis) (hz : U univ = (2 : ℝ) • (z : Plane))
    (f : IndicatorFilling (latticeArea basis))
    (hU : HasTorusDensityParity U (IndicatorFilling.project (latticeArea basis) f))
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val) (a : Plane) :
    (vectorMeasureProjection a W).variation ≤ (vectorMeasureProjection a U).variation :=
  mappedParityFilling_boundaryVariation_le_of_even_label (vectorMeasureProjection a)
    (vectorMeasureProjection_restrict a) (fun u U W _ _ hU hW =>
      torusAreaDensityParityBoundary_projectionVariation_le u U W hU hW a) U W z hz f hU hW

/-- The sharp lower mass bound for any representative at even winding. -/
theorem parityFilling_boundaryMass_le_of_even_label (U W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure W.variation]
    (z : lattice basis) (hz : U univ = (2 : ℝ) • (z : Plane))
    (f : IndicatorFilling (latticeArea basis))
    (hU : HasTorusDensityParity U (IndicatorFilling.project (latticeArea basis) f))
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val) : W.variation.real univ ≤ U.variation.real univ :=
  ENNReal.toReal_mono (measure_ne_top U.variation univ)
    (Measure.le_iff'.mp (parityFilling_boundaryVariation_le_of_even_label U W z hz f hU hW) univ)

/-- Each filling of a parity class represented at even winding has a
finite vector-measure boundary dominated by the representative. -/
theorem exists_parityFilling_boundary_of_even_label (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] (z : lattice basis) (hz : U univ = (2 : ℝ) • (z : Plane))
    (f : IndicatorFilling (latticeArea basis))
    (hU : HasTorusDensityParity U (IndicatorFilling.project (latticeArea basis) f)) :
    ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
        vectorMeasureOneFormEval W ω.val) ∧ W.variation ≤ U.variation := by
  obtain ⟨u, hu, hσ⟩ := hU
  obtain ⟨v, hP, hv⟩ := exists_even_shiftedReferenceDensity U z hz u hu 0
  let R := shiftedReferenceMeasure z 0
  let _ : IsFiniteMeasure (U - R).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  obtain ⟨V, hVfin, hV, -⟩ := exists_torusAreaDensityParityBoundary_variation_le v (U - R) hv
  let _ := hVfin
  have hW : ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
      ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
        vectorMeasureOneFormEval W ω.val := by
    rcases (IndicatorFilling.project_eq_iff (latticeArea basis)).mp hσ with he | he
    · refine ⟨V, hVfin, fun ω => ?_⟩
      rw [← hV ω, hP]
      exact congrArg (areaDensityBoundary ω.val ω.property) (congrArg Subtype.val he).symm
    · have hFin : IsFiniteMeasure (-V).variation := by rw [VectorMeasure.variation_neg]; exact hVfin
      refine ⟨-V, hFin, fun ω => ?_⟩
      rw [vectorMeasureOneFormEval_neg, ← hV ω, hP,
        show densityParity u = (IndicatorFilling.complement (latticeArea basis) f).val from congrArg Subtype.val he,
        areaDensityBoundary_complement f ω, neg_neg]
  obtain ⟨W, hWfin, hW⟩ := hW
  let _ := hWfin
  exact ⟨W, hWfin, hW, parityFilling_boundaryVariation_le_of_even_label U W z hz f ⟨u, hu, hσ⟩ hW⟩

end MinMax.FlatTorus
