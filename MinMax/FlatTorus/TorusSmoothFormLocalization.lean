import MinMax.FlatTorus.TorusAreaTrace
import MinMax.FlatTorus.TorusLatticeReference

/-!
# Localizing smooth forms on the flat torus

A finite family of differentiable cutoffs with positive sum splits a
smooth periodic form into forms supported in a prescribed open cover.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology

variable {basis : LatticeBasis}

/-- A fixed finite subcover suffices to decompose every smooth one-form.
The supported summands have norm at most the norm of the original form. -/
theorem exists_uniform_sum_supported_smoothTorusOneForms (U : Torus basis → Set (Torus basis))
    (hOpen : ∀ q, IsOpen (U q)) (hMem : ∀ q, q ∈ U q) :
    ∃ s : Finset (Torus basis), ∀ ω : SmoothTorusOneForm basis,
      ∃ η : Torus basis → SmoothTorusOneForm basis,
        (∀ q ∈ s, tsupport (fun x => (η q).val x) ⊆ U q) ∧
        (∀ q ∈ s, ‖(η q).val‖ ≤ ‖ω.val‖) ∧ (∑ q ∈ s, (η q).val) = ω.val := by
  classical
  have hCut (q : Torus basis) := exists_differentiableCutoff (K := {q}) isCompact_singleton (hOpen q)
    (singleton_subset_iff.mpr (hMem q))
  choose χ hχ hSupport hOne hBounds using hCut
  let V (q : Torus basis) := {x | 0 < χ q x}
  have hVO (q : Torus basis) : IsOpen (V q) := isOpen_lt continuous_const (χ q).continuous
  have hVV : (univ : Set (Torus basis)) ⊆ ⋃ q, V q := by
    intro q _
    apply mem_iUnion.mpr
    refine ⟨q, ?_⟩
    have h := hOne q (mem_singleton q)
    change χ q q = 1 at h
    change 0 < χ q q
    rw [h]
    exact zero_lt_one
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVO hVV
  let B : C(Torus basis, ℝ) := ∑ q ∈ s, χ q
  have hPos (x : Torus basis) : 0 < B x := by
    have hx := mem_iUnion₂.mp (hs (mem_univ x))
    change 0 < (∑ q ∈ s, χ q) x
    rw [ContinuousMap.sum_apply]
    apply Finset.sum_pos' (fun q _ => (hBounds q x).1)
    obtain ⟨q, hq, hxq⟩ := hx
    exact ⟨q, Finset.mem_coe.mp hq, hxq⟩
  have hSmoothB : ContDiff ℝ 1 (fun p : Plane => B (p : Torus basis)) := by
    change B ∈ differentiableTestAlgebra basis
    exact Subalgebra.sum_mem _ (fun q _ => hχ q)
  refine ⟨s, fun ω => ?_⟩
  let η (q : Torus basis) : SmoothTorusOneForm basis :=
    ⟨⟨fun x => (χ q x / B x) • ω.val x,
      ((χ q).continuous.div B.continuous fun x => (hPos x).ne').smul ω.val.continuous⟩,
      ((show ContDiff ℝ 1 (fun p : Plane => χ q (p : Torus basis)) from hχ q).div hSmoothB
        (fun p => (hPos (p : Torus basis)).ne')).smul ω.property⟩
  refine ⟨η, fun q _ => ?_, ?_, ?_⟩
  · apply (closure_mono (s := Function.support (fun x => (η q).val x))
      (t := Function.support (fun x => χ q x)) ?_).trans (hSupport q)
    intro x hx
    by_contra! h
    have hZero : χ q x = 0 := by simpa only [Function.mem_support, ne_eq, not_not] using h
    exact hx (by simp [η, hZero])
  · intro q hq
    apply (ContinuousMap.norm_le _ (norm_nonneg ω.val)).mpr
    intro x
    have hχ_le : χ q x ≤ B x := by
      rw [show B x = (∑ r ∈ s, χ r x) from ContinuousMap.sum_apply s χ x]
      exact Finset.single_le_sum (fun r _ => (hBounds r x).1) hq
    have hχNonneg := (hBounds q x).1
    change ‖(χ q x / B x) • ω.val x‖ ≤ ‖ω.val‖
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hχNonneg (hPos x).le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (hPos x)).mpr hχ_le)).trans
      (ω.val.norm_coe_le_norm x)
  · apply ContinuousMap.ext
    intro x
    rw [ContinuousMap.sum_apply]
    change (∑ q ∈ s, (χ q x / B x) • ω.val x) = ω.val x
    rw [← Finset.sum_smul, ← Finset.sum_div]
    have hSum : (∑ q ∈ s, χ q x) = B x := (ContinuousMap.sum_apply s χ x).symm
    rw [hSum, div_self (hPos x).ne', one_smul]

/-- A smooth periodic one-form splits into tests supported in an open cover. -/
theorem exists_sum_supported_smoothTorusOneForms (U : Torus basis → Set (Torus basis))
    (hOpen : ∀ q, IsOpen (U q)) (hMem : ∀ q, q ∈ U q) (ω : SmoothTorusOneForm basis) :
    ∃ (s : Finset (Torus basis)) (η : Torus basis → SmoothTorusOneForm basis),
      (∀ q ∈ s, tsupport (fun x => (η q).val x) ⊆ U q) ∧ (∑ q ∈ s, (η q).val) = ω.val := by
  obtain ⟨s, h⟩ := exists_uniform_sum_supported_smoothTorusOneForms U hOpen hMem
  obtain ⟨η, hSupport, _, hSum⟩ := h ω
  exact ⟨s, η, hSupport, hSum⟩

private theorem exteriorDerivativeCoefficient_sum {ι : Type*} (s : Finset ι)
    (η : ι → SmoothTorusOneForm basis) (q : Torus basis) :
    exteriorDerivativeCoefficient (∑ i ∈ s, (η i).val) q =
      ∑ i ∈ s, exteriorDerivativeCoefficient (η i).val q := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hSum : (fun x : Plane => (∑ i ∈ s, (η i).val) (x : Torus basis)) =
      fun x : Plane => ∑ i ∈ s, (η i).val (x : Torus basis) := by
    funext x
    rw [ContinuousMap.sum_apply]
  simp only [exteriorDerivativeCoefficient, testDerivative_coe, hSum]
  rw [fderiv_fun_sum (fun i _ => ((η i).property.differentiable one_ne_zero) p)]
  simp only [sum_apply, Finset.sum_sub_distrib]

/-- A finite sum of one-forms gives the sum of their boundary evaluations. -/
theorem areaDensityBoundary_eq_sum_of_form_sum (u : Lp ℝ 1 (latticeArea basis))
    {ι : Type*} (s : Finset ι) (ω : SmoothTorusOneForm basis) (η : ι → SmoothTorusOneForm basis)
    (hSum : (∑ i ∈ s, (η i).val) = ω.val) :
    areaDensityBoundary ω.val ω.property u = ∑ i ∈ s, areaDensityBoundary (η i).val (η i).property u := by
  have hD (x : Torus basis) : exteriorDerivativeCoefficient ω.val x =
      ∑ i ∈ s, exteriorDerivativeCoefficient (η i).val x := by
    rw [← hSum, exteriorDerivativeCoefficient_sum]
  simp only [areaDensityBoundary_apply]
  have hI (i : ι) : Integrable (fun x => u x * exteriorDerivativeCoefficient (η i).val x)
      (latticeArea basis) := by
    let D : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient (η i).val,
      LatticePolygon.continuous_exteriorDerivativeCoefficient (η i).val (η i).property⟩
    exact integral_mul_continuousMap_integrable (L1.integrable_coeFn u) D
  rw [← integral_finsetSum s (fun i _ => hI i)]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hD, Finset.mul_sum])

private theorem integrable_form_eval_of_integrable_tangent {ν : Measure (Torus basis)}
    {T : Torus basis → Plane} (hT : Integrable T ν) (ω : ContinuousOneForm basis) :
    Integrable (fun q => ω q (T q)) ν := by
  apply (hT.norm.const_mul ‖ω‖).mono'
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (ω.continuous.aestronglyMeasurable.prodMk hT.aestronglyMeasurable)
  · exact Eventually.of_forall fun q => ((ω q).le_opNorm (T q)).trans
      (mul_le_mul_of_nonneg_right (ω.norm_coe_le_norm q) (norm_nonneg _))

set_option maxHeartbeats 600000 in
/-- A distributional boundary identity tested on a neighborhood of each
point holds on every smooth periodic one-form. -/
theorem areaDensityBoundary_add_tangent_eq_integral_of_local
    (u : Lp ℝ 1 (latticeArea basis)) (z : Plane) {ν : Measure (Torus basis)}
    {T : Torus basis → Plane} (hT : Integrable T ν)
    (hLocal : ∀ q : Torus basis, ∃ U : Set (Torus basis), IsOpen U ∧ q ∈ U ∧
      ∀ ω : SmoothTorusOneForm basis, tsupport (fun x => ω.val x) ⊆ U →
        areaDensityBoundary ω.val ω.property u + (∫ x, ω.val x z ∂latticeProbability basis) =
          ∫ x, ω.val x (T x) ∂ν) (ω : SmoothTorusOneForm basis) :
    areaDensityBoundary ω.val ω.property u + (∫ x, ω.val x z ∂latticeProbability basis) =
      ∫ x, ω.val x (T x) ∂ν := by
  classical
  choose U hOpen hMem hEq using hLocal
  obtain ⟨s, η, hSupport, hSum⟩ := exists_sum_supported_smoothTorusOneForms U hOpen hMem ω
  have hArea := areaDensityBoundary_eq_sum_of_form_sum u s ω η hSum
  have hConst : (∫ x, ω.val x z ∂latticeProbability basis) =
      ∑ i ∈ s, ∫ x, (η i).val x z ∂latticeProbability basis := by
    have hI (i : Torus basis) : Integrable (fun x => (η i).val x z) (latticeProbability basis) :=
      ((η i).val.continuous.clm_apply continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_finsetSum s (fun i _ => hI i)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [← hSum, ContinuousMap.sum_apply, sum_apply])
  have hRight : (∫ x, ω.val x (T x) ∂ν) = ∑ i ∈ s, ∫ x, (η i).val x (T x) ∂ν := by
    rw [← integral_finsetSum s (fun i _ => integrable_form_eval_of_integrable_tangent hT (η i).val)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [← hSum, ContinuousMap.sum_apply, sum_apply])
  rw [hArea, hConst, hRight, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => hEq i (η i) (hSupport i hi)

end MinMax.FlatTorus
