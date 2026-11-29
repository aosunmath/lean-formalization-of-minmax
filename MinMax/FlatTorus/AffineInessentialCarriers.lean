import MinMax.FlatTorus.AffineSupportedLoops
import MinMax.FlatTorus.MeasuredArcInessential
import MinMax.FlatTorus.PlanarRankedLoopFamilies

/-!
# Affine images of inessential carriers

Affine transport preserves the arc-generated group, length domination,
and vanishing on exact forms. Inessentiality follows by the inverse map.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis} {G : Type*} [Group G] (A : AffineTorusAction G basis)

private theorem finiteVariation_arcGenerated {H : Set (Torus basis)} {U : VectorMeasure (Torus basis) Plane}
    (h : ArcGeneratedMeasure H U) : IsFiniteMeasure U.variation := by
  induction h with
  | zero => simp only [VectorMeasure.variation_zero]; infer_instance
  | @arc x a c γ hx K hγ hinj _ =>
      constructor
      rw [variation_torusPathVectorMeasure_univ_eq_length_of_injOn x γ hx hγ hinj,
        ← eVariationOn_liftTorusPath basis x γ hx]
      exact (eVariationOn_planarPath_le (lipschitzWith_liftTorusPath basis x γ hx hγ)).trans_lt ENNReal.coe_lt_top
  | add _ _ hU hV =>
      let _ := hU
      let _ := hV
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  | neg _ hU =>
      rw [VectorMeasure.variation_neg]
      exact hU

/-- Affine transport maps the arc-generated group on a carrier to the
arc-generated group on its affine image. -/
theorem arcGeneratedMeasure_pushVectorMeasure (g : G) {H : Set (Torus basis)}
    {U : VectorMeasure (Torus basis) Plane} (hU : ArcGeneratedMeasure H U) :
    ArcGeneratedMeasure ((A.smulHomeomorph g) '' H) (A.pushVectorMeasure g U) := by
  let e := A.smulHomeomorph g
  have he : Isometry e := A.isometry_smul g
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  induction hU with
  | zero => rw [map_zero]; exact .zero
  | @arc x a c γ hx K hγ hinj hH =>
      let y := b + A.linear g x
      have hy : (y : Torus basis) = e a := by
        rw [← hx, show e = A.smulHomeomorph g from rfl, A.smul_homeomorph_lift g b hb]
        change ((b + A.linear g x : Plane) : Torus basis) = _
        rw [add_comm]
      rw [A.pushVectorMeasure_torusPathVectorMeasure_affineImage g b hb γ hx hy hγ]
      refine .arc y hy (K := K) ?_ (fun u hu v hv h => hinj hu hv (e.injective h)) ?_
      · change LipschitzWith K (e ∘ γ)
        simpa only [one_mul] using he.lipschitzWith.comp hγ
      · rintro _ ⟨t, ht⟩
        exact ⟨γ t, hH (mem_range_self t), ht⟩
  | add _ _ hU hV => rw [map_add]; exact .add hU hV
  | neg _ hU => rw [map_neg]; exact .neg hU

private theorem differentiable_affine_pullback (g : G) (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) :
    ∃ _ : ψ.comp (A.smulHomeomorph g : C(Torus basis, Torus basis)) ∈ differentiableTestAlgebra basis,
      let d : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
      (fun q => A.pullbackOneForm g d q) =
        testDerivative (ψ.comp (A.smulHomeomorph g : C(Torus basis, Torus basis))) := by
  let e := A.smulHomeomorph g
  let f := ψ.comp (e : C(Torus basis, Torus basis))
  let L := (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  have he (x : Plane) : e (x : Torus basis) = ((L x + b : Plane) : Torus basis) :=
    A.smul_homeomorph_lift g b hb x
  have hf : f ∈ differentiableTestAlgebra basis := by
    change ContDiff ℝ 1 (fun x : Plane => ψ (e (x : Torus basis)))
    simp_rw [he]
    have hψ' : ContDiff ℝ 1 (fun y : Plane => ψ (y : Torus basis)) := hψ
    exact hψ'.comp (L.contDiff.add contDiff_const)
  refine ⟨hf, ?_⟩
  funext q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  change (testDerivative ψ (e (x : Torus basis))).comp L = testDerivative f (x : Torus basis)
  rw [he, testDerivative_coe, testDerivative_coe]
  change (fderiv ℝ (fun y : Plane => ψ (y : Torus basis)) (L x + b)).comp L =
    fderiv ℝ (fun y : Plane => ψ (e (y : Torus basis))) x
  simp_rw [he]
  have hd := ((hasFDerivAt_testDerivative hψ (L x + b)).comp x (L.hasFDerivAt.add_const b)).fderiv
  rw [testDerivative_coe] at hd
  exact hd.symm

/-- Vanishing on exact forms is preserved by affine transport. -/
theorem pushVectorMeasure_annihilates_exact
    (g : G) (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
      vectorMeasureOneFormEval U (testDerivative ψ) = 0) :
    ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
      vectorMeasureOneFormEval (A.pushVectorMeasure g U) (testDerivative ψ) = 0 := by
  intro ψ hψ
  let d : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
  change vectorMeasureOneFormEval (A.pushVectorMeasure g U) d = 0
  obtain ⟨h, hd⟩ := A.differentiable_affine_pullback g ψ hψ
  rw [A.vectorMeasureOneFormEval_pushVectorMeasure]
  change vectorMeasureOneFormEval U (fun q => A.pullbackOneForm g d q) = 0
  rw [hd]
  exact hU _ h

/-- The length measure of an affine image is the pushforward of length. -/
theorem measurePreserving_hausdorff_affine (g : G) (d : ℝ) :
    MeasurePreserving (A.smulHomeomorph g) (μH[d] : Measure (Torus basis)) μH[d] := by
  let e : Torus basis ≃ᵢ Torus basis :=
    { (A.smulHomeomorph g).toEquiv with isometry_toFun := A.isometry_smul g }
  exact e.measurePreserving_hausdorffMeasure d

/-- Affine isometries preserve measurable inessentiality of a carrier. -/
theorem measuredArcInessential_image (g : G) {H : Set (Torus basis)} (hH : MeasuredArcInessential H) :
    MeasuredArcInessential ((A.smulHomeomorph g) '' H) := by
  intro U hU hDom hExact
  obtain ⟨n, hn⟩ := hDom
  let e := A.smulHomeomorph g
  let e' := A.smulHomeomorph g⁻¹
  let μ := (μH[1] : Measure (Torus basis))
  have hInv (x : Torus basis) : e' (e x) = x := by
    let _ := A.torusMulAction
    exact inv_smul_smul g x
  have hPre : e' ⁻¹' H = e '' H := by
    ext x
    constructor
    · intro hx
      exact ⟨e' x, hx, e'.injective (hInv (e' x))⟩
    · rintro ⟨y, hy, rfl⟩
      change e' (e y) ∈ H
      rwa [hInv]
  have hm := A.measurePreserving_hausdorff_affine g⁻¹ 1
  have hRes : (μ.restrict (e '' H)).map e' = μ.restrict H := by
    rw [← hPre]
    have he := e'.toMeasurableEquiv.restrict_map μ H
    change (μ.map e').restrict H = (μ.restrict (e' ⁻¹' H)).map e' at he
    rw [← he, hm.map_eq]
  let V := A.pushVectorMeasure g⁻¹ U
  have hV : ArcGeneratedMeasure (univ : Set (Torus basis)) V :=
    (A.arcGeneratedMeasure_pushVectorMeasure g⁻¹ hU).mono (subset_univ _)
  let _ := finiteVariation_arcGenerated hU
  have hVDom : V.variation ≤ (n : ℝ≥0∞) • μ.restrict H := by
    rw [show V.variation = U.variation.map e' from A.variation_pushVectorMeasure g⁻¹ U]
    have heD := Measure.map_mono hn e'.continuous.measurable
    rw [Measure.map_smul _ e'.continuous.measurable.aemeasurable, hRes] at heD
    exact heD
  have hVzero := hH V hV ⟨n, hVDom⟩ (A.pushVectorMeasure_annihilates_exact g⁻¹ U hExact)
  change A.pushVectorMeasure g⁻¹ U univ = 0 at hVzero
  rw [A.pushVectorMeasure_univ] at hVzero
  exact (A.linear g⁻¹).injective (hVzero.trans (A.linear g⁻¹).map_zero.symm)

/-- The canonical normalized signed area gains the determinant sign under
affine transport of an inessential carrier and its represented measure. -/
theorem exists_canonicalLoopFamilyArea_pushVectorMeasure (g : G) {H : Set (Torus basis)}
    (hL : (μH[1] : Measure (Torus basis)) H < ∞) (hI : MeasuredArcInessential H)
    {U : VectorMeasure (Torus basis) Plane}
    (hU : ∃ D : SupportedLoopFamily H, D.Represents U) :
    let H' := (A.smulHomeomorph g) '' H
    ∃ (hL' : (μH[1] : Measure (Torus basis)) H' < ∞) (hI' : MeasuredArcInessential H')
      (hU' : ∃ D : SupportedLoopFamily H', D.Represents (A.pushVectorMeasure g U)),
      canonicalLoopFamilyArea hL' hI'.arcInessential hU' =
        LinearMap.det (A.linear g).toLinearMap * canonicalLoopFamilyArea hL hI.arcInessential hU := by
  intro H'
  have hE : Isometry (A.smulHomeomorph g) := A.isometry_smul g
  have hL' : (μH[1] : Measure (Torus basis)) H' < ∞ := by
    change (μH[1] : Measure (Torus basis)) ((A.smulHomeomorph g) '' H) < ∞
    rwa [hE.hausdorffMeasure_image (Or.inl zero_le_one)]
  have hI' : MeasuredArcInessential H' := A.measuredArcInessential_image g hI
  obtain ⟨D, hD⟩ := hU
  have hD' := A.mapLoopFamily_represents g hD
  refine ⟨hL', hI', ⟨A.mapLoopFamily g D, hD'⟩, ?_⟩
  unfold canonicalLoopFamilyArea
  rw [canonicalLoopFamilyFilling_eq _ _ _ hD',
    canonicalLoopFamilyFilling_eq _ _ _ hD,
    A.integral_mapLoopFamily_filling g D hL hI.arcInessential hL' hI'.arcInessential, mul_div_assoc]

end MinMax.FlatTorus.AffineTorusAction
