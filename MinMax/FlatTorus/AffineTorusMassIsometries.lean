import MinMax.FlatTorus.AffineDensityRepresentatives
import MinMax.FlatTorus.IndicatorMassMetric

/-!
# Affine isometries of the torus mass space

Unsigned affine transport preserves indicator fillings, complementation,
symmetric difference, and distributional perimeter.  It therefore descends to
an action by isometries on finite-perimeter indicator classes modulo complement.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Unsigned affine transport of an indicator filling. -/
noncomputable def transportIndicatorFilling (g : G)
    (f : IndicatorFilling (latticeArea basis)) : IndicatorFilling (latticeArea basis) :=
  ⟨A.transportDensity g 1 f.val, by
    have hmp := A.measurePreserving_flatArea_torusMulAction g⁻¹
    filter_upwards [A.ae_transportDensity g 1 f.val,
      hmp.quasiMeasurePreserving.ae f.property] with x hx h01
    rw [hx, one_mul]
    exact h01⟩

@[simp] theorem transportIndicatorFilling_val (g : G)
    (f : IndicatorFilling (latticeArea basis)) :
    (A.transportIndicatorFilling g f).val = A.transportDensity g 1 f.val := rfl

private theorem indicator_complement_ae (f : IndicatorFilling (latticeArea basis)) :
    (IndicatorFilling.complement (latticeArea basis) f).val =ᵐ[latticeArea basis]
      fun x => 1 - f.val x := by
  let one := Lp.const 1 (latticeArea basis) (1 : ℝ)
  filter_upwards [Lp.coeFn_sub one f.val,
    Lp.coeFn_const (p := 1) (μ := latticeArea basis) (1 : ℝ)] with x hx hOne
  change (one - f.val) x = 1 - f.val x
  rw [hx, Pi.sub_apply]
  change ((Lp.const 1 (latticeArea basis) (1 : ℝ) : Lp ℝ 1 (latticeArea basis)) x) -
    f.val x = 1 - f.val x
  rw [hOne]
  rfl

/-- Affine transport commutes with indicator complementation. -/
theorem transportIndicatorFilling_complement (g : G)
    (f : IndicatorFilling (latticeArea basis)) :
    A.transportIndicatorFilling g (IndicatorFilling.complement (latticeArea basis) f) =
      IndicatorFilling.complement (latticeArea basis) (A.transportIndicatorFilling g f) := by
  apply Subtype.ext
  apply Lp.ext
  have hmp := A.measurePreserving_flatArea_torusMulAction g⁻¹
  filter_upwards [A.ae_transportDensity g 1
      (IndicatorFilling.complement (latticeArea basis) f).val,
    A.ae_transportDensity g 1 f.val,
    hmp.quasiMeasurePreserving.ae (indicator_complement_ae f),
    indicator_complement_ae (A.transportIndicatorFilling g f)] with x hLeft hTrans hSource hTarget
  change (A.transportDensity g 1 (IndicatorFilling.complement (latticeArea basis) f).val) x =
    (IndicatorFilling.complement (latticeArea basis) (A.transportIndicatorFilling g f)).val x
  have hTrans' : (A.transportIndicatorFilling g f).val x =
      f.val (A.smulHomeomorph g⁻¹ x) := hTrans.trans (one_mul _)
  calc
    _ = (IndicatorFilling.complement (latticeArea basis) f).val
        (A.smulHomeomorph g⁻¹ x) := hLeft.trans (one_mul _)
    _ = 1 - f.val (A.smulHomeomorph g⁻¹ x) := hSource
    _ = 1 - (A.transportIndicatorFilling g f).val x :=
      congrArg (fun r : ℝ => 1 - r) hTrans'.symm
    _ = _ := hTarget.symm

/-- Affine transport commutes with parity symmetric difference. -/
theorem transportIndicatorFilling_symmetricDifference (g : G)
    (f h : IndicatorFilling (latticeArea basis)) :
    torusFillingSymmetricDifference (A.transportIndicatorFilling g f)
        (A.transportIndicatorFilling g h) =
      A.transportIndicatorFilling g (torusFillingSymmetricDifference f h) := by
  apply Subtype.ext
  apply Lp.ext
  have hmp := A.measurePreserving_flatArea_torusMulAction g⁻¹
  filter_upwards [coeFn_densityParity
      ((A.transportIndicatorFilling g f).val - (A.transportIndicatorFilling g h).val),
    Lp.coeFn_sub (A.transportIndicatorFilling g f).val
      (A.transportIndicatorFilling g h).val,
    A.ae_transportDensity g 1 f.val, A.ae_transportDensity g 1 h.val,
    A.ae_transportDensity g 1 (torusFillingSymmetricDifference f h).val,
    hmp.quasiMeasurePreserving.ae (coeFn_densityParity (f.val - h.val)),
    hmp.quasiMeasurePreserving.ae (Lp.coeFn_sub f.val h.val)] with
      x hLeft hSub hF hH hRight hParity hSourceSub
  change densityParity ((A.transportIndicatorFilling g f).val -
      (A.transportIndicatorFilling g h).val) x =
    (A.transportDensity g 1 (densityParity (f.val - h.val))) x
  rw [hLeft, hSub]
  have hF' : (A.transportIndicatorFilling g f).val x =
      f.val (A.smulHomeomorph g⁻¹ x) := hF.trans (one_mul _)
  have hH' : (A.transportIndicatorFilling g h).val x =
      h.val (A.smulHomeomorph g⁻¹ x) := hH.trans (one_mul _)
  have hRight' : (A.transportDensity g 1 (densityParity (f.val - h.val))) x =
      1 * densityParity (f.val - h.val) (A.smulHomeomorph g⁻¹ x) := hRight
  have hParity' : densityParity (f.val - h.val) (A.smulHomeomorph g⁻¹ x) =
      densityParityValue ((f.val - h.val) (A.smulHomeomorph g⁻¹ x)) := hParity
  have hSourceSub' : (f.val - h.val) (A.smulHomeomorph g⁻¹ x) =
      (fun y => f.val y - h.val y) (A.smulHomeomorph g⁻¹ x) := hSourceSub
  rw [hRight', one_mul, hParity', hSourceSub']
  change densityParityValue ((A.transportIndicatorFilling g f).val x -
      (A.transportIndicatorFilling g h).val x) =
    densityParityValue (f.val (A.smulHomeomorph g⁻¹ x) -
      h.val (A.smulHomeomorph g⁻¹ x))
  rw [hF', hH']

/-- Transport by the identity fixes every indicator filling. -/
@[simp] theorem transportIndicatorFilling_one
    (f : IndicatorFilling (latticeArea basis)) : A.transportIndicatorFilling 1 f = f := by
  apply Subtype.ext
  apply Lp.ext
  let _ := A.torusMulAction
  filter_upwards [A.ae_transportDensity 1 1 f.val] with x hx
  change (A.transportDensity 1 1 f.val) x = f.val x
  rw [hx, one_mul]
  change f.val ((1 : G)⁻¹ • x) = f.val x
  simp

/-- Unsigned indicator transport satisfies the affine action law. -/
theorem transportIndicatorFilling_mul (g h : G)
    (f : IndicatorFilling (latticeArea basis)) :
    A.transportIndicatorFilling (g * h) f =
      A.transportIndicatorFilling g (A.transportIndicatorFilling h f) := by
  apply Subtype.ext
  apply Lp.ext
  let _ := A.torusMulAction
  have hmp := A.measurePreserving_flatArea_torusMulAction g⁻¹
  filter_upwards [A.ae_transportDensity (g * h) 1 f.val,
    A.ae_transportDensity g 1 (A.transportIndicatorFilling h f).val,
    hmp.quasiMeasurePreserving.ae (A.ae_transportDensity h 1 f.val)] with x hGH hG hH
  change (A.transportDensity (g * h) 1 f.val) x =
    (A.transportDensity g 1 (A.transportDensity h 1 f.val)) x
  have hG' : (A.transportDensity g 1 (A.transportDensity h 1 f.val)) x =
      1 * (A.transportIndicatorFilling h f).val (A.smulHomeomorph g⁻¹ x) := hG
  have hH' : (A.transportIndicatorFilling h f).val (A.smulHomeomorph g⁻¹ x) =
      f.val (A.smulHomeomorph h⁻¹ (A.smulHomeomorph g⁻¹ x)) := hH.trans (one_mul _)
  rw [hGH, hG', hH', one_mul, one_mul]
  change f.val ((g * h)⁻¹ • x) = f.val (h⁻¹ • g⁻¹ • x)
  rw [mul_inv_rev, mul_smul]

private theorem torusAreaDensityPerimeter_transportIndicatorFilling_of_ne_top
    (g : G) (f : IndicatorFilling (latticeArea basis))
    (hf : torusAreaDensityPerimeter f.val ≠ ∞) :
    torusAreaDensityPerimeter (A.transportIndicatorFilling g f).val =
      torusAreaDensityPerimeter f.val := by
  obtain ⟨U, hUfin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff f.val).mp hf
  let _ := hUfin
  let δ := LinearMap.det (A.linear g).toLinearMap
  let W := δ • A.pushVectorMeasure g U
  let _ : IsFiniteMeasure (A.pushVectorMeasure g U).variation :=
    A.finiteVariation_pushVectorMeasure g U
  let _ : IsFiniteMeasure W.variation := by
    change IsFiniteMeasure (δ • A.pushVectorMeasure g U).variation
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hW (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property (A.transportIndicatorFilling g f).val =
        vectorMeasureOneFormEval W ω.val := by
    change areaDensityBoundary ω.val ω.property (A.transportDensity g 1 f.val) = _
    rw [A.transportDensity_boundary, one_mul, hU (A.pullbackSmoothOneForm g ω),
      vectorMeasureOneFormEval_smul, A.vectorMeasureOneFormEval_pushVectorMeasure]
    rfl
  rw [torusAreaDensityPerimeter_eq_variation_univ _ W hW,
    torusAreaDensityPerimeter_eq_variation_univ _ U hU]
  change (δ • A.pushVectorMeasure g U).variation univ = U.variation univ
  rw [VectorMeasure.variation_smul, A.variation_pushVectorMeasure,
    Measure.smul_apply, Measure.map_apply (A.smulHomeomorph g).continuous.measurable
      MeasurableSet.univ, preimage_univ]
  rcases det_isometry_eq_one_or_neg_one (A.linear g) with h | h <;> simp [δ, h]

/-- Every affine torus isometry preserves the perimeter of an indicator filling. -/
theorem torusAreaDensityPerimeter_transportIndicatorFilling (g : G)
    (f : IndicatorFilling (latticeArea basis)) :
    torusAreaDensityPerimeter (A.transportIndicatorFilling g f).val =
      torusAreaDensityPerimeter f.val := by
  by_cases hf : torusAreaDensityPerimeter f.val ≠ ∞
  · exact A.torusAreaDensityPerimeter_transportIndicatorFilling_of_ne_top g f hf
  · have hfTop : torusAreaDensityPerimeter f.val = ∞ := not_ne_iff.mp hf
    have hTransTop : torusAreaDensityPerimeter (A.transportIndicatorFilling g f).val = ∞ := by
      by_contra hFinite
      have hBack := A.torusAreaDensityPerimeter_transportIndicatorFilling_of_ne_top
        g⁻¹ (A.transportIndicatorFilling g f) hFinite
      rw [← A.transportIndicatorFilling_mul, inv_mul_cancel,
        A.transportIndicatorFilling_one] at hBack
      exact hf (by rw [hBack]; exact hFinite)
    rw [hfTop, hTransTop]

/-- Affine transport preserves the finite-perimeter property. -/
theorem transportIndicatorFilling_perimeter_ne_top_iff (g : G)
    (f : IndicatorFilling (latticeArea basis)) :
    torusAreaDensityPerimeter (A.transportIndicatorFilling g f).val ≠ ∞ ↔
      torusAreaDensityPerimeter f.val ≠ ∞ := by
  rw [A.torusAreaDensityPerimeter_transportIndicatorFilling]

/-- Symmetric-difference boundary mass is invariant under simultaneous affine transport. -/
theorem torusFillingMassCost_transportIndicatorFilling (g : G)
    (f h : IndicatorFilling (latticeArea basis)) :
    torusFillingMassCost (A.transportIndicatorFilling g f)
        (A.transportIndicatorFilling g h) = torusFillingMassCost f h := by
  change torusAreaDensityPerimeter
      (torusFillingSymmetricDifference (A.transportIndicatorFilling g f)
        (A.transportIndicatorFilling g h)).val =
    torusAreaDensityPerimeter (torusFillingSymmetricDifference f h).val
  rw [A.transportIndicatorFilling_symmetricDifference,
    A.torusAreaDensityPerimeter_transportIndicatorFilling]

/-- Affine transport on indicator complement classes. -/
noncomputable def transportIndicatorComplementClass (g : G) :
    IndicatorFilling.ComplementQuotient (latticeArea basis) →
      IndicatorFilling.ComplementQuotient (latticeArea basis) :=
  Quotient.lift
    (fun f => IndicatorFilling.project (latticeArea basis) (A.transportIndicatorFilling g f))
    (fun f h r => by
      apply (IndicatorFilling.project_eq_iff (latticeArea basis)).mpr
      rcases (IndicatorFilling.project_eq_iff (latticeArea basis)).mp (Quotient.sound r) with e | e
      · exact Or.inl (congrArg (A.transportIndicatorFilling g) e)
      · exact Or.inr (congrArg (A.transportIndicatorFilling g) e |>.trans
          (A.transportIndicatorFilling_complement g h)))

@[simp] theorem transportIndicatorComplementClass_project (g : G)
    (f : IndicatorFilling (latticeArea basis)) :
    A.transportIndicatorComplementClass g (IndicatorFilling.project (latticeArea basis) f) =
      IndicatorFilling.project (latticeArea basis) (A.transportIndicatorFilling g f) := rfl

/-- Perimeter of a complement class is invariant under affine transport. -/
theorem torusIndicatorClassPerimeter_transportIndicatorComplementClass (g : G)
    (a : IndicatorFilling.ComplementQuotient (latticeArea basis)) :
    torusIndicatorClassPerimeter (A.transportIndicatorComplementClass g a) =
      torusIndicatorClassPerimeter a := by
  induction a using Quotient.inductionOn with
  | _ f =>
      change torusAreaDensityPerimeter (A.transportIndicatorFilling g f).val =
        torusAreaDensityPerimeter f.val
      exact A.torusAreaDensityPerimeter_transportIndicatorFilling g f

/-- Affine transport of a finite-perimeter complement class. -/
noncomputable def transportFinitePerimeterIndicatorClass (g : G)
    (a : FinitePerimeterIndicatorClass basis) : FinitePerimeterIndicatorClass basis :=
  ⟨A.transportIndicatorComplementClass g a.val, by
    rw [A.torusIndicatorClassPerimeter_transportIndicatorComplementClass]
    exact a.property⟩

@[simp] theorem transportFinitePerimeterIndicatorClass_val (g : G)
    (a : FinitePerimeterIndicatorClass basis) :
    (A.transportFinitePerimeterIndicatorClass g a).val =
      A.transportIndicatorComplementClass g a.val := rfl

@[simp] theorem transportFinitePerimeterIndicatorClass_project (g : G)
    (f : FinitePerimeterFilling basis) :
    A.transportFinitePerimeterIndicatorClass g (finitePerimeterIndicatorClass f) =
      ⟨IndicatorFilling.project (latticeArea basis) (A.transportIndicatorFilling g f.val),
        A.transportIndicatorFilling_perimeter_ne_top_iff g f.val |>.mpr f.property⟩ := by
  apply FinitePerimeterIndicatorClass.ext
  rfl

@[simp] theorem transportIndicatorComplementClass_one
    (a : IndicatorFilling.ComplementQuotient (latticeArea basis)) :
    A.transportIndicatorComplementClass 1 a = a := by
  induction a using Quotient.inductionOn with
  | _ f =>
      change IndicatorFilling.project (latticeArea basis)
          (A.transportIndicatorFilling 1 f) =
        IndicatorFilling.project (latticeArea basis) f
      rw [A.transportIndicatorFilling_one]

theorem transportIndicatorComplementClass_mul (g h : G)
    (a : IndicatorFilling.ComplementQuotient (latticeArea basis)) :
    A.transportIndicatorComplementClass (g * h) a =
      A.transportIndicatorComplementClass g (A.transportIndicatorComplementClass h a) := by
  induction a using Quotient.inductionOn with
  | _ f =>
      change IndicatorFilling.project (latticeArea basis)
          (A.transportIndicatorFilling (g * h) f) =
        IndicatorFilling.project (latticeArea basis)
          (A.transportIndicatorFilling g (A.transportIndicatorFilling h f))
      rw [A.transportIndicatorFilling_mul]

@[simp] theorem transportFinitePerimeterIndicatorClass_one
    (a : FinitePerimeterIndicatorClass basis) :
    A.transportFinitePerimeterIndicatorClass 1 a = a := by
  apply FinitePerimeterIndicatorClass.ext
  exact A.transportIndicatorComplementClass_one a.val

theorem transportFinitePerimeterIndicatorClass_mul (g h : G)
    (a : FinitePerimeterIndicatorClass basis) :
    A.transportFinitePerimeterIndicatorClass (g * h) a =
      A.transportFinitePerimeterIndicatorClass g
        (A.transportFinitePerimeterIndicatorClass h a) := by
  apply FinitePerimeterIndicatorClass.ext
  exact A.transportIndicatorComplementClass_mul g h a.val

attribute [local instance] torusIndicatorMassMetric

/-- Affine transport is an isometry for the symmetric-difference mass metric. -/
theorem isometry_transportFinitePerimeterIndicatorClass (g : G) :
    Isometry (A.transportFinitePerimeterIndicatorClass g) := by
  apply Isometry.of_dist_eq
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  induction a using Quotient.inductionOn with
  | _ f =>
      induction b using Quotient.inductionOn with
      | _ h =>
          change (torusFillingMassCost (A.transportIndicatorFilling g f)
            (A.transportIndicatorFilling g h)).toReal = (torusFillingMassCost f h).toReal
          rw [A.torusFillingMassCost_transportIndicatorFilling]

/-- The affine torus group acts on finite-perimeter complement classes. -/
@[instance_reducible] noncomputable def finitePerimeterIndicatorClassMulAction :
    MulAction G (FinitePerimeterIndicatorClass basis) where
  smul g a := A.transportFinitePerimeterIndicatorClass g a
  one_smul := A.transportFinitePerimeterIndicatorClass_one
  mul_smul := A.transportFinitePerimeterIndicatorClass_mul

end MinMax.FlatTorus.AffineTorusAction
