import MinMax.FlatTorus.TorusDeRhamFlatComparison
import MinMax.FlatTorus.TorusMetricAreaCurrent
import MinMax.FlatTorus.TorusRectifiableMetricAction
import MinMax.FlatTorus.TorusMetricCurrentFaithful
import MinMax.FlatTorus.TorusSmoothFormLocalization

/-! # Lipschitz-pair actions of integral-flat de Rham currents -/

namespace MinMax.FlatTorus

open Function MeasureTheory
open MinMax.MetricCurrent

variable {basis : LatticeBasis}

private theorem integrable_torusDensityBoundaryMetricAction
    (u : Lp ℝ 1 (latticeArea basis)) (f π : LipschitzTest (Torus basis)) :
    Integrable (fun q => u q * planeWedge (testDerivative f q) (testDerivative π q)) (latticeArea basis) := by
  have hMeas (g : LipschitzTest (Torus basis)) (i : Fin 2) :
      Measurable (fun q => testDerivative g q (coordinateVector i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).measurable.comp (measurable_testDerivative g)
  have hWedge : Measurable (fun q => planeWedge (testDerivative f q) (testDerivative π q)) :=
    ((hMeas f 0).mul (hMeas π 1)).sub ((hMeas f 1).mul (hMeas π 0))
  apply ((L1.integrable_coeFn u).norm.mul_const ((f.lipschitzConstant : ℝ) * π.lipschitzConstant)).mono'
    ((Lp.stronglyMeasurable u).aestronglyMeasurable.mul hWedge.aestronglyMeasurable)
  filter_upwards [] with q
  change ‖u q * planeWedge (testDerivative f q) (testDerivative π q)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs (planeWedge _ _)]
  exact mul_le_mul_of_nonneg_left ((abs_planeWedge_le _ _).trans
    (mul_le_mul (norm_testDerivative_le f q) (norm_testDerivative_le π q) (norm_nonneg _)
      f.lipschitzConstant.coe_nonneg)) (norm_nonneg _)

private noncomputable def torusIntegerAreaMetricBoundary (basis : LatticeBasis) :
    torusIntegerAreaDensities basis →+ (LipschitzTest (Torus basis) → LipschitzTest (Torus basis) → ℝ) where
  toFun u f π := torusDensityCurrentAction u.val (LipschitzTest.const 1) f π
  map_zero' := by
    ext f π
    have hZero : ((0 : Lp ℝ 1 (latticeArea basis)) : Torus basis → ℝ) =ᵐ[latticeArea basis] 0 :=
      Lp.coeFn_zero ℝ 1 (latticeArea basis)
    change (∫ q, (0 : Lp ℝ 1 (latticeArea basis)) q * 1 *
      planeWedge (testDerivative f q) (testDerivative π q) ∂latticeArea basis) = 0
    rw [← integral_zero (Torus basis) ℝ]
    apply integral_congr_ae
    filter_upwards [hZero] with q hq
    rw [hq]
    simp
  map_add' u v := by
    ext f π
    change (∫ q, (u.val + v.val) q * 1 * planeWedge (testDerivative f q) (testDerivative π q)
       ∂latticeArea basis) =
      (∫ q, u.val q * 1 * planeWedge (testDerivative f q) (testDerivative π q) ∂latticeArea basis) +
        ∫ q, v.val q * 1 * planeWedge (testDerivative f q) (testDerivative π q) ∂latticeArea basis
    simp only [mul_one]
    rw [← integral_add (integrable_torusDensityBoundaryMetricAction u.val f π)
      (integrable_torusDensityBoundaryMetricAction v.val f π)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u.val v.val] with q hq
    rw [hq]
    exact add_mul _ _ _

/-- A presentation `R + ∂u` acts on a Lipschitz pair through the metric
rectifiable current and the boundary of the metric density action. -/
noncomputable def torusMetricFlatPresentationEval (basis : LatticeBasis) :
    TorusIntegerFlatPresentation basis →+
      (LipschitzTest (Torus basis) → LipschitzTest (Torus basis) → ℝ) :=
  (torusRectifiableToMetricAction basis).comp (AddMonoidHom.fst _ _) +
    (torusIntegerAreaMetricBoundary basis).comp (AddMonoidHom.snd _ _)

theorem torusMetricFlatPresentationEval_apply (P : TorusIntegerFlatPresentation basis)
    (f π : LipschitzTest (Torus basis)) :
    torusMetricFlatPresentationEval basis P f π = torusRectifiableToMetricAction basis P.1 f π +
      torusDensityCurrentAction P.2.val (LipschitzTest.const 1) f π := rfl

private theorem ker_torusIntegerFlatPresentationToDeRham_le_metricFlat :
    (torusIntegerFlatPresentationToDeRham basis).ker ≤ (torusMetricFlatPresentationEval basis).ker := by
  intro P hP
  have hPZero : torusIntegerFlatPresentationEval basis P = 0 := by
    exact congrArg Subtype.val (show torusIntegerFlatPresentationToDeRham basis P = 0 from hP)
  obtain ⟨R, hR⟩ := (-P.1).property
  have hBoundary (form : SmoothTorusOneForm basis) :
      areaDensityBoundary form.val form.property P.2.val = vectorMeasureOneFormEval R.toVectorMeasure form.val := by
    have h := congrFun hPZero form
    change vectorMeasureOneFormEval P.1.val form.val + areaDensityBoundary form.val form.property P.2.val = 0 at h
    rw [hR]
    change _ = vectorMeasureOneFormEval (-P.1.val) form.val
    rw [vectorMeasureOneFormEval_neg]
    linarith
  have hRClass : R.toRectifiableMeasure = -P.1 := Subtype.ext hR
  change torusMetricFlatPresentationEval basis P = 0
  funext f π
  rw [torusMetricFlatPresentationEval_apply, torusDensityCurrentAction_one_eq_rectifiableBoundary _ R hBoundary,
    ← torusRectifiableToMetricAction_of_presentation R, hRClass, map_neg]
  change _ + -_ = 0
  exact add_neg_cancel _

/-- Every integral-flat de Rham current has a well-defined Lipschitz-pair
metric action, independent of the rectifiable remainder and area filling. -/
noncomputable def torusDeRhamIntegralFlatToMetricAction (basis : LatticeBasis) :
    TorusDeRhamIntegralFlatOne basis →+
      (LipschitzTest (Torus basis) → LipschitzTest (Torus basis) → ℝ) :=
  let F := torusIntegerFlatPresentationToDeRham basis
  let hF : Surjective F := by
    rintro ⟨T, P, hP⟩
    exact ⟨P, Subtype.ext hP⟩
  (QuotientAddGroup.lift F.ker (torusMetricFlatPresentationEval basis)
    ker_torusIntegerFlatPresentationToDeRham_le_metricFlat).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective F hF).symm.toAddMonoidHom

@[simp] theorem torusDeRhamIntegralFlatToMetricAction_presentation (P : TorusIntegerFlatPresentation basis) :
    torusDeRhamIntegralFlatToMetricAction basis (torusIntegerFlatPresentationToDeRham basis P) =
      torusMetricFlatPresentationEval basis P := by
  let F := torusIntegerFlatPresentationToDeRham basis
  let hF : Surjective F := by
    rintro ⟨T, Q, hQ⟩
    exact ⟨Q, Subtype.ext hQ⟩
  let e := QuotientAddGroup.quotientKerEquivOfSurjective F hF
  have he : e (QuotientAddGroup.mk P) = F P := rfl
  change QuotientAddGroup.lift F.ker (torusMetricFlatPresentationEval basis)
    ker_torusIntegerFlatPresentationToDeRham_le_metricFlat (e.symm (F P)) = _
  rw [← he, AddEquiv.symm_apply_apply]
  rfl

private theorem torusMetricFlatPresentationEval_eq_of_smooth
    (P : TorusIntegerFlatPresentation basis) (f π : LipschitzTest (Torus basis))
    (hf : ContDiff ℝ 1 (fun p : Plane => f (p : Torus basis)))
    (hπ : ContDiff ℝ 2 (fun p : Plane => π (p : Torus basis))) :
    let fC : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
    let πC : C(Torus basis, ℝ) := ⟨π, π.lipschitzWith.continuous⟩
    torusMetricFlatPresentationEval basis P f π = torusIntegerFlatPresentationEval basis P
      ⟨smoothBoundaryOneForm fC πC hπ, contDiff_smoothBoundaryOneForm fC πC hf hπ⟩ := by
  let fC : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  let πC : C(Torus basis, ℝ) := ⟨π, π.lipschitzWith.continuous⟩
  let η := smoothBoundaryOneForm fC πC hπ
  let hη := contDiff_smoothBoundaryOneForm fC πC hf hπ
  change torusMetricFlatPresentationEval basis P f π =
    vectorMeasureOneFormEval P.1.val η + areaDensityBoundary η hη P.2.val
  rw [torusMetricFlatPresentationEval_apply, torusRectifiableToMetricAction_eq_of_smooth P.1 f π hπ]
  congr 1
  rw [areaDensityBoundary_apply, torusDensityCurrentAction]
  apply integral_congr_ae
  filter_upwards [] with q
  rw [exteriorDerivativeCoefficient_smoothBoundaryOneForm fC πC hf hπ q]
  change P.2.val q * 1 * planeWedge (testDerivative f q) (testDerivative π q) =
    P.2.val q * planeWedge (testDerivative f q) (testDerivative π q)
  rw [mul_one]

private theorem torusIntegerFlatPresentationEval_eq_zero_of_metricFlat_zero
    (P : TorusIntegerFlatPresentation basis) (hP : torusMetricFlatPresentationEval basis P = 0) :
    torusIntegerFlatPresentationEval basis P = 0 := by
  funext η
  obtain ⟨forms, hForms, hSum⟩ := exists_sum_smoothBoundaryOneForms η
  have hEach (i : Fin 2 × Fin 2) : torusIntegerFlatPresentationEval basis P (forms i) = 0 := by
    obtain ⟨f, π, hf, hπ, hforms⟩ := hForms i
    let fC : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
    let πC : C(Torus basis, ℝ) := ⟨π, π.lipschitzWith.continuous⟩
    have hForm : forms i = ⟨smoothBoundaryOneForm fC πC hπ,
      contDiff_smoothBoundaryOneForm fC πC hf hπ⟩ := Subtype.ext hforms
    rw [hForm, ← torusMetricFlatPresentationEval_eq_of_smooth P f π hf hπ, hP]
    rfl
  have hR : vectorMeasureOneFormEval P.1.val η.val = ∑ i, vectorMeasureOneFormEval P.1.val (forms i).val := by
    change vectorMeasureOneFormFunctional P.1.val η.val = ∑ i, vectorMeasureOneFormFunctional P.1.val (forms i).val
    rw [← hSum, map_sum]
  change vectorMeasureOneFormEval P.1.val η.val + areaDensityBoundary η.val η.property P.2.val = 0
  rw [hR, areaDensityBoundary_eq_sum_of_form_sum P.2.val Finset.univ η forms hSum, ← Finset.sum_add_distrib]
  change (∑ i, torusIntegerFlatPresentationEval basis P (forms i)) = 0
  simp only [hEach, Finset.sum_const_zero]

/-- Lipschitz-pair tests determine every signed integral-flat torus de Rham
current, including presentations whose boundary term has infinite mass. -/
theorem injective_torusDeRhamIntegralFlatToMetricAction (basis : LatticeBasis) :
    Injective (torusDeRhamIntegralFlatToMetricAction basis) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro T hT
  obtain ⟨P, hP⟩ := T.property
  have hClass : torusIntegerFlatPresentationToDeRham basis P = T := Subtype.ext hP
  rw [← hClass, torusDeRhamIntegralFlatToMetricAction_presentation] at hT
  rw [← hClass]
  exact Subtype.ext (torusIntegerFlatPresentationEval_eq_zero_of_metricFlat_zero P hT)

end MinMax.FlatTorus
