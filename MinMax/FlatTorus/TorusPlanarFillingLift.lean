import MinMax.FlatTorus.TorusMetricAreaCurrent
import MinMax.FlatTorus.TorusPlanarDensityCharts
import MinMax.FlatTorus.PlanarMetricAreaCurrentStokes

/-!
# Top-dimensional density actions on planar torus charts

An independently prescribed `L¹` density on a measurable injective planar
sheet extends by zero to an `L¹` torus density.  The construction preserves
the norm and integer multiplicity, and its torus action is exactly the
oriented planar determinant action.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology
open MinMax.MetricCurrent

variable {basis : LatticeBasis}

/-- An `L¹` density on an injective measurable planar sheet extends by zero
to the torus with exactly the same norm and integer multiplicity. -/
theorem exists_torusDensity_lift_planarSheet
    (V : Set Plane) (hV : MeasurableSet V)
    (hFinite : (volume : Measure Plane) V ≠ ⊤)
    (hInj : InjOn (fun x : Plane => (x : Torus basis)) V)
    (a : Lp ℝ 1 ((volume : Measure Plane).restrict V))
    (haInt : ∀ᵐ x : Plane ∂((volume : Measure Plane).restrict V),
      ∃ k : ℤ, a x = k) :
    ∃ u : Lp ℝ 1 (latticeArea basis),
      (∀ᵐ x : Plane ∂((volume : Measure Plane).restrict V),
        u (x : Torus basis) = a x) ∧
      (∀ᵐ q ∂latticeArea basis,
        q ∉ (fun x : Plane => (x : Torus basis)) '' V → u q = 0) ∧
      ‖u‖ = ‖a‖ ∧
      (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) := by
  let π : Plane → Torus basis := fun x => (x : Torus basis)
  let μ : Measure Plane := (volume : Measure Plane).restrict V
  let K : Set (Torus basis) := π '' V
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  have haSM : AEStronglyMeasurable (fun x => a x) μ := Lp.aestronglyMeasurable a
  let a₀ : Plane → ℝ := haSM.mk (fun x => a x)
  have ha₀M : Measurable a₀ := haSM.stronglyMeasurable_mk.measurable
  have haa₀ : (fun x => a x) =ᵐ[μ] a₀ := haSM.ae_eq_mk
  let e : V → Torus basis := fun x => π x.val
  let _ : StandardBorelSpace V := hV.standardBorel
  have he : MeasurableEmbedding e :=
    (hπ.comp measurable_subtype_coe).measurableEmbedding
      (fun x y hxy => Subtype.ext (hInj x.property y.property hxy))
  have hK : MeasurableSet K := by
    have hrange : range e = K := by
      ext q
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val, x.property, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    exact hrange ▸ he.measurableSet_range
  obtain ⟨w, hwM, hw⟩ := he.exists_measurable_extend
    (ha₀M.comp measurable_subtype_coe) (fun _ => inferInstance)
  let w₀ : Torus basis → ℝ := K.indicator w
  have hw₀M : Measurable w₀ := hwM.indicator hK
  have hArea : Measure.map π μ = (latticeArea basis).restrict K := by
    simpa only [μ, K, π] using
      (map_volume_restrict_torusProjection_of_injOn V hV hFinite hInj)
  have hComp : (fun x => w (π x)) =ᵐ[μ] a₀ := by
    filter_upwards [ae_restrict_mem hV] with x hx
    exact congrFun hw ⟨x, hx⟩
  have hInta₀ : Integrable a₀ μ := (L1.integrable_coeFn a).congr haa₀
  have hIntComp : Integrable (fun x => w (π x)) μ := hInta₀.congr hComp.symm
  have hMP : MeasurePreserving π μ ((latticeArea basis).restrict K) :=
    ⟨hπ, hArea⟩
  have hIntw : Integrable w ((latticeArea basis).restrict K) :=
    (hMP.integrable_comp hwM.aestronglyMeasurable).mp hIntComp
  have hIntw₀ : Integrable w₀ (latticeArea basis) := by
    have hIntwOn : IntegrableOn w K (latticeArea basis) := hIntw
    exact hIntwOn.integrable_indicator hK
  have hIntegerMeas : MeasurableSet {q | ∃ k : ℤ, w q = k} := by
    rw [show {q | ∃ k : ℤ, w q = k} = ⋃ k : ℤ, w ⁻¹' {(k : ℝ)} by
      ext q
      simp]
    exact MeasurableSet.iUnion fun k => hwM (measurableSet_singleton (k : ℝ))
  have hIntegerW : ∀ᵐ q ∂(latticeArea basis).restrict K, ∃ k : ℤ, w q = k := by
    rw [← hArea]
    apply (ae_map_iff hπ.aemeasurable hIntegerMeas).2
    filter_upwards [haInt, haa₀, hComp] with x hxInt hxa hxcomp
    obtain ⟨k, hk⟩ := hxInt
    exact ⟨k, hxcomp.trans (hxa.symm.trans hk)⟩
  let hu := memLp_one_iff_integrable.mpr hIntw₀
  let u : Lp ℝ 1 (latticeArea basis) := hu.toLp w₀
  have huw₀ : (fun q => u q) =ᵐ[latticeArea basis] w₀ := hu.coeFn_toLp
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · have huw₀K : (fun q => u q) =ᵐ[(latticeArea basis).restrict K] w₀ :=
      ae_restrict_of_ae huw₀
    have hmap : ∀ᵐ x ∂μ, u (π x) = w₀ (π x) :=
      hMP.quasiMeasurePreserving.ae huw₀K
    filter_upwards [hmap, haa₀, hComp, ae_restrict_mem hV] with x hxu hxa hxcomp hxV
    rw [hxu, show w₀ (π x) = w (π x) by
      exact indicator_of_mem (mem_image_of_mem π hxV) _]
    exact hxcomp.trans hxa.symm
  · filter_upwards [huw₀] with q hq hqK
    rw [hq, show w₀ q = 0 by exact indicator_of_notMem hqK _]
  · change lpNorm (fun q => u q) 1 (latticeArea basis) =
      lpNorm (fun x => a x) 1 μ
    rw [lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable u),
      lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable a)]
    rw [integral_congr_ae (huw₀.mono fun q hq => congrArg norm hq)]
    have hNormIndicator : (fun q => ‖w₀ q‖) = K.indicator (fun q => ‖w q‖) := by
      funext q
      by_cases hq : q ∈ K <;> simp [w₀, hq]
    rw [hNormIndicator, integral_indicator hK, ← hArea]
    rw [integral_map hπ.aemeasurable hwM.norm.aestronglyMeasurable]
    calc
      (∫ x, ‖w (π x)‖ ∂μ) = ∫ x, ‖a₀ x‖ ∂μ :=
        integral_congr_ae (hComp.mono fun x hx => congrArg norm hx)
      _ = ∫ x, ‖a x‖ ∂μ :=
        integral_congr_ae (haa₀.symm.mono fun x hx => congrArg norm hx)
  · have hOn : ∀ᵐ q ∂(latticeArea basis).restrict K, ∃ k : ℤ, u q = k := by
      filter_upwards [ae_restrict_of_ae huw₀, hIntegerW, ae_restrict_mem hK]
        with q hqu ⟨k, hk⟩ hqK
      refine ⟨k, hqu.trans ?_⟩
      rw [show w₀ q = w q by exact indicator_of_mem hqK _]
      exact hk
    have hOff : ∀ᵐ q ∂(latticeArea basis).restrict Kᶜ, ∃ k : ℤ, u q = k := by
      filter_upwards [ae_restrict_of_ae huw₀, ae_restrict_mem hK.compl]
        with q hqu hqK
      refine ⟨0, hqu.trans ?_⟩
      exact (indicator_of_notMem hqK w).trans (Int.cast_zero.symm)
    exact ae_of_ae_restrict_of_ae_restrict_compl K hOn hOff

/-- A torus density supported on one injective covering sheet has exactly the
independently prescribed planar determinant action on that sheet. -/
theorem torusDensityCurrentAction_eq_planar_of_supported_lift
    (V : Set Plane) (hV : MeasurableSet V)
    (hFinite : (volume : Measure Plane) V ≠ ⊤)
    (hInj : InjOn (fun x : Plane => (x : Torus basis)) V)
    (a : Lp ℝ 1 ((volume : Measure Plane).restrict V))
    (u : Lp ℝ 1 (latticeArea basis))
    (hAgree : ∀ᵐ x : Plane ∂((volume : Measure Plane).restrict V),
      u (x : Torus basis) = a x)
    (hSupport : ∀ᵐ q ∂latticeArea basis,
      q ∉ (fun x : Plane => (x : Torus basis)) '' V → u q = 0)
    (f p₁ p₂ : LipschitzTest (Torus basis)) :
    torusDensityCurrentAction u f p₁ p₂ =
      ∫ x : Plane,
        a x * f (x : Torus basis) *
          planeWedge
            (fderiv ℝ (fun y : Plane => p₁ (y : Torus basis)) x)
            (fderiv ℝ (fun y : Plane => p₂ (y : Torus basis)) x)
        ∂((volume : Measure Plane).restrict V) := by
  let π : Plane → Torus basis := fun x => (x : Torus basis)
  let μ : Measure Plane := (volume : Measure Plane).restrict V
  let K : Set (Torus basis) := π '' V
  let g : Torus basis → ℝ := fun q =>
    u q * f q * planeWedge (testDerivative p₁ q) (testDerivative p₂ q)
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  have hArea : Measure.map π μ = (latticeArea basis).restrict K := by
    simpa only [μ, K, π] using
      (map_volume_restrict_torusProjection_of_injOn V hV hFinite hInj)
  have hWedgeM : Measurable (fun q => planeWedge
      (testDerivative p₁ q) (testDerivative p₂ q)) := by
    rw [show (fun q => planeWedge (testDerivative p₁ q) (testDerivative p₂ q)) =
      fun q => testDerivative p₁ q (coordinateVector 0) *
          testDerivative p₂ q (coordinateVector 1) -
        testDerivative p₁ q (coordinateVector 1) *
          testDerivative p₂ q (coordinateVector 0) by
      funext q
      rfl]
    have h₁ := measurable_testDerivative (basis := basis) p₁
    have h₂ := measurable_testDerivative (basis := basis) p₂
    exact (((ContinuousLinearMap.apply ℝ ℝ (coordinateVector 0)).measurable.comp h₁).mul
      ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector 1)).measurable.comp h₂)).sub
      (((ContinuousLinearMap.apply ℝ ℝ (coordinateVector 1)).measurable.comp h₁).mul
        ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector 0)).measurable.comp h₂))
  have hgSM : AEStronglyMeasurable g (latticeArea basis) :=
    ((Lp.aestronglyMeasurable u).mul
      f.lipschitzWith.continuous.measurable.aestronglyMeasurable).mul
        hWedgeM.aestronglyMeasurable
  have hZero : ∀ᵐ q ∂latticeArea basis, q ∉ K → g q = 0 := by
    filter_upwards [hSupport] with q hq hqK
    have huq : u q = 0 := hq (by simpa only [K, π] using hqK)
    simp [g, huq]
  rw [torusDensityCurrentAction]
  change (∫ q, g q ∂latticeArea basis) = _
  calc
    (∫ q, g q ∂latticeArea basis) = ∫ q in K, g q ∂latticeArea basis :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hZero).symm
    _ = ∫ x, g (π x) ∂μ := by
      rw [← hArea]
      exact integral_map hπ.aemeasurable
        (hgSM.mono_measure (hArea.trans_le Measure.restrict_le_self))
    _ = ∫ x : Plane,
        a x * f (x : Torus basis) *
          planeWedge
            (fderiv ℝ (fun y : Plane => p₁ (y : Torus basis)) x)
            (fderiv ℝ (fun y : Plane => p₂ (y : Torus basis)) x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hAgree] with x hx
      simp only [g, π, testDerivative_coe]
      rw [hx]

/-- A supported planar lift also agrees with the independently prescribed
planar boundary action on every smooth torus one-form. -/
theorem areaDensityBoundary_eq_planar_of_supported_lift
    (V : Set Plane) (hV : MeasurableSet V)
    (hFinite : (volume : Measure Plane) V ≠ ⊤)
    (hInj : InjOn (fun x : Plane => (x : Torus basis)) V)
    (a : Lp ℝ 1 ((volume : Measure Plane).restrict V))
    (u : Lp ℝ 1 (latticeArea basis))
    (hAgree : ∀ᵐ x : Plane ∂((volume : Measure Plane).restrict V),
      u (x : Torus basis) = a x)
    (hSupport : ∀ᵐ q ∂latticeArea basis,
      q ∉ (fun x : Plane => (x : Torus basis)) '' V → u q = 0)
    (ω : SmoothTorusOneForm basis) :
    areaDensityBoundary ω.val ω.property u =
      ∫ x : Plane, a x *
        planarExteriorDerivativeCoefficient (fun y : Plane => ω.val (y : Torus basis)) x
        ∂((volume : Measure Plane).restrict V) := by
  let π : Plane → Torus basis := fun x => (x : Torus basis)
  let μ : Measure Plane := (volume : Measure Plane).restrict V
  let K : Set (Torus basis) := π '' V
  let d : Torus basis → ℝ := fun q => exteriorDerivativeCoefficient ω.val q
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  have hArea : Measure.map π μ = (latticeArea basis).restrict K := by
    simpa only [μ, K, π] using
      (map_volume_restrict_torusProjection_of_injOn V hV hFinite hInj)
  have hd : Continuous d :=
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω.val ω.property
  have hZero : ∀ᵐ q ∂latticeArea basis, q ∉ K → u q * d q = 0 := by
    filter_upwards [hSupport] with q hq hqK
    have huq : u q = 0 := hq (by simpa only [K, π] using hqK)
    simp [huq]
  rw [areaDensityBoundary_apply]
  calc
    (∫ q, u q * d q ∂latticeArea basis) =
        ∫ q in K, u q * d q ∂latticeArea basis :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hZero).symm
    _ = ∫ x, u (π x) * d (π x) ∂μ := by
      rw [← hArea]
      exact integral_map hπ.aemeasurable
        (((Lp.aestronglyMeasurable u).mul hd.measurable.aestronglyMeasurable).mono_measure
          (hArea.trans_le Measure.restrict_le_self))
    _ = ∫ x : Plane, a x *
        planarExteriorDerivativeCoefficient (fun y : Plane => ω.val (y : Torus basis)) x
        ∂μ := by
      apply integral_congr_ae
      filter_upwards [hAgree] with x hx
      rw [hx]
      change a x * exteriorDerivativeCoefficient ω.val (x : Torus basis) = _
      rw [exteriorDerivativeCoefficient, testDerivative_coe,
        planarExteriorDerivativeCoefficient]

end MinMax.FlatTorus
