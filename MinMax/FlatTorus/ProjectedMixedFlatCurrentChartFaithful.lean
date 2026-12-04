import MinMax.FlatTorus.SpliceParity
import MinMax.FlatTorus.MetricCurrentIsometricChart
import MinMax.FlatTorus.QuotientMetricAreaSingleSheet
import MinMax.FlatTorus.TorusMetricAreaCurrent
import MinMax.FlatTorus.TorusRectifiableMetricCurrentRestriction

/-!
# Local support identities for mixed torus flat-current actions

The boundary action of an arbitrary `L¹` torus density on `(1, f, π)` is
supported in the topological support of the coefficient `f`: outside that
closed set the periodic lift of `f` is locally zero, hence so is its test
derivative.  Combining this with the restriction theorem for rectifiable
metric currents gives an exact localization identity for the mixed action
`R(f, dπ) + U(1, df, dπ)`.

This module makes no global quotient-current comparison.  Its identities are
the local analytic input for comparison on regular isometric quotient sheets.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open MinMax.MetricCurrent
open scoped NNReal

variable {basis : LatticeBasis}

/-- Restriction of an `L¹` density used by the mixed local comparison. -/
noncomputable def mixedDensityRestrict (D : Set (Torus basis))
    (hD : MeasurableSet D) (u : Lp ℝ 1 (latticeArea basis)) :
    Lp ℝ 1 (latticeArea basis) :=
  densitySplice D hD 0 u

/-- The density action of the local restriction is the corresponding set
integral. -/
theorem torusDensityCurrentAction_mixedDensityRestrict
    (D : Set (Torus basis)) (hD : MeasurableSet D)
    (u : Lp ℝ 1 (latticeArea basis))
    (f π₁ π₂ : LipschitzTest (Torus basis)) :
    torusDensityCurrentAction (mixedDensityRestrict D hD u) f π₁ π₂ =
      ∫ x in D, u x * f x *
        planeWedge (testDerivative π₁ x) (testDerivative π₂ x)
        ∂latticeArea basis := by
  rw [torusDensityCurrentAction, ← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [ae_densitySplice_zero_eq_indicator D hD u] with x hx
  change mixedDensityRestrict D hD u x = D.indicator u x at hx
  rw [hx]
  by_cases hmem : x ∈ D <;> simp [hmem]

/-- The periodic-lift derivative of a torus Lipschitz test vanishes outside
the topological support of the test. -/
theorem testDerivative_eq_zero_of_notMem_tsupport
    (f : LipschitzTest (Torus basis)) {q : Torus basis}
    (hq : q ∉ tsupport fun x => f x) :
    testDerivative f q = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hzero :
      (fun y : Plane => f (y : Torus basis)) =ᶠ[nhds x] fun _ => 0 :=
    QuotientAddGroup.continuous_mk.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hq)
  rw [testDerivative_coe, hzero.fderiv_eq]
  simp

/-- Torus test derivatives agree at every point of an open set on which the
tests themselves agree. -/
theorem testDerivative_eq_of_eqOn_open
    (f g : LipschitzTest (Torus basis)) {U : Set (Torus basis)}
    (hU : IsOpen U) (hfg : EqOn f g U) {q : Torus basis} (hq : q ∈ U) :
    testDerivative f q = testDerivative g q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  have heventually : EventuallyEq (nhds x)
      (fun y : Plane => f (y : Torus basis))
      (fun y : Plane => g (y : Torus basis)) := by
    filter_upwards
      [QuotientAddGroup.continuous_mk.continuousAt.eventually (hU.mem_nhds hq)]
        with y hy
    exact hfg hy
  rw [testDerivative_coe, testDerivative_coe, heventually.fderiv_eq]

/-- The density-boundary action on `(1, f, π)` is exactly the integral over
the topological support of its coefficient `f`. -/
theorem torusDensityCurrentAction_one_eq_setIntegral_tsupport
    (u : Lp ℝ 1 (latticeArea basis))
    (f π : LipschitzTest (Torus basis)) :
    torusDensityCurrentAction u (LipschitzTest.const 1) f π =
      ∫ q in tsupport fun x => f x,
        u q * planeWedge (testDerivative f q) (testDerivative π q)
        ∂latticeArea basis := by
  rw [torusDensityCurrentAction]
  simp only [LipschitzTest.const, mul_one]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  rw [testDerivative_eq_zero_of_notMem_tsupport f hq]
  simp [planeWedge]

/-- If the topological support of `f` lies in a measurable set `D`, the
density-boundary action on `(1, f, π)` is exactly its integral over `D`. -/
theorem torusDensityCurrentAction_one_eq_setIntegral_of_tsupport_subset
    (u : Lp ℝ 1 (latticeArea basis))
    (D : Set (Torus basis)) (hD : MeasurableSet D)
    (f π : LipschitzTest (Torus basis))
    (hf : tsupport (fun x => f x) ⊆ D) :
    torusDensityCurrentAction u (LipschitzTest.const 1) f π =
      ∫ q in D, u q * planeWedge (testDerivative f q) (testDerivative π q)
        ∂latticeArea basis := by
  rw [torusDensityCurrentAction_one_eq_setIntegral_tsupport]
  symm
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hD.nullMeasurableSet hf
  filter_upwards [] with q hq
  rw [testDerivative_eq_zero_of_notMem_tsupport f hq.2]
  simp [planeWedge]

/-- Restricting the density to a measurable set containing the coefficient
support leaves its boundary action unchanged. -/
theorem torusDensityCurrentAction_one_eq_densityRestrict_of_tsupport_subset
    (u : Lp ℝ 1 (latticeArea basis))
    (D : Set (Torus basis)) (hD : MeasurableSet D)
    (f π : LipschitzTest (Torus basis))
    (hf : tsupport (fun x => f x) ⊆ D) :
    torusDensityCurrentAction u (LipschitzTest.const 1) f π =
      torusDensityCurrentAction (mixedDensityRestrict D hD u)
        (LipschitzTest.const 1) f π := by
  rw [torusDensityCurrentAction_one_eq_setIntegral_of_tsupport_subset u D hD f π hf,
    torusDensityCurrentAction_mixedDensityRestrict]
  simp only [LipschitzTest.const, mul_one]

/-- The rectifiable and density-boundary terms localize simultaneously to
every measurable set containing the coefficient support. -/
theorem mixedMetricFlatAction_eq_restrict_add_setIntegral
    (R : TorusIntegerRectifiableOne basis)
    (u : Lp ℝ 1 (latticeArea basis))
    (D : Set (Torus basis)) (hD : MeasurableSet D)
    (f π : LipschitzTest (Torus basis))
    (hf : tsupport (fun x => f x) ⊆ D) :
    R.metricOneCurrent.action f π +
        torusDensityCurrentAction u (LipschitzTest.const 1) f π =
      (R.restrict D hD).metricOneCurrent.action f π +
        ∫ q in D, u q * planeWedge (testDerivative f q) (testDerivative π q)
          ∂latticeArea basis := by
  have hfD : ∀ q ∉ D, f q = 0 := by
    intro q hq
    by_contra hne
    exact hq (hf (subset_tsupport (fun x => f x) hne))
  rw [← R.metricOneCurrent_restrict_action_eq D hD f π hfD,
    torusDensityCurrentAction_one_eq_setIntegral_of_tsupport_subset u D hD f π hf]

/-- The whole mixed action is unchanged after restricting both the
rectifiable current and the `L¹` density to a measurable set containing the
coefficient support. -/
theorem mixedMetricFlatAction_eq_restrict
    (R : TorusIntegerRectifiableOne basis)
    (u : Lp ℝ 1 (latticeArea basis))
    (D : Set (Torus basis)) (hD : MeasurableSet D)
    (f π : LipschitzTest (Torus basis))
    (hf : tsupport (fun x => f x) ⊆ D) :
    R.metricOneCurrent.action f π +
        torusDensityCurrentAction u (LipschitzTest.const 1) f π =
      (R.restrict D hD).metricOneCurrent.action f π +
        torusDensityCurrentAction (mixedDensityRestrict D hD u)
          (LipschitzTest.const 1) f π := by
  have hfD : ∀ q ∉ D, f q = 0 := by
    intro q hq
    by_contra hne
    exact hq (hf (subset_tsupport (fun x => f x) hne))
  rw [← R.metricOneCurrent_restrict_action_eq D hD f π hfD,
    torusDensityCurrentAction_one_eq_densityRestrict_of_tsupport_subset u D hD f π hf]

/-- On a smooth scalar pair, the mixed metric action is exactly the classical
de Rham evaluation on the associated one-form `f dπ`. -/
theorem mixedMetricFlatAction_eq_smoothBoundaryOneFormEval
    (R : TorusIntegerRectifiableOne basis)
    (u : Lp ℝ 1 (latticeArea basis))
    (f π : LipschitzTest (Torus basis))
    (hf : ContDiff ℝ 1 (fun p : Plane => f (p : Torus basis)))
    (hπ : ContDiff ℝ 2 (fun p : Plane => π (p : Torus basis))) :
    let fC : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
    let πC : C(Torus basis, ℝ) := ⟨π, π.lipschitzWith.continuous⟩
    let form : ContinuousOneForm basis := smoothBoundaryOneForm fC πC hπ
    let hform : ContDiff ℝ 1 (fun p : Plane => form (p : Torus basis)) :=
      contDiff_smoothBoundaryOneForm fC πC hf hπ
    R.metricOneCurrent.action f π +
        torusDensityCurrentAction u (LipschitzTest.const 1) f π =
      vectorMeasureOneFormEval R.toVectorMeasure form +
        areaDensityBoundary form hform u := by
  dsimp only
  let fC : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  let πC : C(Torus basis, ℝ) := ⟨π, π.lipschitzWith.continuous⟩
  let form : ContinuousOneForm basis := smoothBoundaryOneForm fC πC hπ
  have hform : ContDiff ℝ 1 (fun p : Plane => form (p : Torus basis)) :=
    contDiff_smoothBoundaryOneForm fC πC hf hπ
  rw [R.metricOneCurrent_represents f π hπ]
  congr 1
  calc
    torusDensityCurrentAction u (LipschitzTest.const 1) f π =
        ∫ q, u q * exteriorDerivativeCoefficient form q ∂latticeArea basis := by
      rw [torusDensityCurrentAction]
      apply integral_congr_ae
      filter_upwards [] with q
      rw [exteriorDerivativeCoefficient_smoothBoundaryOneForm fC πC hf hπ q]
      change u q * 1 * planeWedge (testDerivative f q) (testDerivative π q) =
        u q * planeWedge (testDerivative fC q) (testDerivative πC q)
      rw [mul_one]
      rfl
    _ = areaDensityBoundary form hform u :=
      (areaDensityBoundary_apply form hform u).symm

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

/-- A coefficient on one isometric orbit sheet extends to the quotient by
zero off the image sheet, while an arbitrary coordinate admits an ordinary
McShane extension.  The cross-gap estimate is needed only where the source
coefficient is nonzero. -/
theorem exists_regularSheet_testExtensions
    {U : Set (Torus basis)}
    (hIso : letI := A.torusMulAction
      letI := A.orbitMetric
      Isometry (fun x : U => torusOrbitProjection G basis x.val))
    (f π : LipschitzTest (Torus basis)) {L : ℝ≥0}
    (hCross : letI := A.torusMulAction
      letI := A.orbitMetric
      ∀ x ∈ U, f x ≠ 0 → ∀ y ∉ torusOrbitProjection G basis '' U,
        |f x| ≤ (L : ℝ) * dist (torusOrbitProjection G basis x) y) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ b ρ : LipschitzTest (TorusOrbit G basis),
      (∀ y ∉ torusOrbitProjection G basis '' U, b y = 0) ∧
      (∀ x ∈ U, b (torusOrbitProjection G basis x) = f x) ∧
      ∀ x ∈ U, ρ (torusOrbitProjection G basis x) = π x := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  have hDisjoint : Disjoint (q '' U) (q '' U)ᶜ := disjoint_compl_right
  have hCross' : ∀ x ∈ U, ∀ y ∈ (q '' U)ᶜ,
      |f x| ≤ (L : ℝ) * dist (q x) y := by
    intro x hx y hy
    by_cases hfx : f x = 0
    · rw [hfx, abs_zero]
      positivity
    · exact hCross x hx hfx y hy
  obtain ⟨b, hb0, hbU⟩ :=
    f.exists_relativeExtension_along_isometry hIso hDisjoint hCross'
  obtain ⟨ρ, _, hρU⟩ := π.exists_lipschitzExtension_along_isometry hIso
  exact ⟨b, ρ, hb0, hbU, hρU⟩

/-- On one open isometric orbit sheet, a compactly localized mixed test is
exactly the pullback of a quotient test whose coefficient is zero off the
image sheet.  This simultaneously compares the restricted rectifiable
current and the restricted density-boundary action. -/
theorem exists_regularSheet_mixedAction_testExtensions
    {U : Set (Torus basis)} (hU : IsOpen U)
    (hIso : letI := A.torusMulAction
      letI := A.orbitMetric
      Isometry (fun x : U => torusOrbitProjection G basis x.val))
    (R : TorusIntegerRectifiableOne basis)
    (u : Lp ℝ 1 (latticeArea basis))
    (f π : LipschitzTest (Torus basis))
    (hf : tsupport (fun x => f x) ⊆ U) {L : ℝ≥0}
    (hCross : letI := A.torusMulAction
      letI := A.orbitMetric
      ∀ x ∈ U, f x ≠ 0 → ∀ y ∉ torusOrbitProjection G basis '' U,
        |f x| ≤ (L : ℝ) * dist (torusOrbitProjection G basis x) y) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ b ρ : LipschitzTest (TorusOrbit G basis),
      (∀ y ∉ torusOrbitProjection G basis '' U, b y = 0) ∧
      (∀ x ∈ U, b (torusOrbitProjection G basis x) = f x) ∧
      (∀ x ∈ U, ρ (torusOrbitProjection G basis x) = π x) ∧
      (R.restrict U hU.measurableSet).metricOneCurrent.action f π +
        torusDensityCurrentAction (mixedDensityRestrict U hU.measurableSet u)
          (LipschitzTest.const 1) f π =
        ((R.restrict U hU.measurableSet).metricOneCurrent.pushforward
            (orbitQuotientProjection G (Torus basis))
            A.lipschitzWith_orbitProjection).action b ρ +
          A.quotientMetricAreaAction
            (mixedDensityRestrict U hU.measurableSet u)
            (LipschitzTest.const 1) b ρ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  obtain ⟨b, ρ, hb0, hbU, hρU⟩ :=
    A.exists_regularSheet_testExtensions hIso f π hCross
  refine ⟨b, ρ, hb0, hbU, hρU, ?_⟩
  let f' := b.comp q A.lipschitzWith_orbitProjection
  let π' := ρ.comp q A.lipschitzWith_orbitProjection
  have hf' : EqOn f' f U := by
    intro x hx
    exact hbU x hx
  have hπ' : EqOn π' π U := by
    intro x hx
    exact hρU x hx
  have hNonzero : ∀ x, f x ≠ 0 → x ∈ U := by
    intro x hx
    exact hf (subset_tsupport (fun y => f y) hx)
  have hControl :
      ∀ᵐ x ∂(((R.restrict U hU.measurableSet).metricOneCurrent.control :
        FiniteMeasure (Torus basis)) : Measure (Torus basis)), x ∈ U := by
    rw [TorusIntegerRectifiableOne.metricOneCurrent_control,
      TorusIntegerRectifiableOne.toVectorMeasure_restrict,
      VectorMeasure.variation_restrict hU.measurableSet]
    exact ae_restrict_mem hU.measurableSet
  have hCurrent :=
    (R.restrict U hU.measurableSet).metricOneCurrent.pushforward_action_eq_of_eqOn
      A.lipschitzWith_orbitProjection hU hControl f π b ρ hNonzero hbU hρU
  have hDensity :
      A.quotientMetricAreaAction (mixedDensityRestrict U hU.measurableSet u)
          (LipschitzTest.const 1) b ρ =
        torusDensityCurrentAction (mixedDensityRestrict U hU.measurableSet u)
          (LipschitzTest.const 1) f π := by
    change torusDensityCurrentAction (mixedDensityRestrict U hU.measurableSet u)
        (LipschitzTest.const 1) f' π' = _
    rw [torusDensityCurrentAction_mixedDensityRestrict,
      torusDensityCurrentAction_mixedDensityRestrict]
    apply setIntegral_congr_fun hU.measurableSet
    intro x hx
    change u x * 1 * planeWedge (testDerivative f' x) (testDerivative π' x) =
      u x * 1 * planeWedge (testDerivative f x) (testDerivative π x)
    rw [testDerivative_eq_of_eqOn_open f' f hU hf' hx,
      testDerivative_eq_of_eqOn_open π' π hU hπ' hx]
  calc
    (R.restrict U hU.measurableSet).metricOneCurrent.action f π +
          torusDensityCurrentAction (mixedDensityRestrict U hU.measurableSet u)
            (LipschitzTest.const 1) f π =
        ((R.restrict U hU.measurableSet).metricOneCurrent.pushforward
            (orbitQuotientProjection G (Torus basis))
            A.lipschitzWith_orbitProjection).action b ρ +
          torusDensityCurrentAction (mixedDensityRestrict U hU.measurableSet u)
            (LipschitzTest.const 1) f π := by rw [hCurrent]
    _ = ((R.restrict U hU.measurableSet).metricOneCurrent.pushforward
            (orbitQuotientProjection G (Torus basis))
            A.lipschitzWith_orbitProjection).action b ρ +
          A.quotientMetricAreaAction
            (mixedDensityRestrict U hU.measurableSet u)
            (LipschitzTest.const 1) b ρ := by rw [hDensity]

/-- Compact support strictly inside an open isometric sheet supplies the
cross-gap estimate automatically.  Thus the one-sheet mixed extension is
unconditional once the image sheet is open. -/
theorem exists_regularSheet_mixedAction_testExtensions_of_compactSupport
    {U : Set (Torus basis)} (hU : IsOpen U)
    (hIso : letI := A.torusMulAction
      letI := A.orbitMetric
      Isometry (fun x : U => torusOrbitProjection G basis x.val))
    (hImageOpen : letI := A.torusMulAction
      letI := A.orbitMetric
      IsOpen (torusOrbitProjection G basis '' U))
    (R : TorusIntegerRectifiableOne basis)
    (u : Lp ℝ 1 (latticeArea basis))
    (f π : LipschitzTest (Torus basis))
    (hfCompact : IsCompact (tsupport fun x => f x))
    (hf : tsupport (fun x => f x) ⊆ U) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ b ρ : LipschitzTest (TorusOrbit G basis),
      (∀ y ∉ torusOrbitProjection G basis '' U, b y = 0) ∧
      (∀ x ∈ U, b (torusOrbitProjection G basis x) = f x) ∧
      (∀ x ∈ U, ρ (torusOrbitProjection G basis x) = π x) ∧
      (R.restrict U hU.measurableSet).metricOneCurrent.action f π +
        torusDensityCurrentAction (mixedDensityRestrict U hU.measurableSet u)
          (LipschitzTest.const 1) f π =
        ((R.restrict U hU.measurableSet).metricOneCurrent.pushforward
            (orbitQuotientProjection G (Torus basis))
            A.lipschitzWith_orbitProjection).action b ρ +
          A.quotientMetricAreaAction
            (mixedDensityRestrict U hU.measurableSet u)
            (LipschitzTest.const 1) b ρ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  let K := q '' tsupport (fun x => f x)
  let V := q '' U
  have hK : IsCompact K :=
    hfCompact.image (continuous_torusOrbitProjection G basis)
  have hKV : K ⊆ V := image_mono hf
  have hDisjoint : Disjoint K Vᶜ := disjoint_compl_right.mono_left hKV
  obtain ⟨r, hr, hsep⟩ :=
    Metric.exists_pos_forall_lt_edist hK hImageOpen.isClosed_compl hDisjoint
  let fC : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  let C₀ : ℝ := ‖fC‖
  let L : ℝ≥0 := ⟨C₀ / (r : ℝ), div_nonneg (norm_nonneg fC) hr.le⟩
  have hCross : ∀ x ∈ U, f x ≠ 0 → ∀ y ∉ q '' U,
      |f x| ≤ (L : ℝ) * dist (q x) y := by
    intro x hx hfx y hy
    have hxSupport : x ∈ tsupport (fun z => f z) :=
      subset_tsupport (fun z => f z) hfx
    have hxK : q x ∈ K := mem_image_of_mem q hxSupport
    have hyV : y ∈ Vᶜ := hy
    have hsep' := hsep (q x) hxK y hyV
    rw [edist_dist] at hsep'
    have hrdist : (r : ℝ) ≤ dist (q x) y := by
      have hsepLe := hsep'.le
      rw [ENNReal.coe_nnreal_eq,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hsepLe
      exact hsepLe
    have hC₀ : 0 ≤ C₀ := norm_nonneg fC
    have hbound : |f x| ≤ C₀ := by
      rw [← Real.norm_eq_abs]
      exact fC.norm_coe_le_norm x
    calc
      |f x| ≤ C₀ := hbound
      _ = (C₀ / (r : ℝ)) * (r : ℝ) := by
        field_simp
      _ ≤ (C₀ / (r : ℝ)) * dist (q x) y :=
        mul_le_mul_of_nonneg_left hrdist (div_nonneg hC₀ hr.le)
      _ = (L : ℝ) * dist (q x) y := rfl
  exact A.exists_regularSheet_mixedAction_testExtensions hU hIso R u f π hf hCross

end AffineTorusAction

end MinMax.FlatTorus
