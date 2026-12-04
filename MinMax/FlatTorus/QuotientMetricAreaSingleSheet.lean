import MinMax.FlatTorus.AffineOrbitFundamentalDomain
import MinMax.FlatTorus.QuotientRectifiableMetricSingleSheet
import MinMax.FlatTorus.SpliceParity
import MinMax.FlatTorus.QuotientMetricAreaActions
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A single regular sheet for quotient metric area actions

An `L¹` torus density is cut along the disjoint affine translates of a
regular Borel orbit sheet.  Signed inverse affine transport moves every cut
piece back to the chosen sheet without changing its action on tests pulled
back from the quotient.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open MinMax.MetricCurrent
open scoped BigOperators ENNReal

variable {basis : LatticeBasis}

/-- Restriction of an `L¹` density to a measurable set. -/
noncomputable def densityRestrict (D : Set (Torus basis)) (hD : MeasurableSet D)
    (u : Lp ℝ 1 (latticeArea basis)) : Lp ℝ 1 (latticeArea basis) :=
  densitySplice D hD 0 u

/-- The `L¹` restriction agrees almost everywhere with the ordinary
indicator restriction. -/
theorem ae_densityRestrict (D : Set (Torus basis)) (hD : MeasurableSet D)
    (u : Lp ℝ 1 (latticeArea basis)) :
    densityRestrict D hD u =ᵐ[latticeArea basis] D.indicator u :=
  ae_densitySplice_zero_eq_indicator D hD u

/-- Restricting an `L¹` density has the expected exact norm. -/
theorem norm_densityRestrict (D : Set (Torus basis)) (hD : MeasurableSet D)
    (u : Lp ℝ 1 (latticeArea basis)) :
    ‖densityRestrict D hD u‖ = ∫ x in D, ‖u x‖ ∂latticeArea basis := by
  change lpNorm (densityRestrict D hD u) 1 (latticeArea basis) = _
  rw [lpNorm_one_eq_integral_norm
    (Lp.aestronglyMeasurable (densityRestrict D hD u))]
  rw [integral_congr_ae ((ae_densityRestrict D hD u).mono
    fun _ hx => congrArg norm hx)]
  rw [← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ D <;> simp [hx]

/-- The density action of a restriction is the corresponding set integral. -/
theorem torusDensityCurrentAction_densityRestrict
    (D : Set (Torus basis)) (hD : MeasurableSet D)
    (u : Lp ℝ 1 (latticeArea basis))
    (f π₁ π₂ : LipschitzTest (Torus basis)) :
    torusDensityCurrentAction (densityRestrict D hD u) f π₁ π₂ =
      ∫ x in D, u x * f x *
        planeWedge (testDerivative π₁ x) (testDerivative π₂ x)
        ∂latticeArea basis := by
  rw [torusDensityCurrentAction, ← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [ae_densityRestrict D hD u] with x hx
  rw [hx]
  by_cases hmem : x ∈ D <;> simp [hmem]

private theorem measurable_torusPlaneWedge'
    (π₁ π₂ : LipschitzTest (Torus basis)) :
    Measurable (fun q => planeWedge (testDerivative π₁ q) (testDerivative π₂ q)) := by
  rw [show (fun q => planeWedge (testDerivative π₁ q) (testDerivative π₂ q)) =
      fun q => testDerivative π₁ q (coordinateVector 0) *
          testDerivative π₂ q (coordinateVector 1) -
        testDerivative π₁ q (coordinateVector 1) *
          testDerivative π₂ q (coordinateVector 0) by
    funext q
    rfl]
  have h₁ := measurable_testDerivative (basis := basis) π₁
  have h₂ := measurable_testDerivative (basis := basis) π₂
  exact (((ContinuousLinearMap.apply ℝ ℝ (coordinateVector 0)).measurable.comp h₁).mul
    ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector 1)).measurable.comp h₂)).sub
    (((ContinuousLinearMap.apply ℝ ℝ (coordinateVector 1)).measurable.comp h₁).mul
      ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector 0)).measurable.comp h₂))

private theorem integrable_torusDensityCurrentIntegrand
    (u : Lp ℝ 1 (latticeArea basis))
    (f π₁ π₂ : LipschitzTest (Torus basis)) :
    Integrable (fun q => u q * f q *
      planeWedge (testDerivative π₁ q) (testDerivative π₂ q))
      (latticeArea basis) := by
  let fC : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  have hCoeff : Integrable (fun q => u q * f q) (latticeArea basis) :=
    (L1.integrable_coeFn u).mul_bdd fC.continuous.aestronglyMeasurable
      (Eventually.of_forall fC.norm_coe_le_norm)
  let K := (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant
  apply hCoeff.mul_bdd (measurable_torusPlaneWedge' π₁ π₂).aestronglyMeasurable
  filter_upwards [] with q
  rw [Real.norm_eq_abs]
  exact (abs_planeWedge_le _ _).trans (mul_le_mul
    (norm_testDerivative_le π₁ q) (norm_testDerivative_le π₂ q)
    (norm_nonneg _) (by positivity))

/-- The torus density action is additive in its density argument. -/
theorem torusDensityCurrentAction_add
    (u v : Lp ℝ 1 (latticeArea basis))
    (f π₁ π₂ : LipschitzTest (Torus basis)) :
    torusDensityCurrentAction (u + v) f π₁ π₂ =
      torusDensityCurrentAction u f π₁ π₂ +
        torusDensityCurrentAction v f π₁ π₂ := by
  rw [torusDensityCurrentAction, torusDensityCurrentAction,
    torusDensityCurrentAction]
  rw [← integral_add (integrable_torusDensityCurrentIntegrand u f π₁ π₂)
    (integrable_torusDensityCurrentIntegrand v f π₁ π₂)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u v] with x hx
  rw [hx, Pi.add_apply]
  ring

@[simp] theorem torusDensityCurrentAction_zero
    (f π₁ π₂ : LipschitzTest (Torus basis)) :
    torusDensityCurrentAction (0 : Lp ℝ 1 (latticeArea basis)) f π₁ π₂ = 0 := by
  rw [torusDensityCurrentAction]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 1) (μ := latticeArea basis)] with x hx
  rw [hx, Pi.zero_apply, zero_mul, zero_mul]

/-- The torus density action commutes with finite sums. -/
theorem torusDensityCurrentAction_finset_sum {ι : Type*}
    (s : Finset ι) (u : ι → Lp ℝ 1 (latticeArea basis))
    (f π₁ π₂ : LipschitzTest (Torus basis)) :
    torusDensityCurrentAction (∑ i ∈ s, u i) f π₁ π₂ =
      ∑ i ∈ s, torusDensityCurrentAction (u i) f π₁ π₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        torusDensityCurrentAction_add, ih]

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

omit [Finite G] in
/-- Signed affine transport by an isometry preserves the `L¹` norm. -/
theorem norm_transportDensity_det (g : G) (u : Lp ℝ 1 (latticeArea basis)) :
    ‖A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u‖ = ‖u‖ := by
  let _ := A.torusMulAction
  change ‖(LinearMap.det (A.linear g).toLinearMap) •
    Lp.compMeasurePreserving (fun x : Torus basis => g⁻¹ • x)
      (A.measurePreserving_flatArea_torusMulAction g⁻¹) u‖ = ‖u‖
  rw [norm_smul, Lp.norm_compMeasurePreserving]
  rcases det_isometry_eq_one_or_neg_one (A.linear g) with h | h <;>
    rw [h] <;> norm_num

/-- The complement of the regular torus preimage has zero flat area for an
effective finite affine action. -/
theorem latticeArea_preimage_regularOrbitLocus_compl
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    latticeArea basis
      (torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus)ᶜ = 0 := by
  let _ := A.torusMulAction
  apply ae_iff.mp
  filter_upwards [A.ae_free_latticeArea hEffective] with x hx
  apply mem_image_of_mem
  apply le_antisymm _ bot_le
  intro g hg
  exact Subgroup.mem_bot.mpr (hx g hg)

omit [Finite G] in
/-- The density obtained by restricting to every affine translate of `F`,
then moving every piece back to `F` by signed inverse transport. -/
noncomputable def singleSheetDensity [Fintype G]
    (F : Set (Torus basis)) (hF : MeasurableSet F)
    (u : Lp ℝ 1 (latticeArea basis)) : Lp ℝ 1 (latticeArea basis) :=
  ∑ g : G,
    A.transportDensity g⁻¹ (LinearMap.det (A.linear g⁻¹).toLinearMap)
      (densityRestrict (A.smulHomeomorph g '' F)
        (A.measurableSet_smulHomeomorph_image F hF g) u)

omit [Finite G] in
/-- The inverse-transported sum is supported almost everywhere on the chosen
sheet. -/
theorem ae_singleSheetDensity_eq_zero_off [Fintype G]
    (F : Set (Torus basis)) (hF : MeasurableSet F)
    (u : Lp ℝ 1 (latticeArea basis)) :
    ∀ᵐ x ∂latticeArea basis,
      x ∉ F → A.singleSheetDensity F hF u x = 0 := by
  let _ := A.torusMulAction
  let D (g : G) := A.smulHomeomorph g '' F
  let hD (g : G) : MeasurableSet (D g) :=
    A.measurableSet_smulHomeomorph_image F hF g
  let w (g : G) := densityRestrict (D g) (hD g) u
  let v (g : G) :=
    A.transportDensity g⁻¹ (LinearMap.det (A.linear g⁻¹).toLinearMap) (w g)
  have hv (g : G) : ∀ᵐ x ∂latticeArea basis, x ∉ F → v g x = 0 := by
    have hmp := A.measurePreserving_flatArea_torusMulAction g
    filter_upwards [A.ae_transportDensity g⁻¹
        (LinearMap.det (A.linear g⁻¹).toLinearMap) (w g),
      hmp.quasiMeasurePreserving.ae (ae_densityRestrict (D g) (hD g) u)]
        with x hTrans hRestrict hx
    have hNot : A.smulHomeomorph g x ∉ D g := by
      rintro ⟨y, hy, he⟩
      exact hx ((A.smulHomeomorph g).injective he.symm ▸ hy)
    change w g (A.smulHomeomorph g x) = (D g).indicator u (A.smulHomeomorph g x) at hRestrict
    rw [hTrans, inv_inv, hRestrict, indicator_of_notMem hNot, mul_zero]
  have hAll : ∀ᵐ x ∂latticeArea basis, ∀ g : G, x ∉ F → v g x = 0 :=
    eventually_all.mpr hv
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ v, hAll] with x hSum hx hOff
  rw [show A.singleSheetDensity F hF u = ∑ g : G, v g from rfl, hSum]
  exact Finset.sum_eq_zero fun g _ => hx g hOff

omit [Finite G] in
/-- Indicator restriction preserves integer-valued multiplicity almost
everywhere. -/
theorem ae_integer_densityRestrict
    (D : Set (Torus basis)) (hD : MeasurableSet D)
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, u x = k) :
    ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, densityRestrict D hD u x = k := by
  filter_upwards [ae_densityRestrict D hD u, hu] with x hx ⟨k, hk⟩
  by_cases hmem : x ∈ D
  · exact ⟨k, by rw [hx, indicator_of_mem hmem, hk]⟩
  · exact ⟨0, by rw [hx, indicator_of_notMem hmem]; norm_num⟩

omit [Finite G] in
/-- Determinant-signed affine transport preserves integer-valued
multiplicity almost everywhere. -/
theorem ae_integer_transportDensity_det
    (g : G) (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, u x = k) :
    ∀ᵐ x ∂latticeArea basis,
      ∃ k : ℤ,
        A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u x = k := by
  let _ := A.torusMulAction
  let δ := LinearMap.det (A.linear g).toLinearMap
  have hmp := A.measurePreserving_flatArea_torusMulAction g⁻¹
  filter_upwards [A.ae_transportDensity g δ u,
    hmp.quasiMeasurePreserving.ae hu] with x hx ⟨k, hk⟩
  change u (A.smulHomeomorph g⁻¹ x) = k at hk
  rcases det_isometry_eq_one_or_neg_one (A.linear g) with hδ | hδ
  · change δ = 1 at hδ
    exact ⟨k, by rw [hx, hk, hδ, one_mul]⟩
  · refine ⟨-k, ?_⟩
    change δ = -1 at hδ
    rw [hx, hk, hδ]
    push_cast
    ring

omit [Finite G] in
/-- The consolidated sheet density preserves integer-valued multiplicity
almost everywhere. -/
theorem ae_integer_singleSheetDensity [Fintype G]
    (F : Set (Torus basis)) (hF : MeasurableSet F)
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, u x = k) :
    ∀ᵐ x ∂latticeArea basis,
      ∃ k : ℤ, A.singleSheetDensity F hF u x = k := by
  let v (g : G) :=
    A.transportDensity g⁻¹ (LinearMap.det (A.linear g⁻¹).toLinearMap)
      (densityRestrict (A.smulHomeomorph g '' F)
        (A.measurableSet_smulHomeomorph_image F hF g) u)
  have hv (g : G) : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, v g x = k :=
    A.ae_integer_transportDensity_det g⁻¹ _
      (ae_integer_densityRestrict _ _ u hu)
  have hAll : ∀ᵐ x ∂latticeArea basis, ∀ g : G, ∃ k : ℤ, v g x = k :=
    eventually_all.mpr hv
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ v, hAll] with x hSum hx
  choose k hk using hx
  refine ⟨∑ g : G, k g, ?_⟩
  rw [show A.singleSheetDensity F hF u = ∑ g : G, v g from rfl, hSum]
  push_cast
  exact Finset.sum_congr rfl fun g _ => hk g

omit [Finite G] in
/-- If a density vanishes almost everywhere off a measurable set, its
indicator restriction to that set is the original `L¹` class. -/
theorem densityRestrict_eq_self_of_ae_zero_compl
    (D : Set (Torus basis)) (hD : MeasurableSet D)
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ x ∂latticeArea basis, x ∉ D → u x = 0) :
    densityRestrict D hD u = u := by
  apply Lp.ext
  filter_upwards [ae_densityRestrict D hD u, hu] with x hx hZero
  rw [hx]
  by_cases hmem : x ∈ D
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem, hZero hmem]

/-- Consolidation preserves the projected action of the restriction to the
regular preimage. -/
theorem quotientMetricAreaAction_singleSheetDensity [Fintype G]
    (F : Set (Torus basis)) (hF : MeasurableSet F)
    (hPartition : letI := A.torusMulAction
      torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus =
        ⋃ g : G, A.smulHomeomorph g '' F)
    (hDisjoint : letI := A.torusMulAction
      Pairwise (Disjoint on fun g : G => A.smulHomeomorph g '' F))
    (u : Lp ℝ 1 (latticeArea basis)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ f π₁ π₂ : LipschitzTest (TorusOrbit G basis),
    A.quotientMetricAreaAction (A.singleSheetDensity F hF u) f π₁ π₂ =
      A.quotientMetricAreaAction
        (densityRestrict
          (torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus)
          A.measurableSet_preimage_regularOrbitLocus u) f π₁ π₂ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f π₁ π₂
  let q := torusOrbitProjection G basis
  let fT := f.comp q A.lipschitzWith_orbitProjection
  let π₁T := π₁.comp q A.lipschitzWith_orbitProjection
  let π₂T := π₂.comp q A.lipschitzWith_orbitProjection
  let D (g : G) := A.smulHomeomorph g '' F
  let hD (g : G) : MeasurableSet (D g) :=
    A.measurableSet_smulHomeomorph_image F hF g
  have hTerm (g : G) :
      torusDensityCurrentAction
          (A.transportDensity g⁻¹ (LinearMap.det (A.linear g⁻¹).toLinearMap)
            (densityRestrict (D g) (hD g) u)) fT π₁T π₂T =
        torusDensityCurrentAction (densityRestrict (D g) (hD g) u) fT π₁T π₂T := by
    rw [A.torusDensityCurrentAction_transportDensity]
    change torusDensityCurrentAction (densityRestrict (D g) (hD g) u)
      ((f.comp q A.lipschitzWith_orbitProjection).comp
        (A.smulHomeomorph g⁻¹) (A.lipschitzWith_smulHomeomorph g⁻¹))
      ((π₁.comp q A.lipschitzWith_orbitProjection).comp
        (A.smulHomeomorph g⁻¹) (A.lipschitzWith_smulHomeomorph g⁻¹))
      ((π₂.comp q A.lipschitzWith_orbitProjection).comp
        (A.smulHomeomorph g⁻¹) (A.lipschitzWith_smulHomeomorph g⁻¹)) = _
    rw [A.lipschitzTest_comp_orbitProjection_smulHomeomorph,
      A.lipschitzTest_comp_orbitProjection_smulHomeomorph,
      A.lipschitzTest_comp_orbitProjection_smulHomeomorph]
  have hInt (g : G) : IntegrableOn
      (fun x => u x * fT x *
        planeWedge (testDerivative π₁T x) (testDerivative π₂T x))
      (D g) (latticeArea basis) :=
    (integrable_torusDensityCurrentIntegrand u fT π₁T π₂T).integrableOn
  change torusDensityCurrentAction (A.singleSheetDensity F hF u) fT π₁T π₂T =
    torusDensityCurrentAction
      (densityRestrict (q ⁻¹' A.regularOrbitLocus)
        A.measurableSet_preimage_regularOrbitLocus u) fT π₁T π₂T
  rw [singleSheetDensity, torusDensityCurrentAction_finset_sum]
  calc
    (∑ g : G, torusDensityCurrentAction
        (A.transportDensity g⁻¹ (LinearMap.det (A.linear g⁻¹).toLinearMap)
          (densityRestrict (D g) (hD g) u)) fT π₁T π₂T) =
        ∑ g : G, torusDensityCurrentAction
          (densityRestrict (D g) (hD g) u) fT π₁T π₂T :=
      Finset.sum_congr rfl fun g _ => hTerm g
    _ = ∑ g : G, ∫ x in D g, u x * fT x *
          planeWedge (testDerivative π₁T x) (testDerivative π₂T x)
          ∂latticeArea basis := by
      apply Finset.sum_congr rfl
      intro g _
      exact torusDensityCurrentAction_densityRestrict (D g) (hD g) u fT π₁T π₂T
    _ = ∫ x in ⋃ g : G, D g, u x * fT x *
          planeWedge (testDerivative π₁T x) (testDerivative π₂T x)
          ∂latticeArea basis :=
      (integral_iUnion_fintype hD hDisjoint hInt).symm
    _ = ∫ x in q ⁻¹' A.regularOrbitLocus, u x * fT x *
          planeWedge (testDerivative π₁T x) (testDerivative π₂T x)
          ∂latticeArea basis := by rw [← hPartition]
    _ = _ := (torusDensityCurrentAction_densityRestrict
      (q ⁻¹' A.regularOrbitLocus) A.measurableSet_preimage_regularOrbitLocus
      u fT π₁T π₂T).symm

omit [Finite G] in
/-- The sharp mass estimate for consolidation follows from exact additivity
of the `L¹` norms of the disjoint sheet restrictions. -/
theorem norm_singleSheetDensity_le [Fintype G]
    (F : Set (Torus basis)) (hF : MeasurableSet F)
    (hPartition : letI := A.torusMulAction
      torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus =
        ⋃ g : G, A.smulHomeomorph g '' F)
    (hDisjoint : letI := A.torusMulAction
      Pairwise (Disjoint on fun g : G => A.smulHomeomorph g '' F))
    (u : Lp ℝ 1 (latticeArea basis)) :
    ‖A.singleSheetDensity F hF u‖ ≤ ‖u‖ := by
  let _ := A.torusMulAction
  let D (g : G) := A.smulHomeomorph g '' F
  let hD (g : G) : MeasurableSet (D g) :=
    A.measurableSet_smulHomeomorph_image F hF g
  let w (g : G) := densityRestrict (D g) (hD g) u
  let v (g : G) :=
    A.transportDensity g⁻¹ (LinearMap.det (A.linear g⁻¹).toLinearMap) (w g)
  calc
    ‖A.singleSheetDensity F hF u‖ = ‖∑ g : G, v g‖ := rfl
    _ ≤ ∑ g : G, ‖v g‖ := norm_sum_le _ _
    _ = ∑ g : G, ‖w g‖ :=
      Finset.sum_congr rfl fun g _ => A.norm_transportDensity_det g⁻¹ (w g)
    _ = ∑ g : G, ∫ x in D g, ‖u x‖ ∂latticeArea basis := by
      apply Finset.sum_congr rfl
      intro g _
      exact norm_densityRestrict (D g) (hD g) u
    _ = ∫ x in ⋃ g : G, D g, ‖u x‖ ∂latticeArea basis :=
      (integral_iUnion_fintype hD hDisjoint
        (fun _ => (L1.integrable_coeFn u).norm.integrableOn)).symm
    _ = ∫ x in torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus,
          ‖u x‖ ∂latticeArea basis := by rw [← hPartition]
    _ ≤ ∫ x, ‖u x‖ ∂latticeArea basis :=
      setIntegral_le_integral (L1.integrable_coeFn u).norm
        (Eventually.of_forall fun x => norm_nonneg (u x))
    _ = ‖u‖ := by
      change (∫ x, ‖u x‖ ∂latticeArea basis) = lpNorm u 1 (latticeArea basis)
      exact (lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable u)).symm

/-- A density supported on the regular preimage can be consolidated onto one
Borel sheet with identical quotient action, no larger `L¹` norm, and
preservation of integer multiplicity. -/
theorem exists_singleSheetDensity_of_ae_regular [Fintype G]
    (F : Set (Torus basis)) (hF : MeasurableSet F)
    (hFInj : letI := A.torusMulAction
      Set.InjOn (torusOrbitProjection G basis) F)
    (hFImage : letI := A.torusMulAction
      torusOrbitProjection G basis '' F = A.regularOrbitLocus)
    (u : Lp ℝ 1 (latticeArea basis))
    (huRegular : letI := A.torusMulAction
      ∀ᵐ x ∂latticeArea basis,
        x ∉ torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus → u x = 0) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ v : Lp ℝ 1 (latticeArea basis),
      (∀ᵐ x ∂latticeArea basis, x ∉ F → v x = 0) ∧
      ‖v‖ ≤ ‖u‖ ∧
      (∀ f π₁ π₂ : LipschitzTest (TorusOrbit G basis),
        A.quotientMetricAreaAction v f π₁ π₂ =
          A.quotientMetricAreaAction u f π₁ π₂) ∧
      ((∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, u x = k) →
        ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, v x = k) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let v := A.singleSheetDensity F hF u
  have hPartition := A.preimage_regularOrbitLocus_eq_iUnion_smul_sheet F hFImage
  have hDisjoint := A.pairwise_disjoint_smul_sheet F hFInj hFImage
  refine ⟨v, A.ae_singleSheetDensity_eq_zero_off F hF u,
    A.norm_singleSheetDensity_le F hF hPartition hDisjoint u, ?_,
    A.ae_integer_singleSheetDensity F hF u⟩
  intro f π₁ π₂
  rw [A.quotientMetricAreaAction_singleSheetDensity F hF hPartition hDisjoint]
  rw [densityRestrict_eq_self_of_ae_zero_compl _
    A.measurableSet_preimage_regularOrbitLocus u huRegular]

/-- For an effective action, every `L¹` density satisfies the regular-support
hypothesis modulo the null singular preimage, so it consolidates onto any
chosen regular Borel sheet. -/
theorem exists_singleSheetDensity [Fintype G]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (F : Set (Torus basis)) (hF : MeasurableSet F)
    (hFInj : letI := A.torusMulAction
      Set.InjOn (torusOrbitProjection G basis) F)
    (hFImage : letI := A.torusMulAction
      torusOrbitProjection G basis '' F = A.regularOrbitLocus)
    (u : Lp ℝ 1 (latticeArea basis)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ v : Lp ℝ 1 (latticeArea basis),
      (∀ᵐ x ∂latticeArea basis, x ∉ F → v x = 0) ∧
      ‖v‖ ≤ ‖u‖ ∧
      (∀ f π₁ π₂ : LipschitzTest (TorusOrbit G basis),
        A.quotientMetricAreaAction v f π₁ π₂ =
          A.quotientMetricAreaAction u f π₁ π₂) ∧
      ((∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, u x = k) →
        ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, v x = k) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  apply A.exists_singleSheetDensity_of_ae_regular F hF hFInj hFImage u
  have hRegular : ∀ᵐ x ∂latticeArea basis,
      x ∈ torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus :=
    ae_iff.mpr (A.latticeArea_preimage_regularOrbitLocus_compl hEffective)
  filter_upwards [hRegular] with x hx hNot
  exact (hNot hx).elim

/-- An effective finite affine action admits a Borel regular sheet on which
every signed `L¹` density can be concentrated with the same quotient action,
no larger cost, and preserved integer multiplicity. -/
theorem exists_borel_singleSheetDensity [Fintype G]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (u : Lp ℝ 1 (latticeArea basis)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ F : Set (Torus basis),
      MeasurableSet F ∧
      Set.InjOn (torusOrbitProjection G basis) F ∧
      torusOrbitProjection G basis '' F = A.regularOrbitLocus ∧
      ∃ v : Lp ℝ 1 (latticeArea basis),
        (∀ᵐ x ∂latticeArea basis, x ∉ F → v x = 0) ∧
        ‖v‖ ≤ ‖u‖ ∧
        (∀ f π₁ π₂ : LipschitzTest (TorusOrbit G basis),
          A.quotientMetricAreaAction v f π₁ π₂ =
            A.quotientMetricAreaAction u f π₁ π₂) ∧
        ((∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, u x = k) →
          ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, v x = k) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨F, hF, hFInj, hFImage, _, _, _, _⟩ :=
    A.exists_borel_regularOrbit_sheet_partition
  obtain ⟨v, hvF, hvNorm, hvAction, hvInt⟩ :=
    A.exists_singleSheetDensity hEffective F hF hFInj hFImage u
  exact ⟨F, hF, hFInj, hFImage, v, hvF, hvNorm, hvAction, hvInt⟩

end AffineTorusAction

end MinMax.FlatTorus
