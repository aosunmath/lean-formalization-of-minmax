import MinMax.FlatTorus.QuotientRegularRectifiableLifts
import MinMax.FlatTorus.QuotientRelativePolyhedralEndpoints
import MinMax.FlatTorus.QuotientGeodesicSegments
import MinMax.FlatTorus.TorusRectifiableMetricAction
import MinMax.FlatTorus.QuotientRegularMeasureDescent

/-!
# A single regular sheet for rectifiable quotient currents

The regular preimage of a finite affine torus quotient is the disjoint union
of the translates of any Borel orbit sheet.  This turns restriction of a
rectifiable current to the regular preimage into a finite sum of its sheet
restrictions.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal unitInterval

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

omit [Finite G] in
/-- The translates of a set meeting every regular orbit cover the full
preimage of the regular quotient locus. -/
theorem preimage_regularOrbitLocus_eq_iUnion_smul_sheet
    (F : Set (Torus basis))
    (hFImage : letI := A.torusMulAction
      torusOrbitProjection G basis '' F = A.regularOrbitLocus) :
    letI := A.torusMulAction
    torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus =
      ⋃ g : G, A.smulHomeomorph g '' F := by
  let _ := A.torusMulAction
  let q := torusOrbitProjection G basis
  ext x
  constructor
  · intro hx
    have hxF : q x ∈ q '' F := by
      rw [hFImage]
      exact hx
    obtain ⟨y, hyF, hyq⟩ := hxF
    have hOrbit : MulAction.orbitRel G (Torus basis) x y := Quotient.exact' hyq.symm
    obtain ⟨g, hg⟩ :=
      MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hOrbit)
    exact mem_iUnion.mpr ⟨g, ⟨y, hyF, hg⟩⟩
  · intro hx
    obtain ⟨g, y, hyF, rfl⟩ := mem_iUnion.mp hx
    have hyRegular : q y ∈ A.regularOrbitLocus := by
      rw [← hFImage]
      exact mem_image_of_mem q hyF
    change torusOrbitProjection G basis (A.smulHomeomorph g y) ∈ A.regularOrbitLocus
    rw [A.torusOrbitProjection_affine]
    exact hyRegular

omit [Finite G] in
/-- Distinct translates of an injective sheet over a regular orbit set are
disjoint. -/
theorem pairwise_disjoint_smul_regular_partial_sheet
    (F : Set (Torus basis))
    (hFInj : letI := A.torusMulAction
      Set.InjOn (torusOrbitProjection G basis) F)
    (hFImage : letI := A.torusMulAction
      torusOrbitProjection G basis '' F ⊆ A.regularOrbitLocus) :
    letI := A.torusMulAction
    Pairwise (Disjoint on fun g : G => A.smulHomeomorph g '' F) := by
  let _ := A.torusMulAction
  let q := torusOrbitProjection G basis
  intro g k hgk
  refine disjoint_left.mpr fun x hxg hxk => ?_
  obtain ⟨y, hyF, hgy⟩ := hxg
  obtain ⟨z, hzF, hkz⟩ := hxk
  have hqy : q y = q x := by
    calc
      q y = q (A.smulHomeomorph g y) := (A.torusOrbitProjection_affine g y).symm
      _ = q x := congrArg q hgy
  have hqz : q z = q x := by
    calc
      q z = q (A.smulHomeomorph k z) := (A.torusOrbitProjection_affine k z).symm
      _ = q x := congrArg q hkz
  have hyz : y = z := hFInj hyF hzF (hqy.trans hqz.symm)
  subst z
  change g • y = x at hgy
  change k • y = x at hkz
  have hFix : (k⁻¹ * g) • y = y := by
    rw [mul_smul, hgy, ← hkz, inv_smul_smul]
  have hyRegular : q y ∈ A.regularOrbitLocus := hFImage (mem_image_of_mem q hyF)
  have hStab := A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus y hyRegular
  have hm : k⁻¹ * g ∈ MulAction.stabilizer G y := hFix
  rw [hStab, Subgroup.mem_bot] at hm
  exact hgk (inv_mul_eq_one.mp hm).symm

omit [Finite G] in
/-- Distinct translates of a regular orbit sheet are disjoint. -/
theorem pairwise_disjoint_smul_sheet
    (F : Set (Torus basis))
    (hFInj : letI := A.torusMulAction
      Set.InjOn (torusOrbitProjection G basis) F)
    (hFImage : letI := A.torusMulAction
      torusOrbitProjection G basis '' F = A.regularOrbitLocus) :
    letI := A.torusMulAction
    Pairwise (Disjoint on fun g : G => A.smulHomeomorph g '' F) := by
  let _ := A.torusMulAction
  exact A.pairwise_disjoint_smul_regular_partial_sheet F hFInj hFImage.le

/-- A length-preserving rectifiable regular Borel sheet whose affine
translates are an exact disjoint partition of the regular preimage. -/
theorem exists_borel_regularOrbit_sheet_partition :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ F : Set (Torus basis),
      MeasurableSet F ∧
      Set.InjOn (torusOrbitProjection G basis) F ∧
      torusOrbitProjection G basis '' F = A.regularOrbitLocus ∧
      torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus =
        ⋃ g : G, A.smulHomeomorph g '' F ∧
      Pairwise (Disjoint on fun g : G => A.smulHomeomorph g '' F) ∧
      (∀ D : Set (TorusOrbit G basis), MeasurableSet D →
        D ⊆ A.regularOrbitLocus →
        (μH[1] : Measure (Torus basis))
            (torusOrbitProjection G basis ⁻¹' D ∩ F) =
          (μH[1] : Measure (TorusOrbit G basis)) D) ∧
      ∀ (E : Set (TorusOrbit G basis)), MeasurableSet E →
        E ⊆ A.regularOrbitLocus →
        ∀ (γ : ℕ → C(unitInterval, TorusOrbit G basis)) (K : ℕ → ℝ≥0),
          (∀ n, LipschitzWith (K n) (γ n)) →
          (μH[1] : Measure (TorusOrbit G basis))
              (E \ ⋃ n, range (γ n)) = 0 →
          TorusArcRectifiableCarrier
            (torusOrbitProjection G basis ⁻¹' E ∩ F) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨F, hFMeas, hFInj, hFImage, hFLength, hFRectifiable⟩ :=
    A.exists_borel_regularOrbit_sheet_rectifiable_lifts
  exact ⟨F, hFMeas, hFInj, hFImage,
    A.preimage_regularOrbitLocus_eq_iUnion_smul_sheet F hFImage,
    A.pairwise_disjoint_smul_sheet F hFInj hFImage,
    hFLength, hFRectifiable⟩

/-- The normalized quotient of an affine-invariant measure agrees on the
regular locus with the pushforward of its restriction to any Borel sheet. -/
theorem normalizedOrbitMeasure_apply_eq_regularSheet
    (μ : Measure (Torus basis)) (hInv : ∀ g : G, μ.map (A.smulHomeomorph g) = μ)
    (F : Set (Torus basis)) (hF : MeasurableSet F)
    (hInj : letI := A.torusMulAction; Set.InjOn (torusOrbitProjection G basis) F)
    (hImage : letI := A.torusMulAction; torusOrbitProjection G basis '' F = A.regularOrbitLocus) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ E : Set (TorusOrbit G basis), MeasurableSet E → E ⊆ A.regularOrbitLocus →
      A.normalizedOrbitMeasure μ E = μ (torusOrbitProjection G basis ⁻¹' E ∩ F) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro E hE hReg
  let q := torusOrbitProjection G basis
  let S (g : G) := q ⁻¹' E ∩ A.smulHomeomorph g '' F
  have hS (g : G) : MeasurableSet (S g) :=
    (hE.preimage (continuous_torusOrbitProjection G basis).measurable).inter
      ((A.smulHomeomorph g).measurableEmbedding.measurableSet_image.mpr hF)
  have hD : Pairwise (Disjoint on S) :=
    (A.pairwise_disjoint_smul_sheet F hInj hImage).mono
      (fun _ _ h => h.mono inter_subset_right inter_subset_right)
  have hUnion : q ⁻¹' E = ⋃ g : G, S g := by
    change q ⁻¹' E = ⋃ g : G, q ⁻¹' E ∩ A.smulHomeomorph g '' F
    rw [← inter_iUnion, ← A.preimage_regularOrbitLocus_eq_iUnion_smul_sheet F hImage,
      inter_eq_left.mpr (preimage_mono hReg)]
  have hMeasure (g : G) : μ (S g) = μ (q ⁻¹' E ∩ F) := by
    have hPreimage : A.smulHomeomorph g ⁻¹' S g = q ⁻¹' E ∩ F := by
      change A.smulHomeomorph g ⁻¹' (q ⁻¹' E ∩ A.smulHomeomorph g '' F) = _
      rw [preimage_inter, preimage_image_eq _ (A.smulHomeomorph g).injective, ← preimage_comp]
      rw [show q ∘ A.smulHomeomorph g = q from funext (A.torusOrbitProjection_affine g)]
    rw [← hPreimage, ← Measure.map_apply (A.smulHomeomorph g).continuous.measurable (hS g), hInv g]
  conv_lhs => rw [A.normalizedOrbitMeasure_apply μ E hE, hUnion, measure_iUnion hD hS]
  simp only [hMeasure, ENNReal.tsum_const, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
  rw [div_eq_mul_inv, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩))
    (ENNReal.natCast_ne_top (Nat.card G)), one_mul]

/-- The full preimage of the regular quotient locus is measurable. -/
theorem measurableSet_preimage_regularOrbitLocus :
    letI := A.torusMulAction
    MeasurableSet
      (torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus) := by
  let _ := A.torusMulAction
  exact A.isOpen_regularOrbitLocus.measurableSet.preimage
    (continuous_torusOrbitProjection G basis).measurable

omit [Finite G] in
/-- Affine translates of a measurable torus set are measurable. -/
theorem measurableSet_smulHomeomorph_image
    (F : Set (Torus basis)) (hF : MeasurableSet F) (g : G) :
    letI := A.torusMulAction
    MeasurableSet (A.smulHomeomorph g '' F) := by
  let _ := A.torusMulAction
  exact (A.smulHomeomorph g).measurableEmbedding.measurableSet_image.mpr hF

/-- Restriction of a rectifiable current to the regular preimage is exactly
the finite sum of its restrictions to the disjoint affine sheets. -/
theorem metricOneCurrent_restrict_regularOrbit_action_eq_sum
    [Fintype G]
    (R : TorusIntegerRectifiableOne basis)
    (F : Set (Torus basis)) (hFMeas : MeasurableSet F)
    (hPartition : letI := A.torusMulAction
      torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus =
        ⋃ g : G, A.smulHomeomorph g '' F)
    (hDisjoint : letI := A.torusMulAction
      Pairwise (Disjoint on fun g : G => A.smulHomeomorph g '' F)) :
    letI := A.torusMulAction
    (R.restrict
        (torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus)
        A.measurableSet_preimage_regularOrbitLocus).metricOneCurrent.action =
      ∑ g : G,
        (R.restrict (A.smulHomeomorph g '' F)
          (A.measurableSet_smulHomeomorph_image F hFMeas g)).metricOneCurrent.action := by
  let _ := A.torusMulAction
  let D (g : G) : Set (Torus basis) := A.smulHomeomorph g '' F
  have hD (g : G) : MeasurableSet (D g) :=
    A.measurableSet_smulHomeomorph_image F hFMeas g
  have hSplit := R.metricOneCurrent_restrict_iUnion_action_eq_sum D hD hDisjoint
  simpa only [D, hPartition] using hSplit

/-- Pulling a quotient test back through an affine torus element after the
orbit projection gives the original quotient pullback, including its recorded
Lipschitz constant. -/
theorem lipschitzTest_comp_orbitProjection_smulHomeomorph
    (g : G) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ f : LipschitzTest (TorusOrbit G basis),
    (f.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection).comp
        (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g) =
      f.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f
  cases f with
  | mk f K hf =>
      simp only [LipschitzTest.comp, mul_one]
      congr 1
      funext x
      exact congrArg f (A.torusOrbitProjection_affine g x)

/-- If `S` represents the affine inverse push of `R`, then their projections
to the orbit quotient have the same intrinsic action. -/
theorem quotientMetricOneCurrent_action_eq_of_inverse_push
    (g : G) (R S : TorusIntegerRectifiableOne basis)
    (hS : S.toVectorMeasure = A.pushVectorMeasure g⁻¹ R.toVectorMeasure) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (S.metricOneCurrent.pushforward
        (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection).action =
      (R.metricOneCurrent.pushforward
        (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  have hAction := A.metricOneCurrent_pushMetricOneCurrent_action_eq g⁻¹ R S hS
  funext f π
  change S.metricOneCurrent.action
      (f.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
      (π.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection) = _
  rw [← hAction]
  change R.metricOneCurrent.action
      ((f.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection).comp
        (A.smulHomeomorph g⁻¹) (A.lipschitzWith_smulHomeomorph g⁻¹))
      ((π.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection).comp
        (A.smulHomeomorph g⁻¹) (A.lipschitzWith_smulHomeomorph g⁻¹)) =
    R.metricOneCurrent.action
      (f.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
      (π.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
  rw [A.lipschitzTest_comp_orbitProjection_smulHomeomorph,
    A.lipschitzTest_comp_orbitProjection_smulHomeomorph]

/-- Given rectifiable representatives of all inverse-transported sheet
restrictions, supported on the chosen sheet, the projected regular action is
their finite projected sum.  This isolates the orientation-transport input as
an explicit supplied hypothesis. -/
theorem quotient_restrict_regularOrbit_action_eq_sum_transports
    [Fintype G]
    (R : TorusIntegerRectifiableOne basis)
    (F : Set (Torus basis)) (hFMeas : MeasurableSet F)
    (hPartition : letI := A.torusMulAction
      torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus =
        ⋃ g : G, A.smulHomeomorph g '' F)
    (hDisjoint : letI := A.torusMulAction
      Pairwise (Disjoint on fun g : G => A.smulHomeomorph g '' F))
    (S : G → TorusIntegerRectifiableOne basis)
    (hSCarrier : ∀ g, (S g).carrier ⊆ F)
    (hSPush : letI := A.torusMulAction
      ∀ g,
      (S g).toVectorMeasure = A.pushVectorMeasure g⁻¹
        (R.restrict (A.smulHomeomorph g '' F)
          (A.measurableSet_smulHomeomorph_image F hFMeas g)).toVectorMeasure) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ g, (S g).carrier ⊆ F) ∧
      ((R.restrict
          (torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus)
          A.measurableSet_preimage_regularOrbitLocus).metricOneCurrent.pushforward
            (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection).action =
        ∑ g : G,
          ((S g).metricOneCurrent.pushforward
            (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  refine ⟨hSCarrier, ?_⟩
  let D (g : G) : Set (Torus basis) := A.smulHomeomorph g '' F
  have hD (g : G) : MeasurableSet (D g) :=
    A.measurableSet_smulHomeomorph_image F hFMeas g
  let P (g : G) := R.restrict (D g) (hD g)
  have hSplit := A.metricOneCurrent_restrict_regularOrbit_action_eq_sum
    R F hFMeas hPartition hDisjoint
  funext f π
  simp only [MetricOneCurrent.pushforward, Finset.sum_apply]
  change
    (R.restrict
      (torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus)
      A.measurableSet_preimage_regularOrbitLocus).metricOneCurrent.action
        (f.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
        (π.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection) =
      ∑ g : G, (S g).metricOneCurrent.action
        (f.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
        (π.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
  rw [congrFun (congrFun hSplit
    (f.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection))
    (π.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro g _
  have hPush : (S g).toVectorMeasure = A.pushVectorMeasure g⁻¹ (P g).toVectorMeasure := by
    simpa only [P, D] using hSPush g
  exact congrFun (congrFun
    (A.quotientMetricOneCurrent_action_eq_of_inverse_push g (P g) (S g) hPush).symm f) π

end MinMax.FlatTorus.AffineTorusAction
