import MinMax.FlatTorus.TorusIntegerRectifiableRestrictions
import MinMax.FlatTorus.TorusRectifiableMetricCurrent
import MinMax.FlatTorus.AffineVectorMeasure

/-!
# Restriction and affine transport of intrinsic rectifiable torus currents

This module proves that restricting an integer rectifiable torus one-measure
does not change its intrinsic metric-current evaluation when the coefficient
test vanishes off the restricting set. It also proves that affine pushforward
of a representing current represents the existing affine vector-measure push.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open MinMax.MetricCurrent
open scoped ContDiff NNReal

variable {basis : LatticeBasis}

/-- Restricting a finite-variation vector measure does not change evaluation
of a continuous one-form that vanishes off the restricting set. -/
theorem vectorMeasureOneFormEval_restrict_eq_of_eq_zero_compl
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (D : Set (Torus basis)) (hD : MeasurableSet D) (form : ContinuousOneForm basis)
    (hform : ∀ q ∉ D, form q = 0) :
    vectorMeasureOneFormEval (U.restrict D) form = vectorMeasureOneFormEval U form := by
  have hCoordinate (i : Fin 2) :
      vectorMeasureCoordinate (U.restrict D) i = (vectorMeasureCoordinate U i).restrict D := by
    apply VectorMeasure.ext
    intro E hE
    rw [vectorMeasureCoordinate_apply, VectorMeasure.restrict_apply _ hD hE,
      VectorMeasure.restrict_apply _ hD hE, vectorMeasureCoordinate_apply]
  have hIntegral (i : Fin 2) :
      (vectorMeasureCoordinate U i).Integrable (fun q => form q (coordinateVector i)) := by
    let _ : IsFiniteMeasure (vectorMeasureCoordinate U i).variation :=
      isFiniteMeasure_of_le _ (variation_vectorMeasureCoordinate_le U i)
    apply Integrable.of_bound
      (((ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).continuous.comp
        form.continuous).aestronglyMeasurable) ‖form‖
    filter_upwards [] with q
    exact ((form q).le_opNorm (coordinateVector i)).trans (by
      simpa [coordinateVector] using form.norm_coe_le_norm q)
  have hCoordinateIntegral (i : Fin 2) :
      (∫ᵛ q, form q (coordinateVector i) ∂<•vectorMeasureCoordinate (U.restrict D) i) =
        ∫ᵛ q, form q (coordinateVector i) ∂<•vectorMeasureCoordinate U i := by
    rw [hCoordinate]
    change (∫ᵛ q in D, form q (coordinateVector i) ∂<•vectorMeasureCoordinate U i) = _
    rw [← VectorMeasure.setIntegral_add_compl hD (hIntegral i)]
    have hZero :
        (∫ᵛ q in Dᶜ, form q (coordinateVector i) ∂<•vectorMeasureCoordinate U i) = 0 := by
      apply VectorMeasure.setIntegral_eq_zero_of_ae_eq_zero
      filter_upwards [] with q hq
      rw [hform q hq, zero_apply]
    rw [hZero, add_zero]
  simp only [vectorMeasureOneFormEval, hCoordinateIntegral]

/-- Smooth-coordinate case of restriction compatibility. -/
theorem TorusIntegerRectifiableOne.metricOneCurrent_restrict_action_eq_of_contDiff
    (R : TorusIntegerRectifiableOne basis) (D : Set (Torus basis)) (hD : MeasurableSet D)
    (f π : LipschitzTest (Torus basis)) (hf : ∀ q ∉ D, f q = 0)
    (hπ : ContDiff ℝ 2 (fun p : Plane => π (p : Torus basis))) :
    ((R.restrict D hD).metricOneCurrent).action f π = R.metricOneCurrent.action f π := by
  rw [(R.restrict D hD).metricOneCurrent_represents f π hπ,
    R.metricOneCurrent_represents f π hπ,
    TorusIntegerRectifiableOne.toVectorMeasure_restrict]
  apply vectorMeasureOneFormEval_restrict_eq_of_eq_zero_compl
    (U := R.toVectorMeasure) (D := D) (hD := hD)
  intro q hq
  simp [smoothBoundaryOneForm, hf q hq]

/-- The intrinsic current of a measurable restriction agrees with the original
current on every test whose coefficient vanishes off the restricting set. -/
theorem TorusIntegerRectifiableOne.metricOneCurrent_restrict_action_eq
    (R : TorusIntegerRectifiableOne basis) (D : Set (Torus basis)) (hD : MeasurableSet D)
    (f π : LipschitzTest (Torus basis)) (hf : ∀ q ∉ D, f q = 0) :
    ((R.restrict D hD).metricOneCurrent).action f π = R.metricOneCurrent.action f π := by
  obtain ⟨πs, K, hπsSmooth, hπsLip, ε, _, hε, hπsNear⟩ :=
    exists_smoothTorusLipschitzTest_approximation π
  have hPointwise (q : Torus basis) : Tendsto (fun n => πs n q) atTop (𝓝 (π q)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => hπsNear n q) hε)
  have hSmooth (n : ℕ) :
      ((R.restrict D hD).metricOneCurrent).action f (πs n) =
        R.metricOneCurrent.action f (πs n) := by
    exact R.metricOneCurrent_restrict_action_eq_of_contDiff D hD f (πs n) hf
      ((hπsSmooth n).of_le (by simp))
  have hRestricted :=
    (R.restrict D hD).metricOneCurrent.coordinate_continuous f πs π K hπsLip hPointwise
  have hOriginal := R.metricOneCurrent.coordinate_continuous f πs π K hπsLip hPointwise
  exact tendsto_nhds_unique hRestricted (by simpa only [hSmooth] using hOriginal)

/-- Complement form of `metricOneCurrent_restrict_action_eq`: a coefficient
supported in `Dᶜ` only sees the complementary restriction. -/
theorem TorusIntegerRectifiableOne.metricOneCurrent_restrict_compl_action_eq
    (R : TorusIntegerRectifiableOne basis) (D : Set (Torus basis)) (hD : MeasurableSet D)
    (f π : LipschitzTest (Torus basis)) (hf : ∀ q ∈ D, f q = 0) :
    ((R.restrict Dᶜ hD.compl).metricOneCurrent).action f π = R.metricOneCurrent.action f π := by
  apply R.metricOneCurrent_restrict_action_eq Dᶜ hD.compl f π
  intro q hq
  exact hf q (by simpa using hq)

namespace AffineTorusAction

variable {G : Type*} [Group G] (A : AffineTorusAction G basis)

/-- An affine torus isometry is canonically `1`-Lipschitz. -/
theorem lipschitzWith_smulHomeomorph (g : G) :
    LipschitzWith 1 (A.smulHomeomorph g) := by
  let _ := A.torusMulAction
  change LipschitzWith 1 (fun x : Torus basis => g • x)
  simpa only [one_mul] using (A.isometry_smul g).lipschitzWith

/-- Push a metric one-current forward by an affine torus isometry. -/
noncomputable def pushMetricOneCurrent (g : G) (T : MetricOneCurrent (Torus basis)) :
    MetricOneCurrent (Torus basis) :=
  T.pushforward (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g)

/-- A smooth periodic coordinate stays smooth after affine pullback. -/
theorem contDiff_two_comp_smulHomeomorph (g : G) (π : LipschitzTest (Torus basis))
    (hπ : ContDiff ℝ 2 (fun p : Plane => π (p : Torus basis))) :
    ContDiff ℝ 2 (fun p : Plane =>
      (π.comp (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g)) (p : Torus basis)) := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  let L := (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiff ℝ 2 (fun p : Plane => π (A.smulHomeomorph g (p : Torus basis)))
  simp_rw [A.smul_homeomorph_lift g t ht]
  exact hπ.comp (L.contDiff.add contDiff_const)

/-- The form associated with pulled-back scalar tests is the affine pullback
of the original form. -/
theorem smoothBoundaryOneForm_comp_smulHomeomorph (g : G)
    (f π : LipschitzTest (Torus basis))
    (hπ : ContDiff ℝ 2 (fun p : Plane => π (p : Torus basis))) :
    let e := A.smulHomeomorph g
    let he := A.lipschitzWith_smulHomeomorph g
    smoothBoundaryOneForm
        ⟨f.comp e he, (f.comp e he).lipschitzWith.continuous⟩
        ⟨π.comp e he, (π.comp e he).lipschitzWith.continuous⟩
        (A.contDiff_two_comp_smulHomeomorph g π hπ) =
      A.pullbackOneForm g
        (smoothBoundaryOneForm ⟨f, f.lipschitzWith.continuous⟩
          ⟨π, π.lipschitzWith.continuous⟩ hπ) := by
  dsimp only
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  let e := A.smulHomeomorph g
  let L := (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap
  ext q v
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  have he (y : Plane) : e (y : Torus basis) = ((L y + t : Plane) : Torus basis) :=
    A.smul_homeomorph_lift g t ht y
  have hDerivative :
      testDerivative
          (⟨π.comp e (A.lipschitzWith_smulHomeomorph g),
            (π.comp e (A.lipschitzWith_smulHomeomorph g)).lipschitzWith.continuous⟩ :
            C(Torus basis, ℝ))
          (x : Torus basis) v =
        testDerivative (⟨π, π.lipschitzWith.continuous⟩ : C(Torus basis, ℝ))
          (e (x : Torus basis)) (L v) := by
    simp only [LipschitzTest.comp, ContinuousMap.coe_mk]
    rw [testDerivative_coe, he x, testDerivative_coe]
    change fderiv ℝ (fun y : Plane => π (e (y : Torus basis))) x v =
      fderiv ℝ (fun y : Plane => π (y : Torus basis)) (L x + t) (L v)
    simp_rw [he]
    have hY := L.hasFDerivAt (x := x) |>.add_const t
    have hF := (hasFDerivAt_testDerivative (hπ.of_le (by norm_num)) (L x + t)).comp x hY
    have hd := hF.fderiv
    rw [testDerivative_coe] at hd
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using
      congrArg (fun D : Plane →L[ℝ] ℝ => D v) hd
  change
    (f (e (x : Torus basis)) •
        testDerivative
          (⟨π.comp e (A.lipschitzWith_smulHomeomorph g),
            (π.comp e (A.lipschitzWith_smulHomeomorph g)).lipschitzWith.continuous⟩ :
            C(Torus basis, ℝ)) (x : Torus basis)) v =
      (f (e (x : Torus basis)) •
        testDerivative (⟨π, π.lipschitzWith.continuous⟩ : C(Torus basis, ℝ))
          (e (x : Torus basis))) (L v)
  simpa only [smul_apply, smul_eq_mul] using
    congrArg (fun z : ℝ => f (e (x : Torus basis)) * z) hDerivative

/-- Affine pushforward of a representing metric current represents the affine
pushforward of its vector measure. -/
theorem RepresentsTorusVectorMeasure.pushMetricOneCurrent
    (g : G) {T : MetricOneCurrent (Torus basis)} {U : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure U.variation] (hT : RepresentsTorusVectorMeasure T U) :
    RepresentsTorusVectorMeasure (A.pushMetricOneCurrent g T) (A.pushVectorMeasure g U) := by
  intro f π hπ
  change T.action
      (f.comp (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g))
      (π.comp (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g)) = _
  rw [hT _ _ (A.contDiff_two_comp_smulHomeomorph g π hπ),
    A.vectorMeasureOneFormEval_pushVectorMeasure]
  exact congrArg
    (fun form : ContinuousOneForm basis => vectorMeasureOneFormEval U form)
    (A.smoothBoundaryOneForm_comp_smulHomeomorph g f π hπ)

/-- If a rectifiable representative realizes the affine vector-measure push,
its intrinsic action is the affine pushforward of the original intrinsic
action. -/
theorem metricOneCurrent_pushMetricOneCurrent_action_eq
    (g : G) (R S : TorusIntegerRectifiableOne basis)
    (hS : S.toVectorMeasure = A.pushVectorMeasure g R.toVectorMeasure) :
    (A.pushMetricOneCurrent g R.metricOneCurrent).action = S.metricOneCurrent.action := by
  apply S.metricOneCurrent_action_unique
  rw [hS]
  exact RepresentsTorusVectorMeasure.pushMetricOneCurrent A g R.metricOneCurrent_represents

end AffineTorusAction

end MinMax.FlatTorus
