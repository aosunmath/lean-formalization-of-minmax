import MinMax.FlatTorus.TorusLocalTestExtension
import MinMax.FlatTorus.TorusRectifiableBorelRestriction
import MinMax.FlatTorus.RectifiableMetricCurrentLeastControl
import MinMax.FlatTorus.QuotientRectifiableSheetRepresentation
import MinMax.FlatTorus.FourierTangentFlow
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! # Recovering directional vector-measure tests from a planar chart -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology
open MinMax.MetricCurrent
open scoped ContDiff NNReal RealInnerProductSpace

variable {basis : LatticeBasis}

/-- A linear coordinate on a compact subball of an injective planar chart
has a smooth periodic extension with the prescribed derivative there. -/
theorem exists_smoothTorus_directional_coordinate (x v : Plane) {r s : ℝ}
    (hs : 0 < s) (hsr : s < r) (hInj : InjOn (fun p : Plane => (p : Torus basis)) (ball x r)) :
    ∃ η : LipschitzTest (Torus basis), ContDiff ℝ 2 (fun p : Plane => η (p : Torus basis)) ∧
      ∀ p ∈ closedBall x s, η (p : Torus basis) = inner ℝ p v ∧
        testDerivative (fun q => η q) (p : Torus basis) = innerSL ℝ v := by
  let t := (s + r) / 2
  let u := (t + r) / 2
  have hst : s < t := by dsimp [t]; linarith
  have htu : t < u := by dsimp [u, t]; linarith
  have hur : u < r := by dsimp [u, t]; linarith
  let χ : ContDiffBump x := ⟨t, u, hs.trans hst, htu⟩
  let L : Plane →L[ℝ] ℝ := innerSL ℝ v
  let ψ (p : Plane) := χ p * L p
  have hψ : ContDiff ℝ 2 ψ := χ.contDiff.mul L.contDiff
  have hψC : HasCompactSupport ψ := χ.hasCompactSupport.mul_right
  have hSupp : tsupport ψ ⊆ ball x r := by
    refine (tsupport_mul_subset_left.trans ?_)
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball hur
  obtain ⟨B, hB⟩ := (isCompact_closedBall (x := x) (r := r)).exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hr : 0 < r := hs.trans hsr
  have hBpos : 0 ≤ B := (norm_nonneg _).trans (hB x (mem_closedBall_self hr.le))
  have hBound (p : Plane) : ‖ψ p‖ ≤ B := by
    by_cases hp : p ∈ closedBall x r
    · exact hB p hp
    · rw [notMem_support.mp fun h => hp (ball_subset_closedBall (hSupp (subset_tsupport ψ h))), norm_zero]
      exact hBpos
  obtain ⟨f, hf, hAgree, _, _⟩ := exists_contDiffTorusTest_extending_planar (ball x r)
    isOpen_ball hInj ψ hψ hψC hSupp B hBpos hBound
  obtain ⟨K, hK⟩ := exists_lipschitzWith_periodicLift (F := f) (hf.of_le (by norm_num))
  let η : LipschitzTest (Torus basis) := ⟨f, K, lipschitzWith_of_torusLift f hK⟩
  have hOn (p : Plane) (hp : p ∈ ball x t) : f (p : Torus basis) = L p := by
    rw [hAgree p (ball_subset_ball (htu.trans hur).le hp)]
    change χ p * L p = L p
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hp), one_mul]
  refine ⟨η, hf, fun p hp => ?_⟩
  have hp' : p ∈ ball x t := closedBall_subset_ball hst hp
  have hLoc : (fun y : Plane => f (y : Torus basis)) =ᶠ[𝓝 p] L :=
    (isOpen_ball.eventually_mem hp').mono fun y hy => hOn y hy
  refine ⟨(hOn p hp').trans (real_inner_comm p v), ?_⟩
  change testDerivative f (p : Torus basis) = L
  rw [testDerivative_coe, hLoc.fderiv_eq, L.fderiv]

/-- Evaluation of a continuous one-form agreeing with a constant covector
on the carrier is the covector applied to the vector measure of the whole space. -/
theorem TorusIntegerRectifiableOne.oneFormEval_eq_apply_univ_of_eqOn
    (R : TorusIntegerRectifiableOne basis) (form : ContinuousOneForm basis) (L : Plane →L[ℝ] ℝ)
    (hForm : ∀ q ∈ R.carrier, form q = L) :
    vectorMeasureOneFormEval R.toVectorMeasure form = L (R.toVectorMeasure univ) := by
  let μ := (μH[1] : Measure (Torus basis)).restrict R.carrier
  let g (q : Torus basis) := (R.multiplicity q : ℝ) • R.tangent q
  have hG : Measurable g := ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
    R.measurable_multiplicity).smul R.orientation.measurable
  have hGInt : Integrable g μ := R.integrable
  rw [vectorMeasureOneFormEval_eq_integral_of_density hG hGInt
    (show μ.withDensityᵥ g = R.toVectorMeasure from rfl) form.continuous.measurable form.norm_coe_le_norm]
  change (∫ q, form q (g q) ∂μ) = L ((μ.withDensityᵥ g) univ)
  rw [withDensityᵥ_apply hGInt MeasurableSet.univ, setIntegral_univ, ← L.integral_comp_comm hGInt]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (μH[1] : Measure (Torus basis))) R.measurableSet_carrier] with q hq
  rw [hForm q hq]

namespace AffineTorusAction

variable {G : Type*} [Group G] [Fintype G] (A : AffineTorusAction G basis)

/-- Every control realizing the action of a rectifiable current on a compact
single-sheet subball dominates its lifted variation, after pulling the control
back by the planar chart. -/
theorem variation_le_control_map_of_action_eq_on_planar_sheet
    (R : TorusIntegerRectifiableOne basis) (x : Plane) {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    (hR : R.carrier ⊆ (fun p : Plane => (p : Torus basis)) '' closedBall x s) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let p (y : Plane) := torusOrbitProjection G basis (y : Torus basis)
    ∀ (e : ball x r ≃ᵢ ball (p x) r), (∀ z, (e z).val = p z.val) →
    ∀ T : MetricOneCurrent (TorusOrbit G basis),
      T.action = (A.quotientRectifiableMetricOneCurrent R).action →
      ∃ σ : TorusOrbit G basis → Torus basis, Measurable σ ∧
        R.toVectorMeasure.variation ≤ (T.control : Measure (TorusOrbit G basis)).map σ := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro p e he T hAction
  let q := torusOrbitProjection G basis
  let hq := A.lipschitzWith_orbitProjection
  have hqM : Measurable q := hq.continuous.measurable
  let B := ball (p x) r
  let σ (z : TorusOrbit G basis) : Torus basis :=
    if hz : z ∈ B then ((e.symm ⟨z, hz⟩).val : Torus basis) else (x : Torus basis)
  have hσ : Measurable σ := Measurable.dite
    (((lipschitzWith_torusProjection basis).continuous.comp (continuous_subtype_val.comp e.symm.continuous)).measurable)
    measurable_const isOpen_ball.measurableSet
  have hIso : Isometry (fun y : ball x r => p y.val) := by
    apply Isometry.of_dist_eq
    intro y z
    rw [← he y, ← he z]
    exact e.isometry.dist_eq y z
  have hInj : InjOn (fun z : Plane => (z : Torus basis)) (ball x r) := by
    intro y hy z hz h
    let y' : ball x r := ⟨y, hy⟩
    let z' : ball x r := ⟨z, hz⟩
    have heq : (fun w : ball x r => p w.val) y' = (fun w : ball x r => p w.val) z' := congrArg q h
    exact congrArg Subtype.val (hIso.injective heq)
  have hSec (y : Plane) (hy : y ∈ ball x r) : σ (p y) = (y : Torus basis) := by
    let y' : ball x r := ⟨y, hy⟩
    have hPy : p y ∈ B := he y' ▸ (e y').property
    have hEq : (⟨p y, hPy⟩ : B) = e y' := Subtype.ext (he y').symm
    simp only [σ, dite_eq_left hPy, hEq, IsometryEquiv.symm_apply_apply, y']
  have hOnCarrier (y : Torus basis) (hy : y ∈ R.carrier) : σ (q y) = y := by
    obtain ⟨z, hz, rfl⟩ := hR hy
    exact hSec z (closedBall_subset_ball hsr hz)
  refine ⟨σ, hσ, variation_le_of_forall_inner_le R.toVectorMeasure _ ?_⟩
  intro E hE v hv
  let D := σ ⁻¹' E
  have hD : MeasurableSet D := hE.preimage hσ
  obtain ⟨π, hπ, hπOn⟩ := exists_planeInnerLipschitzTest_extension_along_isometry v p (ball x r) hIso
  have hLip : π.lipschitzConstant ≤ 1 := by rw [hπ]; exact_mod_cast hv
  obtain ⟨η, hη, hηOn⟩ := exists_smoothTorus_directional_coordinate (basis := basis) x v hs hsr hInj
  let S := R.restrict E hE
  have hCarrier : R.carrier ∩ q ⁻¹' D = R.carrier ∩ E := by
    ext y
    constructor
    · rintro ⟨hy, he⟩
      change σ (q y) ∈ E at he
      exact ⟨hy, by simpa only [hOnCarrier y hy] using he⟩
    · rintro ⟨hy, he⟩
      refine ⟨hy, ?_⟩
      change σ (q y) ∈ E
      rw [hOnCarrier y hy]
      exact he
  have hSame : (R.restrict (q ⁻¹' D) (hD.preimage hqM)).toRectifiableMeasure = S.toRectifiableMeasure := by
    apply Subtype.ext
    change (R.restrict (q ⁻¹' D) (hD.preimage hqM)).toVectorMeasure = S.toVectorMeasure
    unfold TorusIntegerRectifiableOne.toVectorMeasure
    change ((μH[1] : Measure (Torus basis)).restrict (R.carrier ∩ q ⁻¹' D)).withDensityᵥ _ =
      ((μH[1] : Measure (Torus basis)).restrict (R.carrier ∩ E)).withDensityᵥ _
    rw [hCarrier]
    rfl
  have hSameAct := congrArg A.quotientRectifiableToMetricAction hSame
  rw [A.quotientRectifiableToMetricAction_of_presentation,
    A.quotientRectifiableToMetricAction_of_presentation] at hSameAct
  have hBorel : T.borelCoefficientAction π D hD =
      (A.quotientRectifiableMetricOneCurrent S).action (LipschitzTest.const 1) π := by
    rw [T.borelCoefficientAction_eq_of_action_eq _ hAction,
      ← MetricOneCurrent.restrictBorel_action_const_one_eq_borelCoefficientAction,
      A.quotientRectifiableMetricOneCurrent_restrictBorel_action_eq R D hD, hSameAct]
  have hV : S.toVectorMeasure.variation ≪ (μH[1] : Measure (Torus basis)).restrict S.carrier := by
    rw [S.variation_toVectorMeasure]
    exact withDensity_absolutelyContinuous _ _
  have hSupport : ∀ᵐ y ∂(S.metricOneCurrent.control : Measure (Torus basis)), y ∈ S.carrier := by
    rw [S.metricOneCurrent_control]
    exact hV.ae_le (ae_restrict_mem S.measurableSet_carrier)
  have hEtaEq : π.comp q hq =ᵐ[(S.metricOneCurrent.control : Measure (Torus basis))] η := by
    filter_upwards [hSupport] with y hy
    obtain ⟨z, hz, rfl⟩ := hR hy.1
    exact (hπOn z (closedBall_subset_ball hsr hz)).trans (hηOn z hz).1.symm
  have hConst : (LipschitzTest.const (X := TorusOrbit G basis) 1).comp q hq =ᵐ[
      (S.metricOneCurrent.control : Measure (Torus basis))] (LipschitzTest.const 1) :=
    Eventually.of_forall fun _ => rfl
  have hDirectional : T.borelCoefficientAction π D hD = inner ℝ (R.toVectorMeasure E) v := by
    rw [hBorel]
    change S.metricOneCurrent.action ((LipschitzTest.const 1).comp q hq) (π.comp q hq) = _
    rw [S.metricOneCurrent.action_eq_of_ae_coefficient hConst,
      S.metricOneCurrent.action_eq_of_ae_coordinate _ hEtaEq,
      S.metricOneCurrent_represents _ _ hη]
    rw [S.oneFormEval_eq_apply_univ_of_eqOn _ (innerSL ℝ v) ?_]
    · change inner ℝ v (S.toVectorMeasure univ) = _
      rw [real_inner_comm, show S.toVectorMeasure = R.toVectorMeasure.restrict E from
        R.toVectorMeasure_restrict E hE, VectorMeasure.restrict_apply _ hE MeasurableSet.univ, univ_inter]
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := hR hy.1
      simpa only [smoothBoundaryOneForm, LipschitzTest.const, ContinuousMap.coe_mk, one_smul] using (hηOn z hz).2
  calc
    |inner ℝ (R.toVectorMeasure E) v| = |T.borelCoefficientAction π D hD| := by rw [hDirectional]
    _ ≤ (π.lipschitzConstant : ℝ) * (T.control : Measure (TorusOrbit G basis)).real D :=
      T.abs_borelCoefficientAction_le π D hD
    _ ≤ 1 * (T.control : Measure (TorusOrbit G basis)).real D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hLip) measureReal_nonneg
    _ = ((T.control : Measure (TorusOrbit G basis)).map σ).real E := by
      rw [one_mul, measureReal_def, measureReal_def, Measure.map_apply hσ hE]

/-- A rectifiable lift over a Borel subset of a smaller regular ball can be
folded onto the chart so its variation is bounded by the intrinsic control
of that piece. -/
theorem exists_rectifiable_improvement_in_planar_chart
    (x : Plane) {r s : ℝ} (hs : 0 < s) (hsr : s < r) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let q := torusOrbitProjection G basis
    let p (y : Plane) := q (y : Torus basis)
    ∀ (e : ball x r ≃ᵢ ball (p x) r), (∀ z, (e z).val = p z.val) →
    Isometry (fun z : ball (x : Torus basis) r => q z.val) →
    ball (p x) r ⊆ A.regularOrbitLocus →
    ∀ (T : MetricOneCurrent (TorusOrbit G basis)) (D : Set (TorusOrbit G basis))
      (hD : MeasurableSet D), D ⊆ ball (p x) s →
    ∀ R : TorusIntegerRectifiableOne basis, R.carrier ⊆ q ⁻¹' D →
    (T.restrictBorel D hD).action = (A.quotientRectifiableMetricOneCurrent R).action →
    ∃ W : TorusIntegerRectifiableOne basis, W.carrier ⊆ q ⁻¹' D ∧
      W.toVectorMeasure.variation univ ≤ (T.control : Measure (TorusOrbit G basis)) D ∧
      (A.quotientRectifiableMetricOneCurrent W).action = (A.quotientRectifiableMetricOneCurrent R).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro q p e he hIso hRegular T D hD hSub R hR hAction
  have hSmallIso : Isometry (fun z : ball (x : Torus basis) s => q z.val) := by
    apply Isometry.of_dist_eq
    intro y z
    let y' : ball (x : Torus basis) r := ⟨y.val, ball_subset_ball hsr.le y.property⟩
    let z' : ball (x : Torus basis) r := ⟨z.val, ball_subset_ball hsr.le z.property⟩
    exact hIso.dist_eq y' z'
  obtain ⟨W, hW, _, hSame⟩ := A.exists_rectifiable_lift_on_regular_ball R (x : Torus basis) s
    hSmallIso ((ball_subset_ball hsr.le).trans hRegular) D hD hSub hR
  have hPlane : W.carrier ⊆ (fun y : Plane => (y : Torus basis)) '' closedBall x s := by
    apply (hW.trans inter_subset_left).trans
    rw [← image_ball_torusProjection x s]
    exact image_mono ball_subset_closedBall
  obtain ⟨σ, hσ, hVar⟩ := A.variation_le_control_map_of_action_eq_on_planar_sheet W x hs hsr hPlane
    e he (T.restrictBorel D hD) (hAction.trans hSame.symm)
  refine ⟨W, hW.trans inter_subset_right, ?_, hSame⟩
  refine (hVar univ).trans_eq ?_
  rw [Measure.map_apply hσ MeasurableSet.univ, preimage_univ, T.restrictBorel_control,
    FiniteMeasure.restrict_measure_eq, Measure.restrict_apply_univ]

end AffineTorusAction

end MinMax.FlatTorus
