import MinMax.FlatTorus.AffineRectifiableCarrierEquivariance
import MinMax.FlatTorus.QuotientRectifiableMetricCurrent
import MinMax.FlatTorus.TorusRectifiableMetricAction
import MinMax.FlatTorus.MetricCurrentIsometricChart
import MinMax.FlatTorus.TorusMetricCurrentFaithful
import MinMax.FlatTorus.QuotientRegularIsometricCover
import MinMax.FlatTorus.QuotientSingularSegmentCuts

/-! # Local quotient tests of an affine-invariant rectifiable current -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set
open MinMax.MetricCurrent
open scoped NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- On a collection of disjoint translates of a covering sheet, an intrinsic
test of an invariant rectifiable current equals the number of sheets times
its intrinsic test on any one sheet. -/
theorem quotientRectifiableMetricOneCurrent_action_eq_card_mul_sheet
    (R : TorusIntegerRectifiableOne basis) (hInv : ∀ g : G, A.pushVectorMeasure g R.toVectorMeasure = R.toVectorMeasure)
    (U : Set (Torus basis)) (hU : MeasurableSet U)
    (hDis : Pairwise (Disjoint on fun g : G => (A.smulHomeomorph g) '' U)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ f π : LipschitzTest (TorusOrbit G basis),
      (∀ y ∉ torusOrbitProjection G basis '' U, f y = 0) →
      (A.quotientRectifiableMetricOneCurrent R).action f π =
        (Fintype.card G : ℝ) * (A.quotientRectifiableMetricOneCurrent (R.restrict U hU)).action f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f π hf
  let q := torusOrbitProjection G basis
  let F := f.comp q A.lipschitzWith_orbitProjection
  let P := π.comp q A.lipschitzWith_orbitProjection
  let D (g : G) := (A.smulHomeomorph g) '' U
  have hD (g : G) : MeasurableSet (D g) :=
    (A.smulHomeomorph g).toMeasurableEquiv.measurableSet_image.mpr hU
  have hPreimage : q ⁻¹' (q '' U) = ⋃ g, D g := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨g, hg⟩ := Quotient.exact he
      refine mem_iUnion.mpr ⟨g⁻¹, y, hy, ?_⟩
      change g⁻¹ • y = x
      change g • x = y at hg
      rw [← hg, inv_smul_smul]
    · rintro hx
      obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact ⟨y, hy, (A.torusOrbitProjection_affine g y).symm⟩
  have hLocalized := R.metricOneCurrent_restrict_action_eq (⋃ g, D g) (MeasurableSet.iUnion hD) F P
    (fun x hx => hf (q x) (fun hh => hx (hPreimage ▸ (show x ∈ q ⁻¹' (q '' U) from hh))))
  have hSum := R.metricOneCurrent_restrict_iUnion_action_eq_sum D hD hDis
  have hRestrict (g : G) : (R.restrict (D g) (hD g)).toVectorMeasure =
          A.pushVectorMeasure g (R.restrict U hU).toVectorMeasure := by
    simp only [TorusIntegerRectifiableOne.toVectorMeasure_restrict]
    rw [A.pushVectorMeasure_restrict_image g _ hU, hInv g]
  have hSheet (g : G) : (R.restrict (D g) (hD g)).metricOneCurrent.action F P =
      (R.restrict U hU).metricOneCurrent.action F P := by
    rw [← A.metricOneCurrent_pushMetricOneCurrent_action_eq g _ _ (hRestrict g)]
    let T := (R.restrict U hU).metricOneCurrent
    change T.action (F.comp (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g))
      (P.comp (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g)) = T.action F P
    have hF : F.comp (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g) =ᵐ[(T.control : Measure (Torus basis))] F :=
      Filter.Eventually.of_forall fun x => congrArg f.toFun (A.torusOrbitProjection_affine g x)
    rw [T.action_eq_of_ae_coefficient hF]
    exact T.action_eq_of_eqOn_open_coordinate F isOpen_univ (fun _ _ => trivial)
      (fun x _ => congrArg π.toFun (A.torusOrbitProjection_affine g x))
  change R.metricOneCurrent.action F P = (Fintype.card G : ℝ) * (R.restrict U hU).metricOneCurrent.action F P
  rw [← hLocalized, hSum, Finset.sum_apply, Finset.sum_apply]
  simp only [hSheet, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A relatively invisible affine-invariant rectifiable current vanishes on
the interior of a regular quotient chart with disjoint sheets. -/
theorem restrict_vectorMeasure_eq_zero_of_relative_metric_vanishing_on_sheet
    (R : TorusIntegerRectifiableOne basis)
    (hInv : ∀ g : G, A.pushVectorMeasure g R.toVectorMeasure = R.toVectorMeasure)
    (x : Torus basis) {r : ℝ} (hr : 0 < r)
    (hDis : Pairwise (Disjoint on fun g : G => (A.smulHomeomorph g) '' ball x r)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let q := torusOrbitProjection G basis
    Isometry (fun y : ball x r => q y.val) →
      Disjoint (ball (q x) r) A.quotientMirrorLocus →
      (∀ f π : LipschitzTest (TorusOrbit G basis), (∀ y ∈ A.quotientMirrorLocus, f y = 0) →
        (A.quotientRectifiableMetricOneCurrent R).action f π = 0) →
      R.toVectorMeasure.restrict (ball x (r / 2)) = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  dsimp only
  intro hIso hMirror hInvisible
  let U := ball x r
  let W := R.restrict U measurableSet_ball
  let M := (q '' U)ᶜ
  have hImage : q '' U = ball (q x) r :=
    image_ball_orbitQuotientProjection G (Torus basis) A.isometry_smul x r
  have hM : A.quotientMirrorLocus ⊆ M := by
    intro y hy
    exact fun hz => Set.disjoint_left.mp hMirror (hImage ▸ hz) hy
  have hControl : ∀ᵐ z ∂(W.metricOneCurrent.control : Measure (Torus basis)), z ∈ U := by
    rw [W.metricOneCurrent_control, show W.toVectorMeasure = R.toVectorMeasure.restrict U from
      R.toVectorMeasure_restrict U measurableSet_ball, VectorMeasure.variation_restrict measurableSet_ball]
    exact ae_restrict_mem measurableSet_ball
  have hZero : RepresentsTorusVectorMeasure (MetricOneCurrent.zero : MetricOneCurrent (Torus basis)) 0 :=
    fun _ _ _ => (vectorMeasureOneFormEval_zero _).symm
  let _ : IsFiniteMeasure ((0 : VectorMeasure (Torus basis) Plane).variation) := by
    rw [VectorMeasure.variation_zero]
    infer_instance
  suffices h : R.toVectorMeasure.restrict (ball x (r / 2)) =
      (0 : VectorMeasure (Torus basis) Plane).restrict (ball x (r / 2)) by simpa only [VectorMeasure.restrict_zero] using h
  apply R.metricOneCurrent_represents.restrict_vectorMeasure_eq hZero isOpen_ball
  intro f π hf
  let F : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  let L : ℝ≥0 := ⟨‖F‖ / (r / 2), div_nonneg (norm_nonneg _) (half_pos hr).le⟩
  have hCross (z : Torus basis) (_hz : z ∈ U) (y : TorusOrbit G basis) (hy : y ∈ M) :
      |f z| ≤ (L : ℝ) * dist (q z) y := by
    by_cases h : f z = 0
    · rw [h, abs_zero]
      positivity
    have hz := hf z h
    have hL : dist (q z) (q x) ≤ dist z x := by
      change dist (orbitQuotientProjection G (Torus basis) z) (orbitQuotientProjection G (Torus basis) x) ≤ _
      simpa only [NNReal.coe_one, one_mul] using A.lipschitzWith_orbitProjection.dist_le_mul z x
    have hNear : dist (q z) (q x) < r / 2 := hL.trans_lt hz
    have hFar : r ≤ dist y (q x) := le_of_not_gt fun hey => hy (hImage.symm ▸ hey)
    have hDist : r / 2 ≤ dist (q z) y := by
      have ht := dist_triangle y (q z) (q x)
      rw [dist_comm y (q z)] at ht
      linarith
    calc
      |f z| ≤ ‖F‖ := by change |F z| ≤ ‖F‖; simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm z
      _ = (L : ℝ) * (r / 2) := (div_mul_cancel₀ ‖F‖ (half_pos hr).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hDist L.coe_nonneg
  obtain ⟨b, hbM, hb⟩ := f.exists_relativeExtension_along_isometry hIso disjoint_compl_right hCross
  obtain ⟨ρ, _, hρ⟩ := π.exists_lipschitzExtension_along_isometry hIso
  have h := A.quotientRectifiableMetricOneCurrent_action_eq_card_mul_sheet R hInv U measurableSet_ball hDis b ρ hbM
  rw [hInvisible b ρ (fun y hy => hbM y (hM hy))] at h
  have hNonzero : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hTest : (A.quotientRectifiableMetricOneCurrent W).action b ρ = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left hNonzero
  have hfU : ∀ z, f z ≠ 0 → z ∈ U := fun z hz => ball_subset_ball (half_le_self hr.le) (hf z hz)
  have hLocal := W.metricOneCurrent.pushforward_action_eq_of_eqOn A.lipschitzWith_orbitProjection
    isOpen_ball hControl f π b ρ hfU hb hρ
  have hRestrict := R.metricOneCurrent_restrict_action_eq U measurableSet_ball f π
    (fun z hz => not_not.mp fun he => hz (hfU z he))
  exact hRestrict.symm.trans (hLocal.symm.trans hTest)

/-- If an affine-invariant rectifiable vector measure is invisible on all
relative quotient tests, its variation vanishes on the regular covering locus. -/
theorem variation_regular_eq_zero_of_relative_metric_vanishing
    (R : TorusIntegerRectifiableOne basis)
    (hInv : ∀ g : G, A.pushVectorMeasure g R.toVectorMeasure = R.toVectorMeasure) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ f π : LipschitzTest (TorusOrbit G basis), (∀ y ∈ A.quotientMirrorLocus, f y = 0) →
      (A.quotientRectifiableMetricOneCurrent R).action f π = 0) →
    R.toVectorMeasure.variation (torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus) = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hInvisible
  let q := torusOrbitProjection G basis
  let S := q ⁻¹' A.regularOrbitLocus
  have hLocal (x : S) : ∃ r : ℝ, 0 < r ∧ R.toVectorMeasure.variation (ball x.val (r / 2)) = 0 := by
    obtain ⟨r, hr, hIso, hReg⟩ := A.exists_isometry_projection_ball_subset_regularOrbit x.val x.property
    have hImages : q '' ball x.val r = ball (q x.val) r :=
      image_ball_orbitQuotientProjection G (Torus basis) A.isometry_smul x.val r
    have hDis : Pairwise (Disjoint on fun g : G => (A.smulHomeomorph g) '' ball x.val r) := by
      intro g k hgk
      apply Set.disjoint_left.mpr
      rintro z ⟨u, hu, hgu⟩ ⟨v, hv, hkv⟩
      have hqEq : q u = q v := by
        change torusOrbitProjection G basis u = torusOrbitProjection G basis v
        rw [← A.torusOrbitProjection_affine g u, ← A.torusOrbitProjection_affine k v, hgu, hkv]
      have huv : u = v := congrArg Subtype.val
        (hIso.injective (show q u = q v from hqEq) : (⟨u, hu⟩ : ball x.val r) = ⟨v, hv⟩)
      subst v
      have hqReg : q u ∈ A.regularOrbitLocus := hReg (hImages ▸ mem_image_of_mem q hu)
      have hFix : A.smulHomeomorph (k⁻¹ * g) u = u := by
        change (k⁻¹ * g) • u = u
        rw [mul_smul, show g • u = z from hgu, ← hkv]
        exact inv_smul_smul k u
      have hOne := (A.mem_regularOrbitLocus_torusOrbitProjection_iff u).mp hqReg (k⁻¹ * g) hFix
      exact hgk (inv_mul_eq_one.mp hOne).symm
    have hMirror : Disjoint (ball (q x.val) r) A.quotientMirrorLocus := by
      apply Set.disjoint_left.mpr
      rintro _ hy ⟨y, hyFixed, rfl⟩
      obtain ⟨g, hg, hFixed⟩ := hyFixed
      have he := (A.mem_regularOrbitLocus_torusOrbitProjection_iff y).mp (hReg hy) g hFixed
      rw [he, map_one] at hg
      change LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane) < 0 at hg
      norm_num at hg
    have hZero := A.restrict_vectorMeasure_eq_zero_of_relative_metric_vanishing_on_sheet
      R hInv x.val hr hDis hIso hMirror hInvisible
    refine ⟨r, hr, ?_⟩
    have hVar := congrArg (fun V : VectorMeasure (Torus basis) Plane => V.variation univ) hZero
    simpa only [VectorMeasure.variation_restrict measurableSet_ball, Measure.restrict_apply_univ,
      VectorMeasure.variation_zero, Measure.coe_zero, Pi.zero_apply] using hVar
  choose r hr hZero using hLocal
  let V (x : S) := ball x.val (r x / 2)
  have hCover : S ⊆ ⋃ x : S, V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩
  obtain ⟨J, hJ, hJC⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover V
    (fun _ => isOpen_ball) hCover
  exact measure_mono_null hJC ((measure_biUnion_null_iff hJ).mpr fun x _ => hZero x)

end MinMax.FlatTorus.AffineTorusAction
