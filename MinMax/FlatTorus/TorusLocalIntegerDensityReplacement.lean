import MinMax.FlatTorus.PlanarSignedBoxLocalization
import MinMax.FlatTorus.TorusIntegerDensityAmbientBoundary
import MinMax.FlatTorus.TorusIntegerDensityRectifiableBoundary
import MinMax.FlatTorus.TorusLocalTestExtension
import MinMax.FlatTorus.TorusPlanarRestriction

/-! # Finite-boundary replacements for locally BV integer torus densities -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem isOpen_localBox (a b c d : ℝ) : IsOpen (planarOpenBox a b c d) := by
  change IsOpen {x : Plane | a < x 0 ∧ x 0 < b ∧ c < x 1 ∧ x 1 < d}
  let coord (i : Fin 2) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  exact (isOpen_lt continuous_const (coord 0)).inter
    ((isOpen_lt (coord 0) continuous_const).inter
      ((isOpen_lt continuous_const (coord 1)).inter (isOpen_lt (coord 1) continuous_const)))

set_option maxHeartbeats 1000000 in
private theorem exists_rectifiable_replacement_on_box
    (u : torusIntegerAreaDensities basis) (R : TorusIntegerRectifiableOne basis) {O : Set (Torus basis)}
    (hLocal : ∀ ω : SmoothTorusOneForm basis, tsupport (fun q => ω.val q) ⊆ O →
      areaDensityBoundary ω.val ω.property u.val = vectorMeasureOneFormEval R.toVectorMeasure ω.val)
    (p : Plane) {r : ℝ} (V : Set Plane) (hV : V = ball p r)
    (hInj : InjOn (fun z : Plane => (z : Torus basis)) V)
    (hImg : (fun z : Plane => (z : Torus basis)) '' V ⊆ O)
    (χ : ContDiffBump p) (hχ : χ.rOut < r)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hBox : planarOpenBox a b c d ⊆ closedBall p χ.rIn) :
    ∃ v : torusIntegerAreaDensities basis, ∃ Q : TorusIntegerRectifiableOne basis,
      (∀ᵐ q ∂latticeArea basis, q ∈ (fun z : Plane => (z : Torus basis)) '' planarOpenBox a b c d →
        u.val q = v.val q) ∧
      ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property v.val =
        vectorMeasureOneFormEval Q.toVectorMeasure ω.val := by
  let π (z : Plane) := (z : Torus basis)
  let P := planarOpenBox a b c d
  let A := π '' P
  have hP : IsOpen P := isOpen_localBox a b c d
  have hA : IsOpen A := QuotientAddGroup.isOpenMap_coe _ hP
  have hPV : P ⊆ V := by rw [hV]; exact hBox.trans (closedBall_subset_ball (χ.rIn_lt_rOut.trans hχ))
  have hOpen : IsOpen V := by rw [hV]; exact isOpen_ball
  have hFinite : (volume : Measure Plane) V ≠ ∞ := by rw [hV]; exact measure_ball_lt_top.ne
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  let F (z : Plane) := u.val (π z)
  let g := V.indicator F
  have hMap := map_volume_restrict_torusProjection_of_injOn V hOpen.measurableSet hFinite hInj
  have hMeasU : Measurable (u.val : Torus basis → ℝ) := (Lp.stronglyMeasurable u.val).measurable
  have hL1Map : Integrable (u.val : Torus basis → ℝ) ((volume.restrict V).map π) := by
    rw [hMap]
    exact (L1.integrable_coeFn u.val).integrableOn
  have hF : IntegrableOn F V volume :=
    (integrable_map_measure hMeasU.aestronglyMeasurable hπ.aemeasurable).mp hL1Map
  have hg : Integrable g volume := (integrable_indicator_iff hOpen.measurableSet).mpr hF
  let B := R.toVectorMeasure.variation.real univ
  have hgTests (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) (hωC : HasCompactSupport ω)
      (hωS : tsupport ω ⊆ V) (hωOne : ∀ z, ‖ω z‖ ≤ 1) :
      |∫ z, g z * planarExteriorDerivativeCoefficient ω z| ≤ B := by
    obtain ⟨η, _, hηSupp, hηOne, hEval⟩ := exists_smoothTorusOneForm_eval_eq_local_cover_boundary
      V hOpen hFinite hInj ω hω hωC hωS 1 zero_le_one hωOne u.val u.val hMeasU EventuallyEq.rfl
    have hEvalG : (∫ z, g z * planarExteriorDerivativeCoefficient ω z) =
        ∫ z, F z * planarExteriorDerivativeCoefficient ω z := by
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ V
      · rw [show g z = F z from indicator_of_mem hz _]
      · have hOff : z ∉ tsupport ω := fun hx => hz (hωS hx)
        have hD : planarExteriorDerivativeCoefficient ω z = 0 := by
          rw [planarExteriorDerivativeCoefficient, (notMem_tsupport_iff_eventuallyEq.mp hOff).fderiv_eq]
          simp
        rw [hD, mul_zero, mul_zero]
    rw [hEvalG, ← hEval, hLocal η (hηSupp.trans ((image_mono hωS).trans hImg))]
    simpa only [B, one_mul] using
      abs_vectorMeasureOneFormEval_le R.toVectorMeasure η.val.continuous.measurable hηOne
  have hχSupp : tsupport (χ : Plane → ℝ) ⊆ V := by
    rw [χ.tsupport_eq, hV]
    exact closedBall_subset_ball hχ
  obtain ⟨z, W, hz, hWFinite, hW⟩ := exists_planarDensityBoundary_of_local_test_bound_mul_cutoff
    g hg V B hgTests χ (χ.contDiff (n := 1)) χ.hasCompactSupport hχSupp
    (fun x => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one)
  let _ := hWFinite
  obtain ⟨U, hUFinite, hU⟩ := exists_planarBoxRestrict_boundary z W hW hab hcd
  let _ := hUFinite
  have hzAgree : ∀ᵐ x ∂(volume : Measure Plane), x ∈ P → z x = u.val (π x) := by
    filter_upwards [hz] with x hzx hx
    rw [hzx, χ.one_of_mem_closedBall (hBox hx), mul_one, show g x = F x from indicator_of_mem (hPV hx) _]
  let w := densitySplice A hA.measurableSet 0 u.val
  have hRadius : P ⊆ closedBall (0 : Plane) (‖p‖ + χ.rIn) := by
    intro x hx
    have hDist : dist x p ≤ χ.rIn := hBox hx
    rw [dist_eq_norm] at hDist
    rw [mem_closedBall, dist_zero_right]
    calc
      ‖x‖ = ‖(x - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ ‖p‖ + χ.rIn := by linarith
  have hPer : torusAreaDensityPerimeter w ≤ U.variation univ :=
    torusAreaDensityPerimeter_restrict_le_of_planar P hP.measurableSet hA.measurableSet
      (hInj.mono hPV) hRadius u.val z u.val EventuallyEq.rfl hzAgree U hU
  obtain ⟨Y, hYFin, hY⟩ := (torusAreaDensityPerimeter_ne_top_iff w).mp (ne_top_of_le_ne_top (measure_ne_top _ _) hPer)
  let _ := hYFin
  have hwAE := ae_densitySplice_zero_eq_indicator A hA.measurableSet u.val
  have hwInt : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, w q = k := by
    filter_upwards [hwAE, u.property] with q hq hInt
    by_cases h : q ∈ A
    · exact hInt.imp fun k hk => hq.trans ((indicator_of_mem h _).trans hk)
    · exact ⟨0, by rw [hq, indicator_of_notMem h, Int.cast_zero]⟩
  obtain ⟨Q, hQ⟩ := exists_integerRectifiableOne_of_areaIntegerDensityBoundary w hwInt Y hY
  refine ⟨⟨w, hwInt⟩, Q, ?_, fun ω => (hY ω).trans (congrArg (fun Z => vectorMeasureOneFormEval Z ω.val) hQ.symm)⟩
  filter_upwards [hwAE] with q hq hqA
  exact ((indicator_of_mem hqA _).symm.trans hq.symm)

/-- An integer-valued `L¹` density whose boundary is rectifiable on an
open set agrees near every point of that set with an integer-valued density
having a globally finite rectifiable boundary. -/
theorem exists_local_integerDensity_with_rectifiable_boundary
    (u : torusIntegerAreaDensities basis) (R : TorusIntegerRectifiableOne basis)
    (O : Set (Torus basis)) (hO : IsOpen O)
    (hLocal : ∀ ω : SmoothTorusOneForm basis, tsupport (fun q => ω.val q) ⊆ O →
      areaDensityBoundary ω.val ω.property u.val = vectorMeasureOneFormEval R.toVectorMeasure ω.val)
    (x : Torus basis) (hx : x ∈ O) :
    ∃ (U : Set (Torus basis)) (w : torusIntegerAreaDensities basis) (Q : TorusIntegerRectifiableOne basis),
      IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ (∀ᵐ q ∂latticeArea basis, q ∈ U → u.val q = w.val q) ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property w.val =
        vectorMeasureOneFormEval Q.toVectorMeasure ω.val) := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  let π (z : Plane) := (z : Torus basis)
  have hπ : Continuous π := QuotientAddGroup.continuous_mk
  obtain ⟨r₀, hr₀, hInj⟩ := exists_uniform_torusProjection_injOn_ball basis
  obtain ⟨r₁, hr₁, hBall⟩ := Metric.mem_nhds_iff.mp ((hO.preimage hπ).mem_nhds (show p ∈ π ⁻¹' O from hx))
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hInj' : InjOn π (ball p r) := (hInj p).mono (ball_subset_ball (min_le_left _ _))
  have hImg : π '' ball p r ⊆ O := image_subset_iff.mpr ((ball_subset_ball (min_le_right _ _)).trans hBall)
  let χ : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχ : χ.rOut < r := by change r / 2 < r; linarith
  let e := χ.rIn / 2
  have he : 0 < e := half_pos χ.rIn_pos
  let a := p 0 - e
  let b := p 0 + e
  let c := p 1 - e
  let d := p 1 + e
  let P := planarOpenBox a b c d
  have hab : a < b := by dsimp [a, b]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  have hpP : p ∈ P := by
    change p 0 - e < p 0 ∧ p 0 < p 0 + e ∧ p 1 - e < p 1 ∧ p 1 < p 1 + e
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hBox : P ⊆ closedBall p χ.rIn := by
    intro z hz
    change p 0 - e < z 0 ∧ z 0 < p 0 + e ∧ p 1 - e < z 1 ∧ z 1 < p 1 + e at hz
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hz
    have h₄ : |z 0 - p 0| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₅ : |z 1 - p 1| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩
    change dist z p ≤ χ.rIn
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) χ.rIn_pos.le).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change |z 0 - p 0| ^ 2 + |z 1 - p 1| ^ 2 ≤ χ.rIn ^ 2
    have h₆ := pow_le_pow_left₀ (abs_nonneg _) h₄ 2
    have h₇ := pow_le_pow_left₀ (abs_nonneg _) h₅ 2
    rw [show χ.rIn = 2 * e by dsimp only [e]; ring]
    nlinarith [sq_nonneg e]
  obtain ⟨w, Q, hEq, hQ⟩ := exists_rectifiable_replacement_on_box u R hLocal p (ball p r) rfl hInj' hImg χ hχ hab hcd hBox
  have hPOpen : IsOpen P := isOpen_localBox a b c d
  refine ⟨π '' P, w, Q, QuotientAddGroup.isOpenMap_coe _ hPOpen, mem_image_of_mem π hpP, ?_, hEq, hQ⟩
  exact (image_mono (hBox.trans (closedBall_subset_ball (χ.rIn_lt_rOut.trans hχ)))).trans hImg

end MinMax.FlatTorus
