import MinMax.FlatTorus.TorusLocalBoundaryLift

/-!
# An exact local planar representative of torus perimeter

On a smaller open ball inside a covering sheet, a compactly supported
planar representative has the same boundary measure as the torus density.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology

variable {basis : LatticeBasis}

set_option maxHeartbeats 1450000 in
/-- A prescribed bump supported in an injective torus chart gives an exact
local planar boundary representative on its inner ball. -/
theorem exists_exact_local_planar_boundary_of_torus_density_of_bump
    (u : Lp ℝ 1 (latticeArea basis)) (f : Torus basis → ℝ) (hf : Measurable f)
    (hBound : ∀ q, ‖f q‖ ≤ 1) (hu : u =ᵐ[latticeArea basis] f)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ η : SmoothTorusOneForm basis, areaDensityBoundary η.val η.property u =
      vectorMeasureOneFormEval U η.val) (x : Plane) (R : ℝ) (_hR : 0 < R)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) (ball x R))
    (χ : ContDiffBump x) (hOut : χ.rOut < R) :
    let π (p : Plane) := (p : Torus basis)
    ∃ (v : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane),
      (∀ᵐ p ∂(volume : Measure Plane), v p = χ p * f (π p)) ∧
      IsFiniteMeasure W.variation ∧ HasPlanarDensityBoundary v W ∧
      U.restrict (π '' ball x χ.rIn) = (W.restrict (ball x χ.rIn)).map π := by
  let π (p : Plane) := (p : Torus basis)
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  let V := ball x R
  have hInjOut : InjOn π (ball x χ.rOut) :=
    hInj.mono (ball_subset_ball hOut.le)
  obtain ⟨v, hv, hCompact, _, hAgree⟩ :=
    exists_planar_density_cutoff_chart_of_bump f hf hBound x χ hInjOut
  let K := closedBall x χ.rOut
  have hKV : K ⊆ V := closedBall_subset_ball hOut
  have hχSupp : tsupport (χ : Plane → ℝ) ⊆ V := by rw [χ.tsupport_eq]; exact hKV
  obtain ⟨v', W, hv', hFinite, hW⟩ := exists_planarDensityBoundary_of_cutoff_torus_lift
    u f hf hBound hu U hU V isOpen_ball measure_ball_lt_top.ne hInj χ
    (χ.contDiff (n := 1)) χ.hasCompactSupport hχSupp
    (fun p => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one)
  have hSame : v' = v := Lp.ext (by
    filter_upwards [hv, hv'] with p h₁ h₂
    exact h₂.trans h₁.symm)
  subst v'
  let _ := hFinite
  let O := ball x χ.rIn
  let Q := π '' O
  have hOV : O ⊆ V := by
    exact ball_subset_ball (χ.rIn_lt_rOut.trans hOut).le
  have hQ : IsOpen Q := QuotientAddGroup.isOpenMap_coe O isOpen_ball
  have hMatch : ∀ᵐ q ∂latticeArea basis, q ∈ Q → u q = projectPlanarDensityL1 basis v q := by
    filter_upwards [hu, hAgree] with q h₁ h₂ hq
    exact h₁.trans (h₂ hq).symm
  have hEq := torusBoundary_restrict_eq_projectPlanarBoundary_of_ae_local_agreement
    u U hU v W hW (‖x‖ + χ.rOut) hCompact Q hQ hMatch
  change U.restrict Q = (W.map π).restrict Q at hEq
  refine ⟨v, W, hv, hFinite, hW, ?_⟩
  change U.restrict Q = (W.restrict O).map π
  rw [hEq, VectorMeasure.restrict_map W hπ hQ.measurableSet]
  have hZero : W.variation Kᶜ = 0 := by
    apply variation_planarDensityBoundary_compl_eq_zero hW isClosed_closedBall
    filter_upwards [hv] with p hp hOff
    have hDist : ¬ dist p x ≤ χ.rOut := hOff
    have hz : χ p = 0 := χ.zero_of_le_dist (not_le.mp hDist).le
    rw [hp, hz, zero_mul]
  have hOnlyK (E : Set Plane) (hE : MeasurableSet E) : W E = W (E ∩ K) := by
    have hOff : W (E \ K) = 0 := (VectorMeasure.variation_apply_eq_zero
      (μ := W) (s := Kᶜ) measurableSet_closedBall.compl).mp hZero _ (by
        intro p hp
        exact hp.2) (hE.diff measurableSet_closedBall)
    have hDis : Disjoint (E ∩ K) (E \ K) := disjoint_left.mpr fun _ hp hq => hq.2 hp.2
    conv_lhs => rw [← inter_union_sdiff E K, VectorMeasure.of_union hDis
      (hE.inter measurableSet_closedBall) (hE.diff measurableSet_closedBall)]
    rw [hOff, add_zero]
  congr 1
  apply VectorMeasure.ext
  intro E hE
  rw [VectorMeasure.restrict_apply _ (hQ.measurableSet.preimage hπ) hE,
    VectorMeasure.restrict_apply _ measurableSet_ball hE,
    hOnlyK _ (hE.inter (hQ.measurableSet.preimage hπ)), hOnlyK _ (hE.inter measurableSet_ball)]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨hp, ⟨y, hy, he⟩⟩, hk⟩
    have hp' : y = p := hInj (hOV hy) (hKV hk) he
    exact ⟨⟨hp, hp' ▸ hy⟩, hk⟩
  · rintro ⟨⟨hp, ho⟩, hk⟩
    exact ⟨⟨hp, mem_image_of_mem π ho⟩, hk⟩

set_option maxHeartbeats 1450000 in
/-- Near each lift, a bounded torus density with finite boundary has a
compactly supported planar representative whose local boundary projects
to the restriction of the torus boundary. -/
theorem exists_exact_local_planar_boundary_of_torus_density
    (u : Lp ℝ 1 (latticeArea basis)) (f : Torus basis → ℝ) (hf : Measurable f)
    (hBound : ∀ q, ‖f q‖ ≤ 1) (hu : u =ᵐ[latticeArea basis] f)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ η : SmoothTorusOneForm basis, areaDensityBoundary η.val η.property u =
      vectorMeasureOneFormEval U η.val) (x : Plane) :
    let π (p : Plane) := (p : Torus basis)
    ∃ (r : ℝ) (χ : ContDiffBump x) (v : Lp ℝ 1 (volume : Measure Plane))
      (W : VectorMeasure Plane Plane),
      0 < r ∧ χ.rIn = r ∧ InjOn π (ball x r) ∧
      (∀ᵐ p ∂(volume : Measure Plane), v p = χ p * f (π p)) ∧
      IsFiniteMeasure W.variation ∧ HasPlanarDensityBoundary v W ∧
      U.restrict (π '' ball x r) = (W.restrict (ball x r)).map π := by
  let π (p : Plane) := (p : Torus basis)
  obtain ⟨R, hR, hInj⟩ := exists_uniform_torusProjection_injOn_ball basis
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let χ : ContDiffBump x := ⟨r, R / 3, hr, by dsimp [r]; linarith⟩
  have hOut : χ.rOut < R := by change R / 3 < R; linarith
  obtain ⟨v, W, hv, hFinite, hW, hEq⟩ :=
    exists_exact_local_planar_boundary_of_torus_density_of_bump
      u f hf hBound hu U hU x R hR (hInj x) χ hOut
  refine ⟨r, χ, v, W, hr, rfl, (hInj x).mono ?_, hv, hFinite, hW, ?_⟩
  · exact ball_subset_ball (by dsimp [r]; linarith)
  · simpa [χ] using hEq

set_option maxHeartbeats 1450000 in
/-- One radius, depending only on the lattice, gives an exact local planar
boundary representative for every center and every bounded torus density. -/
theorem exists_uniform_exact_local_planar_boundary_of_torus_density
    (basis : LatticeBasis) :
    let π (p : Plane) := (p : Torus basis)
    ∃ r : ℝ, 0 < r ∧
      ∀ (x : Plane) (u : Lp ℝ 1 (latticeArea basis)) (f : Torus basis → ℝ)
        (_hf : Measurable f) (_hBound : ∀ q, ‖f q‖ ≤ 1)
        (_hu : u =ᵐ[latticeArea basis] f) (U : VectorMeasure (Torus basis) Plane),
        ∀ [IsFiniteMeasure U.variation],
          (∀ η : SmoothTorusOneForm basis, areaDensityBoundary η.val η.property u =
            vectorMeasureOneFormEval U η.val) →
          ∃ (χ : ContDiffBump x) (v : Lp ℝ 1 (volume : Measure Plane))
            (W : VectorMeasure Plane Plane),
            χ.rIn = r ∧ InjOn π (ball x r) ∧
            (∀ᵐ p ∂(volume : Measure Plane), v p = χ p * f (π p)) ∧
            IsFiniteMeasure W.variation ∧ HasPlanarDensityBoundary v W ∧
            U.restrict (π '' ball x r) = (W.restrict (ball x r)).map π := by
  let π (p : Plane) := (p : Torus basis)
  obtain ⟨R, hR, hInj⟩ := exists_uniform_torusProjection_injOn_ball basis
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, ?_⟩
  intro x u f hf hBound hu U _ hU
  let χ : ContDiffBump x := ⟨r, R / 3, hr, by dsimp [r]; linarith⟩
  have hOut : χ.rOut < R := by change R / 3 < R; linarith
  obtain ⟨v, W, hv, hFinite, hW, hEq⟩ :=
    exists_exact_local_planar_boundary_of_torus_density_of_bump
      u f hf hBound hu U hU x R hR (hInj x) χ hOut
  refine ⟨χ, v, W, rfl, (hInj x).mono ?_, hv, hFinite, hW, ?_⟩
  · exact ball_subset_ball (by dsimp [r]; linarith)
  · simpa [χ] using hEq

end MinMax.FlatTorus
