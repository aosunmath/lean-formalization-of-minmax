import MinMax.FlatTorus.QuotientCubicalCellRefinement

/-! # A common cubical refinement scale for compact quotient families -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set MinMax.CubicalCollar
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 1800000 in
/-- With a fixed spatial cut radius, one sufficiently large integer
multiplier works for all compact-family anchors and all sufficiently
flat-close boundary data. The output can be required to lie in any
prescribed flat neighborhood of the input anchor. -/
theorem exists_uniform_quotient_cubical_refinement_near_compact_family
    {d : ℕ} {L M : ℤ} (hL : 0 < L) (hM : 8 ≤ M)
    {r ε τ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hτ : 0 < τ)
    (hSize : 2 * ((torusCutCoverCenters basis hr).card : ℤ) + 2 ≤ M * L)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (a : X → A.QuotientFinitePerimeterFilling)
    (V : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (V x).variation]
    (B η θ : ℝ≥0) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    let π := torusOrbitProjection G basis
    let m : ℝ := Nat.card G
    Continuous (fun x => (A.quotientMassClass (a x)).val) →
    (∀ x (ω : SmoothTorusOneForm basis),
      areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling (a x).val).val =
        vectorMeasureOneFormEval (V x) ω.val) →
    (∀ x q, (V x).variation (π ⁻¹' ball (π q) r) ≤ (θ : ℝ≥0∞)) →
    ∃ ρ > 0, ∀ (x : X) (f : {z : Vertex d // OnBoundary L z} → A.QuotientFinitePerimeterFilling)
      (U : {z : Vertex d // OnBoundary L z} → VectorMeasure (Torus basis) Plane)
      [∀ j, IsFiniteMeasure (U j).variation],
      (∀ j (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property
        (liftTorusOrbitFilling (f j).val).val = vectorMeasureOneFormEval (U j) ω.val) →
      (∀ j, (U j).variation univ ≤ (B : ℝ≥0∞)) →
      (∀ j q, (U j).variation (π ⁻¹' ball (π q) r) ≤ (η : ℝ≥0∞)) →
      (∀ j, dist (A.quotientMassClass (f j)).val (A.quotientMassClass (a x)).val < ρ) →
      ∀ {δ : ℝ}, 0 ≤ δ → (∀ j k, AxisAdjacent j.val k.val →
        dist (A.quotientMassClass (f j)) (A.quotientMassClass (f k)) ≤ δ) →
      ∃ F : Vertex d → A.QuotientFinitePerimeterFilling,
        (∀ z, OnBoundary (M * L) z → ∃ j : {z : Vertex d // OnBoundary L z},
          (∀ i, j.val i = ⌊(z i : ℝ) / M⌋) ∧ A.quotientMassClass (F z) = A.quotientMassClass (f j)) ∧
        (∀ z w, InCube (M * L) z → InCube (M * L) w → CoordinatewiseClose z w →
          dist (A.quotientMassClass (F z)) (A.quotientMassClass (F w)) ≤
            (2 * d : ℕ) * (δ + ε / m) + ((η : ℝ) + (θ : ℝ) + ε) / m) ∧
        ∀ z, InCube (M * L) z →
          quotientMassPerimeter (A.quotientMassClass (F z)) ≤ ((B : ℝ) + ε) / m ∧
          dist (A.quotientMassClass (F z)).val (A.quotientMassClass (a x)).val ≤ τ ∧
          ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
            (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property
              (liftTorusOrbitFilling (F z).val).val = vectorMeasureOneFormEval W ω.val) ∧
            W.variation univ ≤ ENNReal.ofReal ((B : ℝ) + ε) ∧
            ∀ q, W.variation (π ⁻¹' ball (π q) r) ≤
              (η : ℝ≥0∞) + (θ : ℝ≥0∞) + ENNReal.ofReal ε := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro π m ha hV hθ
  let J := {z : Vertex d // OnBoundary L z}
  let _ : Fintype J := (finite_setOf_onBoundary d L).fintype
  let K := max 1 (torusFillingPoincareConstant basis)
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  let b := τ / (3 * (K + 1))
  have hb : 0 < b := div_pos hτ (by positivity)
  have hCalc : K * (2 * b) + b ≤ τ := by
    have h := div_mul_cancel₀ τ (show 3 * (K + 1) ≠ 0 by positivity)
    change b * (3 * (K + 1)) = τ at h
    nlinarith only [h, mul_nonneg hK hb.le, hb]
  obtain ⟨ρ, hρ, hStage⟩ := A.exists_uniform_quotientSpliceStages_at_centers_near_compact_family
    (J := J) a V B hr hε hb (add_nonneg η.coe_nonneg θ.coe_nonneg) ha hV
    (fun x q => ENNReal.toReal_mono ENNReal.coe_ne_top (hθ x q))
  refine ⟨min ρ b, lt_min hρ hb, ?_⟩
  intro x f U hFin hU hB hη hNear δ hδ hEdge
  obtain ⟨y, hy, hSplice⟩ := hStage x f U hU hB
    (fun j q => ENNReal.toReal_mono ENNReal.coe_ne_top (hη j q))
    (fun j => (hNear j).trans_le (min_le_left _ _))
  have hD (j : J) : quotientLiftedIndicatorFlatDist
      (A.quotientMassClass (f j)).val (A.quotientMassClass (a y)).val ≤ 2 * b := by
    change dist (A.quotientMassClass (f j)).val (A.quotientMassClass (a y)).val ≤ 2 * b
    have hi := (hNear j).trans_le (min_le_right _ _)
    exact (dist_triangle _ (A.quotientMassClass (a x)).val _).trans (by linarith only [hi, hy])
  obtain ⟨F, hBoundary, hFine, _, hAll⟩ := A.exists_quotient_cubical_cell_refinement_all_dimensions
    hL hM (a y) f U (V y) hSize hδ hε (add_nonneg η.coe_nonneg θ.coe_nonneg) hSplice
    ((η : ℝ≥0∞) + (θ : ℝ≥0∞)) hEdge
    (fun j => ENNReal.toReal_mono ENNReal.coe_ne_top (hB j)) hD
    (fun j q => add_le_add (hη j q) (hθ y q))
  refine ⟨F, hBoundary, hFine, fun z hz => ?_⟩
  obtain ⟨hPer, hClose, _, hVar⟩ := hAll z hz
  have hy' : dist (A.quotientMassClass (a y)).val (A.quotientMassClass (a x)).val ≤ b :=
    (dist_comm _ _).trans_le hy.le
  have hClose' := (dist_triangle (A.quotientMassClass (F z)).val
    (A.quotientMassClass (a y)).val (A.quotientMassClass (a x)).val).trans
    ((add_le_add hClose hy').trans hCalc)
  obtain ⟨W, hWfin, hW, hWBall⟩ := hVar
  refine ⟨hPer, hClose', W, hWfin, hW, ?_, hWBall⟩
  have hm : 0 < m := Nat.cast_pos.mpr Nat.card_pos
  have hMeasure : quotientMassPerimeter (A.quotientMassClass (F z)) = W.variation.real univ / m := by
    change (torusIndicatorClassPerimeter (liftTorusOrbitFillingClass
      (IndicatorFilling.project (torusOrbitArea G basis) (F z).val))).toReal / m = _
    rw [liftTorusOrbitFillingClass_project, torusIndicatorClassPerimeter_project,
      torusAreaDensityPerimeter_eq_variation_univ _ W hW]
    rfl
  rw [hMeasure] at hPer
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (add_nonneg B.coe_nonneg hε.le)]
  exact (div_le_div_iff_of_pos_right hm).mp hPer

end MinMax.FlatTorus.AffineTorusAction
