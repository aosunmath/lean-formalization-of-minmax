import MinMax.FlatTorus.QuotientUniformSpliceStages
import MinMax.VolumeSpectrum.CubicalCellRefinement

/-! # Refining one quotient parameter cell -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set MinMax.CubicalCollar
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 1300000 in
/-- Simultaneous quotient splice stages give a fine labeling of a whole
cubical cell. The refined boundary has the prescribed coarse labels, each
fine edge has a controlled mass jump, and the new values have controlled
perimeter, flat distance, and local variation. -/
theorem exists_quotient_cubical_cell_refinement
    {d : ℕ} (hd : 0 < d) {L M : ℤ} (hL : 0 < L) (hM : 8 ≤ M)
    (a : A.QuotientFinitePerimeterFilling)
    (f : {z : Vertex d // OnBoundary L z} → A.QuotientFinitePerimeterFilling)
    (U : {z : Vertex d // OnBoundary L z} → VectorMeasure (Torus basis) Plane)
    (V : VectorMeasure (Torus basis) Plane)
    {N : ℕ} (hR : 2 * (N : ℤ) + 2 ≤ M * L)
    {δ ε η B D r : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hη : 0 ≤ η)
    (hSplice : A.HasQuotientSpliceStages f a U V N ε η) (C : ℝ≥0∞) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    let π := torusOrbitProjection G basis
    let m : ℝ := Nat.card G
    (∀ j k, AxisAdjacent j.val k.val →
      dist (A.quotientMassClass (f j)) (A.quotientMassClass (f k)) ≤ δ) →
    (∀ j, (U j).variation.real univ ≤ B) →
    (∀ j, quotientLiftedIndicatorFlatDist (A.quotientMassClass (f j)).val (A.quotientMassClass a).val ≤ D) →
    (∀ j q, (U j).variation (π ⁻¹' ball (π q) r) + V.variation (π ⁻¹' ball (π q) r) ≤ C) →
    ∃ F : Vertex d → A.QuotientFinitePerimeterFilling,
      (∀ x, OnBoundary (M * L) x → ∃ j : {z : Vertex d // OnBoundary L z},
        (∀ i, j.val i = ⌊(x i : ℝ) / M⌋) ∧ A.quotientMassClass (F x) = A.quotientMassClass (f j)) ∧
      (∀ x y, InCube (M * L) x → InCube (M * L) y → CoordinatewiseClose x y →
        dist (A.quotientMassClass (F x)) (A.quotientMassClass (F y)) ≤
          (2 * d : ℕ) * (δ + ε / m) + (η + ε) / m) ∧
      (∀ x, 2 * vertexRadius x ≤ M * L → F x = a) ∧
      ∀ x, InCube (M * L) x →
        quotientMassPerimeter (A.quotientMassClass (F x)) ≤ (B + ε) / m ∧
        quotientLiftedIndicatorFlatDist (A.quotientMassClass (F x)).val (A.quotientMassClass a).val ≤
          max 1 (torusFillingPoincareConstant basis) * D ∧
        ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
          (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property
            (liftTorusOrbitFilling (F x).val).val = vectorMeasureOneFormEval W ω.val) ∧
          ∀ q, W.variation (π ⁻¹' ball (π q) r) ≤ C + ENNReal.ofReal ε := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  intro π m hEdge hB hD hLocal
  obtain ⟨p, hStart, hFinal, hPer, hVert, hHorz, hNear, hVar⟩ := hSplice
  have hm : 0 < m := Nat.cast_pos.mpr Nat.card_pos
  let Y := A.QuotientFinitePerimeterFilling
  let _ : PseudoMetricSpace Y := PseudoMetricSpace.induced A.quotientMassClass inferInstance
  let P (b : Y) : Prop :=
    quotientMassPerimeter (A.quotientMassClass b) ≤ (B + ε) / m ∧
    quotientLiftedIndicatorFlatDist (A.quotientMassClass b).val (A.quotientMassClass a).val ≤
      max 1 (torusFillingPoincareConstant basis) * D ∧
    ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property
        (liftTorusOrbitFilling b.val).val = vectorMeasureOneFormEval W ω.val) ∧
      ∀ q, W.variation (π ⁻¹' ball (π q) r) ≤ C + ENNReal.ofReal ε
  have hP (n : ℕ) (j : {z : Vertex d // OnBoundary L z}) : P (p n j) := by
    refine ⟨(hPer n j).trans (div_le_div_of_nonneg_right (add_le_add (hB j) le_rfl) hm.le),
      (hNear n j).trans (mul_le_mul_of_nonneg_left (hD j) (zero_le_one.trans (le_max_left _ _))), ?_⟩
    obtain ⟨W, hW, hBdry, hWV⟩ := hVar n j
    exact ⟨W, hW, hBdry, fun q => (hWV _).trans (add_le_add (hLocal j q) le_rfl)⟩
  have ha : P a := by
    let j : {z : Vertex d // OnBoundary L z} :=
      ⟨fun _ => L, fun _ => abs_of_nonneg hL.le |>.le, 0, abs_of_nonneg hL.le⟩
    have h := hP N j
    rwa [hFinal N j le_rfl] at h
  let Q (t : ℤ) (z : Vertex d) : Y := if hz : OnBoundary L z then p t.toNat ⟨z, hz⟩ else a
  have hLabel (t : ℤ) (j : {z : Vertex d // OnBoundary L z}) : Q t j.val = p t.toNat j :=
    dite_eq_left j.property
  have hAxis (t : ℤ) {z w : Vertex d} (_ : 0 ≤ t) (_ : t ≤ N) (hz : OnBoundary L z)
      (hw : OnBoundary L w) (he : AxisAdjacent z w) :
      dist (Q t z) (Q t w) ≤ δ + ε / m := by
    rw [hLabel t ⟨z, hz⟩, hLabel t ⟨w, hw⟩]
    exact (hHorz t.toNat ⟨z, hz⟩ ⟨w, hw⟩).trans
      (add_le_add (hEdge ⟨z, hz⟩ ⟨w, hw⟩ he) le_rfl)
  have hStep (t : ℤ) (z : Vertex d) (ht : 0 ≤ t) (htN : t < N) (hz : OnBoundary L z) :
      dist (Q t z) (Q (t + 1) z) ≤ (η + ε) / m := by
    rw [hLabel t ⟨z, hz⟩, hLabel (t + 1) ⟨z, hz⟩, show (t + 1).toNat = t.toNat + 1 by omega]
    exact hVert t.toNat ⟨z, hz⟩ (by omega)
  have hEnd (z : Vertex d) (hz : OnBoundary L z) : Q (N : ℤ) z = a := by
    rw [hLabel (N : ℤ) ⟨z, hz⟩]
    exact hFinal _ _ (by omega)
  obtain ⟨F, hBoundary, hFine, hAll, hCenter⟩ := exists_cubical_refinement_of_splice_stages
    hd hL hM (Int.natCast_nonneg N) hR Q a
    (add_nonneg hδ (div_nonneg hε.le hm.le)) (div_nonneg (add_nonneg hη hε.le) hm.le)
    hAxis hStep hEnd P (fun t z _ _ hz => (hLabel t ⟨z, hz⟩).symm ▸ hP t.toNat ⟨z, hz⟩) ha
  refine ⟨F, ?_, hFine, hCenter, hAll⟩
  intro x hx
  have hMR : 0 < M * L := mul_pos (by omega) hL
  let v : RadialVertex d := ⟨x, M * L, hMR, hx.1, by
    obtain ⟨i, hi⟩ := hx.2
    exact ⟨i, (abs_eq hMR.le).mp hi⟩⟩
  let j : {z : Vertex d // OnBoundary L z} :=
    ⟨roundedProjection L v, roundedProjection_mem_boundary L hL.le v⟩
  have hj (i : Fin (d + 1)) : j.val i = ⌊(x i : ℝ) / M⌋ :=
    roundedProjection_outer hL (by omega) v rfl i
  refine ⟨j, hj, ?_⟩
  rw [hBoundary x hx, ← funext hj, hLabel 0 j]
  exact hStart j

end MinMax.FlatTorus.AffineTorusAction
