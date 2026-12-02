import MinMax.FlatTorus.TorusDyadicLoopFlatApproximation
import MinMax.FlatTorus.TorusPolyhedralCycleWinding

/-! # Endpoint-preserving polyhedral approximations of Lipschitz torus paths -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

private noncomputable def dyadicArcVertex (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) (n j : ℕ) : Plane :=
  pathExtension (liftTorusPath basis x γ hx) ((j : ℝ) / (2 : ℝ)^n)

/-- The projected segment chain between successive vertices of the lifted path. -/
noncomputable def torusDyadicArcChain (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) (n : ℕ) : torusPolyhedralOneChains basis :=
  ∑ j ∈ Finset.range (2^n), torusPolyhedralSegment basis
    (dyadicArcVertex x γ hx n j) (dyadicArcVertex x γ hx n (j + 1))

private theorem dyadicArcVertex_zero (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) (n : ℕ) : dyadicArcVertex x γ hx n 0 = x := by
  change pathExtension (liftTorusPath basis x γ hx) ((0 : ℕ) / (2 : ℝ)^n) = _
  rw [Nat.cast_zero, zero_div, pathExtension_zero, liftTorusPath_zero]

private theorem dyadicArcVertex_last (x : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) (n : ℕ) : dyadicArcVertex x γ hx n (2^n) = liftTorusPath basis x γ hx 1 := by
  have h : (((2 : ℕ)^n : ℕ) : ℝ) / (2 : ℝ)^n = 1 := by
    push_cast
    exact div_self (by positivity)
  simp only [dyadicArcVertex, h, pathExtension_one]

theorem endpoint_torusDyadicArcChain (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) (n : ℕ) :
    torusPolyhedralEndpoint basis (torusDyadicArcChain x γ hx n) = Finsupp.single b 1 - Finsupp.single a 1 := by
  unfold torusDyadicArcChain
  rw [map_sum]
  let q (j : ℕ) := Finsupp.single ((dyadicArcVertex x γ hx n j : Plane) : Torus basis) (1 : ℤ)
  have hη (j : ℕ) : torusPolyhedralEndpoint basis (torusPolyhedralSegment basis
      (dyadicArcVertex x γ hx n j) (dyadicArcVertex x γ hx n (j + 1))) = q (j + 1) - q j :=
    torusPolyhedralEndpoint_segment _ _
  simp only [hη]
  rw [Finset.sum_range_sub]
  simp only [q, dyadicArcVertex_zero, dyadicArcVertex_last, hx, coe_liftTorusPath_one]

/-- Dyadic polygonal approximation of an arc preserves its total vector. -/
theorem totalVector_torusDyadicArcChain (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ) (n : ℕ) :
    (torusDyadicArcChain x γ hx n).val univ = torusPathVectorMeasure x γ hx univ := by
  let V : torusPolyhedralOneChains basis →+ Plane := ⟨⟨fun U => U.val univ, rfl⟩, fun _ _ => rfl⟩
  change V (torusDyadicArcChain x γ hx n) = _
  rw [torusDyadicArcChain, map_sum]
  have h (i : ℕ) : V (torusPolyhedralSegment basis
      (dyadicArcVertex x γ hx n i) (dyadicArcVertex x γ hx n (i + 1))) =
        dyadicArcVertex x γ hx n (i + 1) - dyadicArcVertex x γ hx n i :=
    torusSegmentVectorMeasure_univ _ _
  simp only [h, Finset.sum_range_sub, dyadicArcVertex_zero, dyadicArcVertex_last,
    torusPathVectorMeasure_univ x γ hx hγ]

theorem sum_edist_dyadicArcVertex_le_length (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) (n : ℕ) :
    (∑ j ∈ Finset.range (2^n), edist (dyadicArcVertex x γ hx n j)
      (dyadicArcVertex x γ hx n (j + 1))) ≤ eVariationOn γ univ := by
  let F := liftTorusPath basis x γ hx
  let t (j : ℕ) : I := projIcc 0 1 zero_le_one ((j : ℝ) / (2 : ℝ)^n)
  have ht : Monotone t := by
    intro i j hij
    apply monotone_projIcc
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  rw [← eVariationOn_liftTorusPath basis x γ hx]
  change (∑ j ∈ Finset.range (2 ^ n), edist (F (t j)) (F (t (j + 1)))) ≤ eVariationOn F univ
  calc
    _ = ∑ j ∈ Finset.range (2 ^ n), edist (F (t (j + 1))) (F (t j)) :=
      Finset.sum_congr rfl (fun _ _ => edist_comm _ _)
    _ ≤ _ := eVariationOn.sum_le (n := 2 ^ n) (f := F) (u := t) ht (fun _ => mem_univ _)

private theorem eval_torusDyadicArcChain (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) (n : ℕ) (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (torusDyadicArcChain x γ hx n).val ω =
      dyadicPolygonEval (pathExtension (liftTorusPath basis x γ hx)) n (fun p : Plane => ω (p : Torus basis)) := by
  let T : torusPolyhedralOneChains basis →+ ℝ :=
    { toFun := fun U => vectorMeasureOneFormEval U.val ω
      map_zero' := vectorMeasureOneFormEval_zero _
      map_add' U V := vectorMeasureOneFormEval_add U.val V.val ω.continuous.measurable ω.norm_coe_le_norm }
  change T (torusDyadicArcChain x γ hx n) = _
  rw [torusDyadicArcChain, map_sum, dyadicPolygonEval]
  apply Finset.sum_congr rfl
  intro j _
  change vectorMeasureOneFormEval (torusSegmentVectorMeasure basis
    (dyadicArcVertex x γ hx n j) (dyadicArcVertex x γ hx n (j + 1))) ω = _
  rw [vectorMeasureOneFormEval_torusSegment]
  rfl

set_option maxHeartbeats 650000 in
/-- A Lipschitz arc differs from its dyadic segment chain by the boundary
of an integer density with an explicit area bound. -/
theorem exists_integral_torus_filling_of_arc_sub_dyadicPolygon (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ) (n : ℕ) :
    ∃ u : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) ∧
      ‖u‖ ≤ (K : ℝ)^2 / (4 * (2 : ℝ)^n) ∧
      ∀ ω : SmoothTorusOneForm basis,
        areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval (torusPathVectorMeasure x γ hx) ω.val -
          vectorMeasureOneFormEval (torusDyadicArcChain x γ hx n).val ω.val := by
  let F := liftTorusPath basis x γ hx
  have hF : LipschitzWith K F := lipschitzWith_liftTorusPath basis x γ hx hγ
  have hI : IntervalIntegrable (planePathVelocity F) volume 0 1 :=
    ⟨integrable_planePathVelocity hF, by simp⟩
  obtain ⟨u, hu, hm, _, hbd⟩ := exists_integral_planar_filling_of_path_sub_dyadicPolygon
    (lipschitzWith_pathExtension hF) (ae_hasDerivAt_planePathVelocity hF) hI n
  refine ⟨projectPlanarDensityL1 basis u, ae_projectPlanarDensityL1_integer basis u hu,
    (norm_projectPlanarDensityL1_le basis u).trans hm, ?_⟩
  intro ω
  let ω₀ (p : Plane) := ω.val (p : Torus basis)
  let ψ : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω.val,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω.val ω.property⟩
  have hD (p : Plane) : ψ (p : Torus basis) = planarExteriorDerivativeCoefficient ω₀ p := by
    simp only [ψ, ContinuousMap.coe_mk, exteriorDerivativeCoefficient, testDerivative_coe,
      planarExteriorDerivativeCoefficient, ω₀]
  have hproj (t : ℝ) : (pathExtension F t : Torus basis) = γ.extend t :=
    congrFun (liftTorusPath_lifts basis x γ hx) (projIcc 0 1 zero_le_one t)
  change (∫ q, projectPlanarDensityL1 basis u q * ψ q ∂latticeArea basis) = _
  rw [integral_projectPlanarDensityL1_mul basis u ψ]
  simp_rw [hD]
  rw [hbd ω₀ ω.property, intervalIntegral.integral_of_le zero_le_one,
    eval_torusDyadicArcChain, vectorMeasureOneFormEval_torusPath x γ hx hγ]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun t =>
    congrArg (fun q : Torus basis => ω.val q (planePathVelocity F t)) (hproj t))

end MinMax.FlatTorus
