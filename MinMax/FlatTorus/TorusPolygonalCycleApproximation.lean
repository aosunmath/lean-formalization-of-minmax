import MinMax.FlatTorus.TorusDyadicLoopFlatApproximation
import MinMax.FlatTorus.TorusDensityClosedGraph
import MinMax.FlatTorus.TorusFiniteLoopApproximation
import MinMax.FlatTorus.TorusIndicatorLoopDecomposition
import MinMax.FlatTorus.TorusParityRepresentatives

/-! # Polygonal approximation of torus boundary measures -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-- A finite polygonal path in a torus covering plane whose projection
is closed. The vertices used are the indices from zero through `edges`. -/
structure TorusPolygonalLoop (basis : LatticeBasis) where
  edges : ℕ
  vertex : ℕ → Plane
  closed_projection : (vertex edges : Torus basis) = (vertex 0 : Torus basis)

namespace TorusPolygonalLoop

variable {basis : LatticeBasis}

/-- The lifted endpoint displacement of the polygonal loop. -/
def winding (P : TorusPolygonalLoop basis) : Plane := P.vertex P.edges - P.vertex 0

theorem winding_mem_lattice (P : TorusPolygonalLoop basis) : P.winding ∈ lattice basis :=
  QuotientAddGroup.eq_iff_sub_mem.mp P.closed_projection

/-- The sum of the covering-plane segment lengths. -/
noncomputable def length (P : TorusPolygonalLoop basis) : ℝ :=
  ∑ j ∈ Finset.range P.edges, dist (P.vertex j) (P.vertex (j + 1))

/-- Evaluate a periodic one-form by integrating it along the projected segments. -/
noncomputable def eval (P : TorusPolygonalLoop basis) (ω : ContinuousOneForm basis) : ℝ :=
  ∑ j ∈ Finset.range P.edges, planeSegmentEval (P.vertex j) (P.vertex (j + 1))
    (fun x : Plane => ω (x : Torus basis))

end TorusPolygonalLoop

variable {basis : LatticeBasis}

set_option maxHeartbeats 900000 in
/-- A Lipschitz loop admits polygonal approximation of the same winding
and no greater length. The difference bounds an integer density whose
area tends to zero with the mesh. -/
theorem exists_polygonalLoop_approximation (x : Plane) {a : Torus basis} (γ : Path a a)
    (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ) (n : ℕ) :
    ∃ P : TorusPolygonalLoop basis,
      P.winding = torusPathVectorMeasure x γ hx univ ∧
      P.length ≤ (eVariationOn γ univ).toReal ∧
      ∃ u : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) ∧
        ‖u‖ ≤ (K : ℝ)^2 / (4 * (2 : ℝ)^n) ∧
        ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
          areaDensityBoundary ω hω u = vectorMeasureOneFormEval (torusPathVectorMeasure x γ hx) ω - P.eval ω := by
  let β : Path (x : Torus basis) (x : Torus basis) := γ.cast hx hx
  have hβ : LipschitzWith K β := hγ
  have hSameMeasure : torusLoopVectorMeasure x β = torusPathVectorMeasure x γ hx :=
    torusPathVectorMeasure_cast x γ hx hx hx
  let F := pathExtension (liftTorusLoop basis x β)
  let q (j : ℕ) := F ((j : ℝ) / (2 : ℝ)^n)
  have hq₀ : q 0 = x := by
    rw [show q 0 = F 0 by simp [q]]
    exact (pathExtension_zero _).trans (liftTorusLoop_zero basis x β)
  have hq₁ : q (2 ^ n) = liftTorusLoop basis x β 1 := by
    have hcast : (((2 : ℕ)^n : ℕ) : ℝ) / (2 : ℝ)^n = 1 := by
      push_cast
      exact div_self (by positivity)
    rw [show q (2^n) = F 1 by simp only [q, hcast]]
    exact pathExtension_one _
  let P : TorusPolygonalLoop basis := ⟨2^n, q, by
    rw [hq₀, hq₁]
    exact congrFun (liftTorusLoop_lifts basis x β) 1 |>.trans β.target⟩
  obtain ⟨u, hInt, hNorm, hEval⟩ := exists_integral_torus_filling_of_loop_sub_dyadicPolygon x β hβ n
  refine ⟨P, ?_, ?_, u, hInt, hNorm, ?_⟩
  · change q (2^n) - q 0 = _
    rw [hq₀, hq₁, torusPathVectorMeasure_univ _ _ _ hγ, liftTorusLoop]
    rw [liftTorusPath_cast basis x γ hx hx hx]
  · have h := sum_edist_dyadic_lift_vertices_le_torusLoop_length x β n
    have hFin : eVariationOn β univ ≠ ∞ := by
      rw [← eVariationOn_liftTorusLoop, ← ofReal_integral_planePathVelocity_norm_eq_length
        (lipschitzWith_liftTorusLoop basis x β hβ)]
      exact ENNReal.ofReal_ne_top
    have h' := ENNReal.toReal_mono hFin h
    change P.length ≤ (eVariationOn β univ).toReal
    rw [ENNReal.toReal_sum (fun j _ => edist_ne_top (q j) (q (j + 1)))] at h'
    simpa only [P, TorusPolygonalLoop.length, q, F, dist_edist] using h'
  · intro ω hω
    change (∫ z, u z * exteriorDerivativeCoefficient ω z ∂latticeArea basis) = _
    have hArc : vectorMeasureOneFormEval (torusLoopVectorMeasure x β) ω =
        ∫ t in Ioc (0 : ℝ) 1, ω (β.extend t) (planePathVelocity (liftTorusLoop basis x β) t) :=
      vectorMeasureOneFormEval_torusPath x β rfl hβ ω
    rw [hEval ω hω, ← hSameMeasure, hArc]
    rfl

private theorem vectorMeasureOneFormEval_sum_loops {H : Set (Torus basis)}
    (D : SupportedLoopFamily H) (s : Finset D.Index) (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (∑ j ∈ s, D.loopMeasure j) ω =
      ∑ j ∈ s, vectorMeasureOneFormEval (D.loopMeasure j) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    let _ : IsFiniteMeasure (D.loopMeasure j).variation := ⟨D.variation_loopMeasure_lt_top j⟩
    let _ := D.isFiniteMeasure_finset_sum_loopMeasure_variation s
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm, ih]

set_option maxHeartbeats 1400000 in
/-- A summable simple-loop representation of a finite measure can be
replaced by finitely many projected polygonal loops. The finite polygons
have the original total winding and no greater total length. Their
difference from the original measure bounds an arbitrarily small integer
density. -/
theorem SupportedLoopFamily.exists_finite_polygonal_approximation {H : Set (Torus basis)}
    {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure U.variation] (hD : D.Represents U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (P : J → TorusPolygonalLoop basis),
      (∑ j, (P j).winding) = U univ ∧ (∑ j, (P j).length) ≤ D.totalLength ∧
      ∃ u : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) ∧ ‖u‖ < ε ∧
        ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
          areaDensityBoundary ω hω u = vectorMeasureOneFormEval U ω - ∑ j, (P j).eval ω := by
  classical
  let δ := min 1 (ε / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨s, hs, hLength⟩ := D.exists_finite_truncation_with_winding hδ
  let J := {j : D.Index // j ∈ s}
  let η := ε / (2 * ((Fintype.card J : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hPiece (j : J) : ∃ P : TorusPolygonalLoop basis,
      P.winding = D.loopMeasure j univ ∧ P.length ≤ D.length j ∧
      ∃ u : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) ∧ ‖u‖ ≤ η ∧
        ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
          areaDensityBoundary ω hω u = vectorMeasureOneFormEval (D.loopMeasure j) ω - P.eval ω := by
    have hPow : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨n, hn⟩ := (hPow.eventually_gt_atTop ((D.lipschitzBound j : ℝ)^2 / (4 * η))).exists
    obtain ⟨P, hW, hL, u, hInt, hNorm, hEval⟩ := exists_polygonalLoop_approximation
      (D.initialLift j) (D.loop j) (D.initialLift_coe j) (D.lipschitz j) n
    refine ⟨P, hW, hL, u, hInt, hNorm.trans ?_, hEval⟩
    apply (div_le_iff₀ (by positivity)).mpr
    have hb := (div_lt_iff₀ (show 0 < 4 * η by positivity)).mp hn
    exact le_of_lt (by linarith only [hb])
  choose P hWind hPLength v hInt hNorm hEval using hPiece
  obtain ⟨w, hwInt, hwMass, hwEval⟩ := D.exists_tail_integerDensity hD s hs
  let d := D.totalLength - ∑ j ∈ s, D.length j
  have hd₀ : 0 ≤ d := sub_nonneg.mpr (D.summableLength.sum_le_tsum s (fun j _ => D.length_nonneg j))
  have hd₁ : d ≤ 1 := hLength.le.trans (min_le_left _ _)
  have hdε : d < ε / 2 := hLength.trans_le (min_le_right _ _)
  have hwSmall : ‖w‖ < ε / 2 := by
    apply lt_of_le_of_lt hwMass
    apply lt_of_le_of_lt _ hdε
    apply (div_le_iff₀ (by positivity)).mpr
    have hπ : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
    have hSquare := mul_le_mul_of_nonneg_left hd₁ hd₀
    rw [mul_one] at hSquare
    calc
      d ^ 2 ≤ d := by rw [pow_two]; exact hSquare
      _ ≤ d * (4 * Real.pi) := le_mul_of_one_le_right hd₀ hπ
  have hFinSum : IsFiniteMeasure (∑ j ∈ s, D.loopMeasure j).variation :=
    D.isFiniteMeasure_finset_sum_loopMeasure_variation s
  let z := ∑ j, v j
  have hzInt : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, z q = k :=
    ae_integer_of_hasSum_L1 hInt (hasSum_fintype v)
  have hzMass : ‖z‖ ≤ ε / 2 := by
    apply (norm_sum_le _ _).trans
    calc
      ∑ j, ‖v j‖ ≤ ∑ _j : J, η := Finset.sum_le_sum fun j _ => hNorm j
      _ = (Fintype.card J : ℝ) * η := by simp
      _ ≤ ((Fintype.card J : ℝ) + 1) * η :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
      _ = ε / 2 := by dsimp [η]; field_simp
  refine ⟨J, inferInstance, P, ?_, ?_, w + z, ae_integerDensity_add hwInt hzInt, ?_, ?_⟩
  · simp only [hWind]
    rw [← s.sum_subtype (fun _ => Iff.rfl) (fun j => D.loopMeasure j univ)]
    exact (hasSum_sum_of_ne_finset_zero (fun j hj => not_ne_iff.mp (fun h => hj (hs j h)))).unique
      (hD univ MeasurableSet.univ)
  · calc
      ∑ j, (P j).length ≤ ∑ j : J, D.length j := Finset.sum_le_sum fun j _ => hPLength j
      _ = ∑ j ∈ s, D.length j := (s.sum_subtype (fun _ => Iff.rfl) D.length).symm
      _ ≤ D.totalLength := D.summableLength.sum_le_tsum _ fun j _ => D.length_nonneg j
  · exact (norm_add_le _ _).trans_lt (by linarith only [hwSmall, hzMass])
  · intro ω hω
    rw [map_add, hwEval ω hω, vectorMeasureOneFormEval_sub,
      vectorMeasureOneFormEval_sum_loops, show z = ∑ j, v j from rfl, map_sum]
    simp only [hEval, Finset.sum_sub_distrib]
    rw [s.sum_subtype (fun _ => Iff.rfl) (fun j => vectorMeasureOneFormEval (D.loopMeasure j) ω)]
    ring

/-- Every finite-perimeter torus filling has polygonal boundary
approximations with perimeter control and arbitrarily small integer
filling error. -/
theorem exists_finite_polygonal_approximation_of_indicator (f : IndicatorFilling (latticeArea basis))
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (P : J → TorusPolygonalLoop basis),
      (∑ j, (P j).winding) = 0 ∧ (∑ j, (P j).length) ≤ U.variation.real univ ∧
      ∃ u : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) ∧ ‖u‖ < ε ∧
        ∀ ω : SmoothTorusOneForm basis,
          areaDensityBoundary ω.val ω.property (f.val - u) = ∑ j, (P j).eval ω.val := by
  obtain ⟨D, hD, hLength⟩ := exists_mass_additive_simpleLoopFamily_of_areaIndicatorBoundary f U hU
  obtain ⟨J, fJ, P, hWind, hLen, u, hInt, hMass, hEval⟩ := D.exists_finite_polygonal_approximation hD hε
  refine ⟨J, fJ, P, hWind.trans (isTorusDensityRepresentative_of_indicatorBoundary f U hU).2,
    hLen.trans_eq hLength, u, hInt, hMass, fun ω => ?_⟩
  rw [map_sub, hU ω, hEval ω.val ω.property]
  ring

end MinMax.FlatTorus
