import MinMax.FlatTorus.TorusDyadicPrefixFamily
import MinMax.FlatTorus.TorusMassFamilyConcentration
import MinMax.FlatTorus.TorusSquareTraceTransfer

/-!
# Joint contraction of families supported in one torus square

Fixed square restriction bounds give continuity at each mesh vertex.
Uniform no concentration then gives the jointly continuous limit.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal unitInterval

variable {basis : LatticeBasis}

private abbrev π (basis : LatticeBasis) (p : Plane) : Torus basis := p

/-- Fixed-square trace bounds yield joint contraction for continuously
oriented families supported in a sufficiently small projected square. -/
theorem exists_torusMass_square_contraction_of_restriction_bounds
    {X : Type*} [TopologicalSpace X]
    (hSquare : ∃ R > 0, ∀ (o : Plane) (r : ℝ), 0 < r → 2 * r < R →
      HasTorusIndicatorRestrictionBound (π basis '' planarDyadicSquare o r)
        (measurableSet_image_torusProjection (measurableSet_planarDyadicSquare _ _))) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ R > 0, ∀ (o : Plane) (f : C(X, IndicatorFilling (latticeArea basis)))
      (b : C(X, FinitePerimeterIndicatorClass basis)),
      (∀ x, IndicatorFilling.project (latticeArea basis) (f x) = (b x).val) →
      ∀ (U : X → VectorMeasure (Torus basis) Plane), ∀ [∀ x, IsFiniteMeasure (U x).variation],
      (∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
        vectorMeasureOneFormEval (U x) ω.val) →
      (∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ x q, (U x).variation (ball q δ) < ENNReal.ofReal ε) →
      ∀ r : ℝ, 0 < r → 2 * r < R →
        (∀ x, ∀ᵐ q ∂latticeArea basis, q ∉ π basis '' planarDyadicSquare o r → (f x).val q = 0) →
        ∃ p : C(X × I, FinitePerimeterIndicatorClass basis),
          (∀ x, p (x, 0) = finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)) ∧
          (∀ x, p (x, 1) = b x) ∧
          ∀ x t, torusFinitePerimeterClassPerimeter (p (x, t)) ≤
            (U x).variation.real (π basis '' planarDyadicSquare o r) +
              (2 * planarBoxRestrictionConstant) * (3 * r) := by
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  obtain ⟨R₁, hR₁, hBound⟩ := hSquare
  obtain ⟨R₂, hR₂, hInj⟩ := exists_uniform_torusProjection_injOn_ball basis
  obtain ⟨R₃, hR₃, hPath⟩ := exists_torusMass_dyadicPrefixFamily_of_continuous_vertices (basis := basis) (X := X)
  let R := min R₁ (min R₂ R₃)
  refine ⟨R, lt_min hR₁ (lt_min hR₂ hR₃), fun o f b hb U _ hU hBall r hr hSmall hSupp => ?_⟩
  have hTo₁ : 2 * r < R₁ := hSmall.trans_le (min_le_left _ _)
  have hTo₂ : 2 * r < R₂ := hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hTo₃ : 2 * r < R₃ := hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hInjSquare : InjOn (π basis) (planarDyadicSquare o r) := (hInj o).mono
    ((planarDyadicSquare_subset_closedBall o r).trans (closedBall_subset_ball hTo₂))
  have hVertex (n k : ℕ) (hk : k ≤ 4 ^ n) : ∃ a : C(X, FinitePerimeterIndicatorClass basis),
      ∀ x, (a x).val = IndicatorFilling.project (latticeArea basis) (torusDyadicPrefixFilling (f x) o r n k) := by
    have hCells (i : ℕ) (_ : i < 4 ^ n) :
        HasTorusIndicatorRestrictionBound (π basis '' planarDyadicCell o r n i)
          (measurableSet_image_torusProjection (measurableSet_planarDyadicCell _ _ _ _)) := by
      have hSide : 0 < r / (2 : ℝ) ^ n := div_pos hr (by positivity)
      have hLe : r / (2 : ℝ) ^ n ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ)))
      exact hBound (planarDyadicCellOrigin o r n i) _ hSide
        ((mul_le_mul_of_nonneg_left hLe two_pos.le).trans_lt hTo₁)
    obtain ⟨A, B, hA, hB, hCut⟩ := hasTorusIndicatorRestrictionBound_dyadicPrefix_of_cells o hr.le
      hInjSquare n k hk hCells
    exact exists_massContinuous_torusRestriction_of_bound _ _ hA hB hCut f b hb
  choose a ha using hVertex
  let z := finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)
  let g (n k : ℕ) (x : X) := if hk : k ≤ 4 ^ n then a n k hk x else z
  have hg (n k : ℕ) (hk : k ≤ 4 ^ n) : Continuous (g n k) := by
    simp only [g, dite_eq_left hk]
    exact (a n k hk).continuous
  have hgVal (n k : ℕ) (x : X) (hk : k ≤ 4 ^ n) : (g n k x).val =
      IndicatorFilling.project (latticeArea basis) (torusDyadicPrefixFilling (f x) o r n k) := by
    simp only [g, dite_eq_left hk, ha]
  obtain ⟨p, hp₀, hp₁, hp⟩ := hPath f U hU hBall o r hr hTo₃ g hg hgVal
  refine ⟨p, hp₀, fun x => ?_, hp⟩
  rw [hp₁ x]
  apply FinitePerimeterIndicatorClass.ext
  rw [hgVal 0 1 x (by decide), ← hb x]
  apply congrArg (IndicatorFilling.project (latticeArea basis))
  apply Subtype.ext
  let S := π basis '' planarDyadicPrefix o r 0 1
  have hS : MeasurableSet S := measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _)
  have hAll : S = π basis '' planarDyadicSquare o r := congrArg (π basis '' ·)
    (by simpa using planarDyadicPrefix_full o hr.le 0)
  change densitySplice S hS 0 (f x).val = (f x).val
  apply Lp.ext
  filter_upwards [ae_densitySplice_zero_eq_indicator S hS (f x).val, hSupp x] with q hq hOutside
  rw [hq]
  by_cases h : q ∈ S
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h, hOutside (by rwa [← hAll])]

/-- On a small square, a compact mass-continuous family has a joint
contraction whose perimeter exceeds that of each slice by at most the
uniform square error. -/
theorem exists_torusMass_square_contraction_of_supported_family
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hSquare : ∃ R > 0, ∀ (o : Plane) (r : ℝ), 0 < r → 2 * r < R →
      HasTorusIndicatorRestrictionBound (π basis '' planarDyadicSquare o r)
        (measurableSet_image_torusProjection (measurableSet_planarDyadicSquare _ _))) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ R > 0, ∀ (o : Plane) (r : ℝ), 0 < r → 2 * r < R →
      ∀ (f : C(X, IndicatorFilling (latticeArea basis))) (b : C(X, FinitePerimeterIndicatorClass basis)),
      (∀ x, IndicatorFilling.project (latticeArea basis) (f x) = (b x).val) →
      (∀ x, ∀ᵐ q ∂latticeArea basis, q ∉ π basis '' planarDyadicSquare o r → (f x).val q = 0) →
      ∃ p : C(X × I, FinitePerimeterIndicatorClass basis),
        (∀ x, p (x, 0) = finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)) ∧
        (∀ x, p (x, 1) = b x) ∧
        ∀ x t, torusFinitePerimeterClassPerimeter (p (x, t)) ≤
          torusFinitePerimeterClassPerimeter (b x) + (2 * planarBoxRestrictionConstant) * (3 * r) := by
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  obtain ⟨R, hR, hPath⟩ := exists_torusMass_square_contraction_of_restriction_bounds (X := X) hSquare
  refine ⟨R, hR, fun o r hr hSmall f b hb hSupp => ?_⟩
  let v (x : X) : FinitePerimeterFilling basis := ⟨f x, by
    have h := (b x).property
    rwa [← hb x, torusIndicatorClassPerimeter_project] at h⟩
  have hv (x : X) : finitePerimeterIndicatorClass (v x) = b x := FinitePerimeterIndicatorClass.ext (hb x)
  have hBd (x : X) := (torusAreaDensityPerimeter_ne_top_iff _).mp (v x).property
  choose U hFinite hU using hBd
  let _ (x : X) : IsFiniteMeasure (U x).variation := hFinite x
  have hCont : Continuous (fun x => finitePerimeterIndicatorClass (v x)) := by
    simpa only [hv] using b.continuous
  have hNoConc := exists_radius_variation_ball_lt_of_torusMassFamily v U hU hCont
  obtain ⟨p, h₀, h₁, hM⟩ := hPath o f b hb U hU hNoConc r hr hSmall hSupp
  refine ⟨p, h₀, h₁, fun x t => (hM x t).trans (add_le_add ?_ le_rfl)⟩
  unfold torusFinitePerimeterClassPerimeter
  rw [← hb x, torusIndicatorClassPerimeter_project,
    torusAreaDensityPerimeter_eq_variation_univ (f x).val (U x) (hU x)]
  exact measureReal_mono (subset_univ _) (measure_ne_top (U x).variation univ)

end MinMax.FlatTorus
