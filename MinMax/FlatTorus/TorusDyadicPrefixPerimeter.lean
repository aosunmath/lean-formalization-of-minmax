import MinMax.FlatTorus.PlanarDyadicPrefixBoxBound
import MinMax.FlatTorus.PlanarDyadicPrefixRefinement
import MinMax.FlatTorus.TorusBoundarySheetMeasure
import MinMax.FlatTorus.TorusExactLocalBoundary
import MinMax.FlatTorus.TorusPlanarRestriction
import MinMax.FlatTorus.IndicatorMassMetric

/-!
# Perimeters of projected dyadic prefixes

On an injective planar sheet, the variation term in the prefix estimate
is the original torus variation on the projected prefix.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set
open scoped ENNReal

variable {basis : LatticeBasis}

private abbrev π (basis : LatticeBasis) (p : Plane) : Torus basis := p

/-- Restriction to a measurable subset of the torus preserves indicator values. -/
noncomputable def torusRestrictedFilling (u : IndicatorFilling (latticeArea basis))
    (S : Set (Torus basis)) (hS : MeasurableSet S) : IndicatorFilling (latticeArea basis) :=
  ⟨densitySplice S hS 0 u.val, ae_densitySplice_eq_zero_or_one S hS 0 u.val
    ((Lp.coeFn_zero (E := ℝ) (p := 1) (μ := latticeArea basis)).mono
      (fun _ hx => Or.inl (hx.trans (Pi.zero_apply _)))) u.property⟩

/-- Adding a disjoint cut region changes the filling by exactly the perimeter
of the restriction to the new part. -/
theorem torusFillingMassCost_restrict_union (u : IndicatorFilling (latticeArea basis))
    (S T : Set (Torus basis)) (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : Disjoint S T) :
    torusFillingMassCost (torusRestrictedFilling u (S ∪ T) (hS.union hT))
      (torusRestrictedFilling u S hS) =
        torusAreaDensityPerimeter (torusRestrictedFilling u T hT).val := by
  have hId : densityParity u.val = u.val := by
    apply Lp.ext
    filter_upwards [coeFn_densityParity u.val, u.property] with x hx h
    have hZero : densityParityValue 0 = 0 := by simp
    have hOne : densityParityValue 1 = 1 := by simpa using densityParityValue_intCast 1
    rcases h with h | h <;> simp only [hx, h, hZero, hOne]
  unfold torusFillingMassCost
  change torusAreaDensityPerimeter (densityParity (densitySplice (S ∪ T) (hS.union hT) 0 u.val -
    densitySplice S hS 0 u.val)) = torusAreaDensityPerimeter (densitySplice T hT 0 u.val)
  rw [densitySplice_union_sub_of_disjoint S T hS hT hST, sub_zero,
    densityParity_densitySplice, densityParity_zero, hId]

/-- The perimeter bound for a dyadic prefix transfers to a single injective
sheet, with the interface term independent of the mesh depth. -/
theorem torusAreaDensityPerimeter_projectedDyadicPrefix_le
    (O : Set Plane) (hO : MeasurableSet O) (hInj : InjOn (π basis) O)
    (u : Lp ℝ 1 (latticeArea basis)) (f : Torus basis → ℝ)
    (hu : u =ᵐ[latticeArea basis] f)
    (v : Lp ℝ 1 (volume : Measure Plane))
    (hv : ∀ᵐ p ∂(volume : Measure Plane), p ∈ O → v p = f (π basis p))
    (hvBound : ∀ᵐ p ∂(volume : Measure Plane), |v p| ≤ 1)
    (W : VectorMeasure Plane Plane) [IsFiniteMeasure W.variation] (hW : HasPlanarDensityBoundary v W)
    (U : VectorMeasure (Torus basis) Plane)
    (hEq : U.restrict (π basis '' O) = (W.restrict O).map (π basis))
    (o : Plane) {r : ℝ} (hr : 0 < r) (hSquare : planarDyadicSquare o r ⊆ O)
    (n k : ℕ) (hk : k ≤ 4 ^ n) :
    let A := π basis '' planarDyadicPrefix o r n k
    torusAreaDensityPerimeter (densitySplice A (measurableSet_image_torusProjection
      (measurableSet_planarDyadicPrefix _ _ _ _)) 0 u) ≤
        U.variation A + ENNReal.ofReal ((2 * planarBoxRestrictionConstant) * (3 * r)) := by
  let S := planarDyadicPrefix o r n k
  have hS : MeasurableSet S := measurableSet_planarDyadicPrefix _ _ _ _
  have hSub := planarDyadicPrefix_subset_square o hr.le n k hk
  have hSO : S ⊆ O := hSub.trans hSquare
  have hBall : S ⊆ closedBall (0 : Plane) (2 * r + ‖o‖) := by
    intro p hp
    have hp' := planarDyadicSquare_subset_closedBall o r (hSub hp)
    have hDist := dist_triangle p o (0 : Plane)
    rw [dist_zero_right o] at hDist
    rw [mem_closedBall]
    exact hDist.trans (add_le_add hp' le_rfl)
  obtain ⟨V, hVfin, hV, hMass⟩ :=
    exists_planarDyadicPrefix_boundary_mass_le_of_bounded o hr n k hk v W hW hvBound
  let _ := hVfin
  have hTor := torusAreaDensityPerimeter_restrict_le_of_planar S hS
    (measurableSet_image_torusProjection hS) (hInj.mono hSO) hBall u v f hu
    (hv.mono fun _ hp hm => hp (hSO hm)) V hV
  have hVar := variation_apply_image_of_local_boundary_projection W U O hO hInj hEq S hS hSO
  exact hTor.trans (hMass.trans_eq (congrArg (· + _) hVar.symm))

/-- An indicator has a Borel representative with values in `[0, 1]` everywhere. -/
theorem exists_bounded_torusIndicator_representative
    (u : IndicatorFilling (latticeArea basis)) :
    ∃ f : Torus basis → ℝ, Measurable f ∧ (∀ q, ‖f q‖ ≤ 1) ∧
      u.val =ᵐ[latticeArea basis] f ∧ ∀ q, 0 ≤ f q := by
  classical
  have hM : AEStronglyMeasurable u.val (latticeArea basis) := Lp.aestronglyMeasurable u.val
  let g := hM.mk u.val
  have hg : Measurable g := hM.stronglyMeasurable_mk.measurable
  let f (q : Torus basis) : ℝ := if g q = 1 then 1 else 0
  have hf : Measurable f := Measurable.ite (hg (measurableSet_singleton 1)) measurable_const measurable_const
  have hfBound (q : Torus basis) : ‖f q‖ ≤ 1 := by
    by_cases h : g q = 1 <;> simp [f, h]
  have hAgree : u.val =ᵐ[latticeArea basis] f := by
    filter_upwards [hM.ae_eq_mk, u.property] with q hq hBinary
    change u.val q = g q at hq
    rcases hBinary with h | h <;> simp [f, ← hq, h]
  exact ⟨f, hf, hfBound, hAgree, fun q => by by_cases h : g q = 1 <;> simp [f, h]⟩

private theorem torusDyadicPrefixPerimeter_chart_of_cutoff
    (u : IndicatorFilling (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane)
    (x : Plane) (R : ℝ) (hInj : InjOn (π basis) (ball x R))
    (f : Torus basis → ℝ) (hfBound : ∀ q, ‖f q‖ ≤ 1) (hAgree : u.val =ᵐ[latticeArea basis] f)
    (χ : ContDiffBump x) (hIn : χ.rIn = R) (v : Lp ℝ 1 (volume : Measure Plane))
    (hv : ∀ᵐ p ∂(volume : Measure Plane), v p = χ p * f (π basis p))
    (W : VectorMeasure Plane Plane) [IsFiniteMeasure W.variation] (hW : HasPlanarDensityBoundary v W)
    (hEq : U.restrict (π basis '' ball x R) = (W.restrict (ball x R)).map (π basis)) :
    ∀ (o : Plane) {r : ℝ}, 0 < r → planarDyadicSquare o r ⊆ ball x R →
      ∀ (n k : ℕ), k ≤ 4 ^ n →
        let A := π basis '' planarDyadicPrefix o r n k
        torusAreaDensityPerimeter (torusRestrictedFilling u A
          (measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _))).val ≤
          U.variation A + ENNReal.ofReal ((2 * planarBoxRestrictionConstant) * (3 * r)) := by
  have hvBound : ∀ᵐ p ∂(volume : Measure Plane), |v p| ≤ 1 := by
    filter_upwards [hv] with p hp
    rw [hp, abs_mul, abs_of_nonneg χ.nonneg]
    have h := hfBound (π basis p)
    rw [Real.norm_eq_abs] at h
    exact (mul_le_mul_of_nonneg_left h χ.nonneg).trans (by simpa using χ.le_one (x := p))
  have hvAgree : ∀ᵐ p ∂(volume : Measure Plane), p ∈ ball x R → v p = f (π basis p) := by
    filter_upwards [hv] with p hp hMem
    have hχ : χ p = 1 := χ.one_of_mem_closedBall (by
      rw [hIn]
      exact ball_subset_closedBall hMem)
    rw [hp, hχ, one_mul]
  intro o r hr hSquare n k hk
  exact torusAreaDensityPerimeter_projectedDyadicPrefix_le (ball x R) measurableSet_ball hInj
    u.val f hAgree v hvAgree hvBound W hW U hEq o hr hSquare n k hk

/-- One chart radius works for the dyadic prefix estimates at every center
and for every finite-perimeter indicator. -/
theorem exists_uniform_torusDyadicPrefixPerimeter_chart (basis : LatticeBasis) :
    ∃ R : ℝ, 0 < R ∧ ∀ (u : IndicatorFilling (latticeArea basis))
      (U : VectorMeasure (Torus basis) Plane), ∀ [IsFiniteMeasure U.variation],
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
        vectorMeasureOneFormEval U ω.val) → ∀ x : Plane,
      InjOn (π basis) (ball x R) ∧
        ∀ (o : Plane) {r : ℝ}, 0 < r → planarDyadicSquare o r ⊆ ball x R →
          ∀ (n k : ℕ), k ≤ 4 ^ n →
            let A := π basis '' planarDyadicPrefix o r n k
            torusAreaDensityPerimeter (torusRestrictedFilling u A
              (measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _))).val ≤
              U.variation A + ENNReal.ofReal ((2 * planarBoxRestrictionConstant) * (3 * r)) := by
  obtain ⟨R, hR, hChart⟩ := exists_uniform_exact_local_planar_boundary_of_torus_density basis
  refine ⟨R, hR, fun u U _ hU x => ?_⟩
  obtain ⟨f, hf, hfBound, hAgree, _⟩ := exists_bounded_torusIndicator_representative u
  obtain ⟨χ, v, W, hIn, hInj, hv, hWfin, hW, hEq⟩ := hChart x u.val f hf hfBound hAgree U hU
  let _ := hWfin
  exact ⟨hInj, torusDyadicPrefixPerimeter_chart_of_cutoff u U x R hInj f hfBound hAgree χ hIn v hv W hW hEq⟩

/-- Every torus indicator with a finite distributional boundary admits a
chart in which the projected prefix estimate holds for all contained squares. -/
theorem exists_torusDyadicPrefixPerimeter_chart
    (u : IndicatorFilling (latticeArea basis))
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval U ω.val) (x : Plane) :
    ∃ R : ℝ, 0 < R ∧ InjOn (π basis) (ball x R) ∧
      ∀ (o : Plane) {r : ℝ}, 0 < r → planarDyadicSquare o r ⊆ ball x R →
        ∀ (n k : ℕ), k ≤ 4 ^ n →
          let A := π basis '' planarDyadicPrefix o r n k
          torusAreaDensityPerimeter (torusRestrictedFilling u A
            (measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _))).val ≤
            U.variation A + ENNReal.ofReal ((2 * planarBoxRestrictionConstant) * (3 * r)) := by
  obtain ⟨R, hR, hChart⟩ := exists_uniform_torusDyadicPrefixPerimeter_chart basis
  exact ⟨R, hR, hChart u U hU x⟩

end MinMax.FlatTorus
