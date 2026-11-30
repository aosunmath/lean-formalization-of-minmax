import MinMax.FlatTorus.PlanarBoundaryLocalAgreement
import MinMax.FlatTorus.QuotientPerimeterPlanarSheets

/-!
# Uniqueness of the relative quotient perimeter from planar charts

The normalized lifted variation is characterized by its regular-sheet
planar masses and by zero mass on the singular locus.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Metric Set

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 1300000 in
/-- Any measure computed from the same planar density on regular sheets,
and giving zero mass to the singular locus, is the normalized lifted variation. -/
theorem quotientBoundaryMeasure_eq_of_planar_charts
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (f : IndicatorFilling (latticeArea basis)) (F : Torus basis → ℝ)
    (hF : Measurable F) (hBound : ∀ y, ‖F y‖ ≤ 1) (hf : f.val =ᵐ[latticeArea basis] F)
    (hInvF : ∀ g : G, ∀ᵐ y ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ y) = f.val y)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property f.val = vectorMeasureOneFormEval U ω.val)
    (hInv : ∀ g : G, U.variation.map (A.smulHomeomorph g) = U.variation) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let q := torusOrbitProjection G basis
    let π (p : Plane) := (p : Torus basis)
    let P := q ∘ π
    ∀ m : Measure (TorusOrbit G basis),
      m (q '' {y | ∃ g : G, g ≠ 1 ∧ A.smulHomeomorph g y = y}) = 0 →
      (∀ x : Plane, (∀ g : G, A.smulHomeomorph g (π x) = π x → g = 1) →
        ∃ (r : ℝ) (v : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane),
          0 < r ∧ IsFiniteMeasure W.variation ∧ HasPlanarDensityBoundary v W ∧
          InjOn P (ball x r) ∧
          (∀ᵐ p ∂(volume : Measure Plane), p ∈ ball x r → v p = F (π p)) ∧
          ∀ s : Set (TorusOrbit G basis), MeasurableSet s → s ⊆ ball (P x) r →
            m s = W.variation (P ⁻¹' s ∩ ball x r)) →
      A.quotientBoundaryMeasure U = m := by
  dsimp only
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  let π (p : Plane) := (p : Torus basis)
  let P := q ∘ π
  intro m hNull hCharts
  let C : Set (Torus basis) := {y | ∃ g : G, g ≠ 1 ∧ A.smulHomeomorph g y = y}
  let ν := A.quotientBoundaryMeasure U
  have hSmall {x : Plane} {r R : ℝ} (hr : r ≤ R) (hInj : InjOn P (ball x R))
      {s : Set (TorusOrbit G basis)} (hSub : s ⊆ ball (P x) r) :
      P ⁻¹' s ∩ ball x R = P ⁻¹' s ∩ ball x r := by
    refine subset_antisymm ?_ (inter_subset_inter_right _ (ball_subset_ball hr))
    rintro p ⟨hp, hpR⟩
    refine ⟨hp, ?_⟩
    have hImage : P p ∈ P '' ball x r := by
      rw [show P '' ball x r = ball (P x) r from A.image_ball_lifted_torusOrbitProjection x r]
      exact hSub hp
    obtain ⟨z, hz, he⟩ := hImage
    exact (hInj (ball_subset_ball hr hz) hpR he) ▸ hz
  let Regular : Set (Torus basis) := Cᶜ
  have hLocal (y : Regular) : ∃ r : ℝ, 0 < r ∧
      ν.restrict (ball (q y.val) r) = m.restrict (ball (q y.val) r) := by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective y.val
    have hFree (g : G) (hg : A.smulHomeomorph g (π x) = π x) : g = 1 := by
      by_contra hg'
      exact y.property ⟨g, hg', by simpa [π, hx] using hg⟩
    obtain ⟨R, u, W, hR, hW, hU', hInj, hu, hν⟩ :=
      A.exists_quotientBoundaryMeasure_apply_eq_planar_of_trivial_stabilizer f F hF hBound hf
        U hU hInv x hFree
    obtain ⟨r, v, V, hr, hV, hV', hInj', hv, hm⟩ := hCharts x hFree
    let _ := hW
    let _ := hV
    let ρ := min R r
    have hρ : 0 < ρ := lt_min hR hr
    have hEq : W.restrict (ball x ρ) = V.restrict (ball x ρ) := by
      apply planarBoundary_restrict_eq_of_ae_local_agreement W V hU' hV' _ isOpen_ball
      filter_upwards [hu, hv] with p hp hp' hpρ
      exact (hp (ball_subset_ball (min_le_left _ _) hpρ)).trans
        (hp' (ball_subset_ball (min_le_right _ _) hpρ)).symm
    have hVar := congrArg VectorMeasure.variation hEq
    rw [VectorMeasure.variation_restrict measurableSet_ball, VectorMeasure.variation_restrict measurableSet_ball] at hVar
    refine ⟨ρ, hρ, (Measure.restrict_congr_meas measurableSet_ball).mpr ?_⟩
    intro s hs hsm
    have hs' : s ⊆ ball (P x) ρ := by simpa only [P, Function.comp_apply, π, hx] using hs
    have hLeft := hν s hsm (hs'.trans (ball_subset_ball (min_le_left _ _)))
    have hRight := hm s hsm (hs'.trans (ball_subset_ball (min_le_right _ _)))
    change ν s = m s
    rw [hLeft, hRight, hSmall (min_le_left _ _) hInj hs', hSmall (min_le_right _ _) hInj' hs']
    have hMeas (z : Set (TorusOrbit G basis)) (hz : MeasurableSet z) : MeasurableSet (P ⁻¹' z) :=
      hz.preimage ((continuous_torusOrbitProjection G basis).measurable.comp QuotientAddGroup.continuous_mk.measurable)
    have he := congrArg (fun μ : Measure Plane => μ (P ⁻¹' s)) hVar
    rwa [Measure.restrict_apply (hMeas s hsm), Measure.restrict_apply (hMeas s hsm)] at he
  choose r hr hEq using hLocal
  let S (y : Regular) := ball (q y.val) (r y)
  have hCover : Regular ⊆ ⋃ y : Regular, q ⁻¹' S y := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩
  obtain ⟨J, hJ, hJC⟩ := (HereditarilyLindelofSpace.isLindelof Regular).elim_countable_subcover
    (fun x : Regular => q ⁻¹' S x)
    (fun _ => isOpen_ball.preimage (continuous_torusOrbitProjection G basis)) hCover
  have hAll : q '' C ∪ (⋃ y ∈ J, S y) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective y
    by_cases hx : x ∈ C
    · exact Or.inl ⟨x, hx, rfl⟩
    · right
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hJC (show x ∈ Cᶜ from hx))
      obtain ⟨hjJ, hjx⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjJ, hjx⟩⟩
  have hZero : ν.restrict (q '' C) = m.restrict (q '' C) := by
    rw [Measure.restrict_eq_zero.mpr (A.quotientBoundaryMeasure_singular_eq_zero hEffective f hInvF U hU),
      Measure.restrict_eq_zero.mpr hNull]
  have hChart : ν.restrict (⋃ y ∈ J, S y) = m.restrict (⋃ y ∈ J, S y) :=
    (Measure.restrict_biUnion_congr hJ).mpr fun y _ => hEq y
  have h := Measure.restrict_union_congr.mpr ⟨hZero, hChart⟩
  simpa only [hAll, Measure.restrict_univ] using h

end MinMax.FlatTorus.AffineTorusAction
