import MinMax.FlatTorus.QuotientPlanarFillingRepresentation
import MinMax.FlatTorus.QuotientProjectedMixedFaithfulness

/-! # Relative flat costs with fillings described on planar sheets -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The signed determinant action of a planar density on quotient tests. -/
noncomputable def quotientPlanarDensityAction
    (V : Set Plane) (a : Lp ℝ 1 ((volume : Measure Plane).restrict V)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    LipschitzTest (TorusOrbit G basis) → LipschitzTest (TorusOrbit G basis) →
      LipschitzTest (TorusOrbit G basis) → ℝ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let p (x : Plane) := torusOrbitProjection G basis (x : Torus basis)
  exact fun f π ρ => ∫ x : Plane, a x * f (p x) *
    planeWedge (fderiv ℝ (π.toFun ∘ p) x) (fderiv ℝ (ρ.toFun ∘ p) x)
    ∂((volume : Measure Plane).restrict V)

/-- The boundary of an oriented planar density, evaluated by quotient
Lipschitz tests through the plane-to-quotient projection. -/
noncomputable def quotientPlanarDensityBoundary
    (V : Set Plane) (a : Lp ℝ 1 ((volume : Measure Plane).restrict V)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    LipschitzTest (TorusOrbit G basis) → LipschitzTest (TorusOrbit G basis) → ℝ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let p := fun x : Plane => torusOrbitProjection G basis (x : Torus basis)
  exact fun f π => ∫ x : Plane, a x *
    planeWedge (fderiv ℝ (f.toFun ∘ p) x) (fderiv ℝ (π.toFun ∘ p) x)
    ∂((volume : Measure Plane).restrict V)

theorem quotientPlanarDensityAction_const_one (V : Set Plane)
    (a : Lp ℝ 1 ((volume : Measure Plane).restrict V)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ f π, A.quotientPlanarDensityAction V a (LipschitzTest.const 1) f π =
      A.quotientPlanarDensityBoundary V a f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f π
  simp only [quotientPlanarDensityAction, quotientPlanarDensityBoundary, LipschitzTest.const, mul_one]

/-- An injective quotient sheet has an exact torus lift of its density and action. -/
theorem exists_projectedDensity_action_of_planarSheet
    (V : Set Plane) (a : Lp ℝ 1 ((volume : Measure Plane).restrict V))
    (hV : MeasurableSet V) (hFinite : (volume : Measure Plane) V ≠ ∞)
    (hInt : ∀ᵐ x ∂((volume : Measure Plane).restrict V), ∃ k : ℤ, a x = k) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    InjOn (fun x : Plane => torusOrbitProjection G basis (x : Torus basis)) V →
    ∃ u : torusIntegerAreaDensities basis, ‖u.val‖ = ‖a‖ ∧
      ∀ f π ρ : LipschitzTest (TorusOrbit G basis),
        A.quotientMetricAreaAction u.val f π ρ = A.quotientPlanarDensityAction V a f π ρ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hInj
  let q := torusOrbitProjection G basis
  have hRInj : InjOn (fun x : Plane => (x : Torus basis)) V :=
    fun x hx y hy hxy => hInj hx hy (congrArg q hxy)
  obtain ⟨u, hAgree, hSupport, hNorm, hUInt⟩ :=
    exists_torusDensity_lift_planarSheet V hV hFinite hRInj a hInt
  refine ⟨⟨u, hUInt⟩, hNorm, fun f π ρ => ?_⟩
  exact torusDensityCurrentAction_eq_planar_of_supported_lift V hV hFinite hRInj a u hAgree hSupport
    (f.comp q A.lipschitzWith_orbitProjection) (π.comp q A.lipschitzWith_orbitProjection)
    (ρ.comp q A.lipschitzWith_orbitProjection)

/-- An injective quotient sheet has an exact torus lift of its boundary action. -/
theorem exists_projectedDensity_of_planarSheet
    (V : Set Plane) (a : Lp ℝ 1 ((volume : Measure Plane).restrict V))
    (hV : MeasurableSet V) (hFinite : (volume : Measure Plane) V ≠ ∞)
    (hInt : ∀ᵐ x ∂((volume : Measure Plane).restrict V), ∃ k : ℤ, a x = k) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    InjOn (fun x : Plane => torusOrbitProjection G basis (x : Torus basis)) V →
    ∃ u : torusIntegerAreaDensities basis, ‖u.val‖ = ‖a‖ ∧
      ∀ f π : LipschitzTest (TorusOrbit G basis),
        A.quotientMetricAreaAction u.val (LipschitzTest.const 1) f π =
          A.quotientPlanarDensityBoundary V a f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hInj
  obtain ⟨u, hNorm, hAction⟩ := A.exists_projectedDensity_action_of_planarSheet V a hV hFinite hInt hInj
  exact ⟨u, hNorm, fun f π => (hAction _ f π).trans (A.quotientPlanarDensityAction_const_one V a f π)⟩

/-- Flat costs with the area filling specified by an integer planar density
on a Borel sheet. Remainders and witnesses for doubling are projected
presentations, and the identity is imposed on relative quotient tests. -/
def relativePlanarMixedFlatCosts (T : TorusIntegerFlatPresentation basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Set ℝ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let p := fun x : Plane => torusOrbitProjection G basis (x : Torus basis)
  exact {c | ∃ (R : TorusIntegerRectifiableOne basis) (H : TorusIntegerFlatPresentation basis)
    (V : Set Plane) (a : Lp ℝ 1 ((volume : Measure Plane).restrict V)),
      MeasurableSet V ∧ (volume : Measure Plane) V ≠ ∞ ∧
      InjOn p V ∧ p '' V ⊆ A.regularOrbitLocus ∧
      (∀ᵐ x ∂((volume : Measure Plane).restrict V), ∃ k : ℤ, a x = k) ∧
      (∀ (f : {f : LipschitzTest (TorusOrbit G basis) // A.IsRelativeCoefficientTest f}) π,
        A.relativeProjectedMixedAction T f π -
          A.relativeProjectedMixedAction (2 • H) f π =
        (A.quotientRectifiableMetricOneCurrent R).action f.val π +
          A.quotientPlanarDensityBoundary V a f.val π) ∧
      c = R.toVectorMeasure.variation.real univ + ‖a‖}

/-- An admissible planar filling lifts to a projected filling at the same cost. -/
theorem relativePlanarMixedFlatCosts_subset_projected (T : TorusIntegerFlatPresentation basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativePlanarMixedFlatCosts T ⊆ A.relativeProjectedMixedFlatCosts T := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  rintro c ⟨R, H, V, a, hV, hFinite, hInj, _, hInt, hEq, rfl⟩
  obtain ⟨U, hNorm, hArea⟩ := A.exists_projectedDensity_of_planarSheet V a hV hFinite hInt hInj
  refine ⟨(R.toRectifiableMeasure, U), H, ?_, ?_⟩
  swap
  · change R.toVectorMeasure.variation.real univ + ‖a‖ =
      R.toVectorMeasure.variation.real univ + ‖U.val‖
    rw [hNorm]
  rw [map_sub]
  funext f π
  change A.relativeProjectedMixedAction T f π -
      A.relativeProjectedMixedAction (R.toRectifiableMeasure, U) f π =
    A.relativeProjectedMixedAction (2 • H) f π
  rw [A.relativeProjectedMixedAction_apply, hArea]
  linarith only [hEq f π]

/-- A projected filling admits a planar-sheet representative of no greater
cost, with the same relative Lipschitz test action. -/
theorem exists_planarMixedFlatCost_le_of_mem_projected
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T : TorusIntegerFlatPresentation basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ c ∈ A.relativeProjectedMixedFlatCosts T,
      ∃ d ∈ A.relativePlanarMixedFlatCosts T, d ≤ c := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  rintro _ ⟨P, H, hEq, rfl⟩
  obtain ⟨R, hR⟩ := P.1.property
  have hP : (R.toRectifiableMeasure, P.2) = P := Prod.ext (Subtype.ext hR) rfl
  obtain ⟨V, a, hV, hFinite, hInj, hRegular, hInt, hNorm, hArea⟩ :=
    A.exists_planarFilling_representation_of_projectedDensity hEffective P.2
  refine ⟨R.toVectorMeasure.variation.real univ + ‖a‖, ⟨R, H, V, a, hV, hFinite, hInj,
    hRegular.subset, hInt, ?_, rfl⟩, ?_⟩
  · intro f π
    have he := congrFun (congrFun hEq f) π
    rw [map_sub, ← hP] at he
    change A.relativeProjectedMixedAction T f π -
      A.relativeProjectedMixedAction (R.toRectifiableMeasure, P.2) f π =
        A.relativeProjectedMixedAction (2 • H) f π at he
    have h' : A.quotientMetricAreaAction P.2.val (LipschitzTest.const 1) f.val π =
        A.quotientPlanarDensityBoundary V a f.val π := by
      simpa only [quotientPlanarDensityBoundary, LipschitzTest.const, mul_one]
        using hArea (LipschitzTest.const 1) f.val π
    rw [A.relativeProjectedMixedAction_apply, h'] at he
    linarith only [he]
  · rw [hR]
    exact add_le_add_right hNorm _

/-- The independent planar filling formulation yields the same infimum of
flat costs as projected torus fillings on rectifiable relative classes. -/
theorem sInf_relativePlanarMixedFlatCosts_eq_formal_norm
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    sInf (A.relativePlanarMixedFlatCosts (R.toRectifiableMeasure, 0)) =
      ‖A.projectRelativePolyhedralOneCompletion R.modTwoClass‖ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let T : TorusIntegerFlatPresentation basis := (R.toRectifiableMeasure, 0)
  let P := A.relativePlanarMixedFlatCosts T
  let M := A.relativeProjectedMixedFlatCosts T
  have hMne : M.Nonempty := by
    refine ⟨_, T, 0, ?_, rfl⟩
    rw [sub_self, nsmul_zero]
  have hPne : P.Nonempty := by
    obtain ⟨c, hc⟩ := hMne
    obtain ⟨d, hd, _⟩ := A.exists_planarMixedFlatCost_le_of_mem_projected hEffective T c hc
    exact ⟨d, hd⟩
  have hLower : ∀ c ∈ M, ‖A.projectRelativePolyhedralOneCompletion R.modTwoClass‖ ≤ c := by
    intro c hc
    have he := A.norm_relativeProjectedMixedReduction_le_of_mem_mixedCosts T c
      (A.relativeProjectedMixedReduction_eq_zero_of_tests hEffective) hc
    simpa only [T, A.relativeProjectedMixedReduction_apply, map_zero, add_zero] using he
  have hPb : BddBelow P := ⟨_, fun c hc => hLower c (A.relativePlanarMixedFlatCosts_subset_projected T hc)⟩
  refine le_antisymm ?_ (le_csInf hPne fun c hc =>
    hLower c (A.relativePlanarMixedFlatCosts_subset_projected T hc))
  rw [← A.sInf_relativeProjectedMixedFlatCosts_eq_formal_norm hEffective R]
  apply le_csInf hMne
  intro c hc
  obtain ⟨d, hd, hdc⟩ := A.exists_planarMixedFlatCost_le_of_mem_projected hEffective T c hc
  exact (csInf_le hPb hd).trans hdc

/-- The planar-sheet cost computes the flat distance between projected
rectifiable relative classes. -/
theorem sInf_relativePlanarMixedFlatCosts_sub_eq_dist
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R S : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.relativeProjectedNormalFlatGroup hEffective
    sInf (A.relativePlanarMixedFlatCosts
      ((R.toRectifiableMeasure, 0) - (S.toRectifiableMeasure, 0))) =
      dist (A.relativeProjectedRectifiableMetricClass R) (A.relativeProjectedRectifiableMetricClass S) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.relativeProjectedNormalFlatGroup hEffective
  rw [← A.sInf_relativeProjectedMixedFlatCosts_sub_eq_dist hEffective R S]
  obtain ⟨D, hD⟩ := (R.toRectifiableMeasure - S.toRectifiableMeasure).property
  have hDiff : ((R.toRectifiableMeasure, 0) - (S.toRectifiableMeasure, 0) :
      TorusIntegerFlatPresentation basis) = (D.toRectifiableMeasure, 0) :=
    Prod.ext (Subtype.ext hD).symm (sub_self _)
  rw [hDiff, A.sInf_relativePlanarMixedFlatCosts_eq_formal_norm hEffective,
    A.sInf_relativeProjectedMixedFlatCosts_eq_formal_norm hEffective]

end MinMax.FlatTorus.AffineTorusAction
