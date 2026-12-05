import MinMax.FlatTorus.PlanarTopDegreeCurrent
import MinMax.FlatTorus.QuotientIntrinsicMixedFlatCosts
import MinMax.FlatTorus.QuotientIntrinsicPlanarFilling

/-! # Assembling the area action of disjoint regular quotient charts -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Regular disjoint planar chart representatives of an intrinsic area
action assemble to a single planar integer filling of no greater mass. -/
theorem exists_regularPlanarFilling_of_chart_actions {ι : Type*} [Countable ι]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let p (z : Plane) := torusOrbitProjection G basis (z : Torus basis)
    ∀ (T : MetricTwoCurrent (TorusOrbit G basis)) (U : ι → PlanarIntegerSheetFilling),
      (∀ i, A.IsRegularPlanarFilling (U i)) → Pairwise (Disjoint on fun i => p '' (U i).sheet) →
      (∑' i, ‖(U i).density‖ₑ) ≤ (T.control : Measure (TorusOrbit G basis)) univ →
      (∀ f π ρ : LipschitzTest (TorusOrbit G basis),
        HasSum (fun i => ∫ x, (U i).density x * f (p x) *
          planeWedge (fderiv ℝ (π.toFun ∘ p) x) (fderiv ℝ (ρ.toFun ∘ p) x)
            ∂(volume.restrict (U i).sheet)) (T.action f π ρ)) →
      ∃ W : PlanarIntegerSheetFilling, A.IsRegularPlanarFilling W ∧
        ‖W.density‖ ≤ (T.control : Measure (TorusOrbit G basis)).real univ ∧
        ∀ f π : LipschitzTest (TorusOrbit G basis),
          T.action (LipschitzTest.const 1) f π = A.quotientPlanarDensityBoundary W.sheet W.density f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro p T U hSheet hDis hMass hAction
  obtain ⟨u, hU, hActions⟩ := A.exists_quotientMetricAreaAction_of_disjoint_planar_densities
    (fun i => (U i).sheet) (fun i => (U i).measurable_sheet) (fun i => (U i).finite_area)
    (fun i => (U i).density) (fun i => (U i).integer_density) (hMass.trans_lt (measure_lt_top _ _))
    (fun i => (hSheet i).1) hDis
  obtain ⟨V, a, hV, hVFin, hVInj, hVReg, hVA, hNorm, hAct⟩ :=
    A.exists_planarFilling_representation_of_projectedDensity hEffective u
  refine ⟨⟨V, hV, hVFin, a, hVA⟩, ⟨hVInj, hVReg.subset⟩, ?_, ?_⟩
  · exact hNorm.trans (by
      simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), measureReal_def] using
        ENNReal.toReal_mono (measure_ne_top _ _) (hU.trans_le hMass))
  · intro f π
    have hEval := (hAction (LipschitzTest.const 1) f π).unique (hActions (LipschitzTest.const 1) f π)
    rw [hEval]
    simpa only [quotientPlanarDensityBoundary, LipschitzTest.const, mul_one] using hAct (LipschitzTest.const 1) f π

end MinMax.FlatTorus.AffineTorusAction
