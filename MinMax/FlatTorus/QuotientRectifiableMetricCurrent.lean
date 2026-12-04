import MinMax.FlatTorus.TorusRectifiableMetricCurrent
import MinMax.FlatTorus.QuotientRelativeCurrentEndpoints

/-! # Intrinsic metric actions and endpoints of projected rectifiable currents -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Topology
open MinMax.MetricCurrent
open scoped ContDiff

variable {basis : LatticeBasis}

/-- The metric boundary of a rectifiable torus current with finite signed
boundary acts on every Lipschitz test by the same integer atomic sum. -/
theorem TorusIntegerRectifiableOne.metricOneCurrent_boundary
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d)
    (π : LipschitzTest (Torus basis)) :
    R.metricOneCurrent.action (LipschitzTest.const 1) π = endpointEval π d := by
  obtain ⟨g, K, hSmooth, hBound, ε, _, hε, hNear⟩ :=
    exists_smoothTorusLipschitzTest_approximation π
  have hPoint (q : Torus basis) : Tendsto (fun n => g n q) atTop (𝓝 (π q)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => hNear n q) hε)
  have hAction := R.metricOneCurrent.coordinate_continuous (LipschitzTest.const 1)
    g π K hBound hPoint
  have hAtoms : Tendsto (fun n => endpointEval (g n) d) atTop (𝓝 (endpointEval π d)) := by
    change Tendsto (fun n => ∑ q ∈ d.support, d q • g n q) atTop
      (𝓝 (∑ q ∈ d.support, d q • π q))
    exact tendsto_finsetSum _ (fun q _ => (hPoint q).const_smul (d q))
  have hEqual (n : ℕ) : R.metricOneCurrent.action (LipschitzTest.const 1) (g n) =
      endpointEval (g n) d := by
    rw [R.metricOneCurrent_represents _ _ ((hSmooth n).of_le (by simp))]
    let ψ : C(Torus basis, ℝ) := ⟨g n, (g n).lipschitzWith.continuous⟩
    have hψ : ψ ∈ differentiableTestAlgebra basis := by
      change ContDiff ℝ 1 (fun p : Plane => ψ (p : Torus basis))
      exact (hSmooth n).of_le (by simp)
    have hForm : (smoothBoundaryOneForm
        ⟨LipschitzTest.const 1, (LipschitzTest.const 1 : LipschitzTest (Torus basis)).lipschitzWith.continuous⟩
        ψ ((hSmooth n).of_le (by simp)) : Torus basis → Plane →L[ℝ] ℝ) = testDerivative ψ := by
      funext q
      exact one_smul ℝ _
    rw [hForm]
    exact hR ψ hψ
  exact tendsto_nhds_unique hAction ((funext hEqual) ▸ hAtoms)

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

/-- Push a rectifiable torus current forward to the intrinsic finite affine
quotient. Its controlling measure is the pushforward of the torus variation. -/
noncomputable def quotientRectifiableMetricOneCurrent (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    MetricOneCurrent (TorusOrbit G basis) :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  R.metricOneCurrent.pushforward (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection

@[simp] theorem quotientRectifiableMetricOneCurrent_control (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ((A.quotientRectifiableMetricOneCurrent R).control : Measure (TorusOrbit G basis)) =
      R.toVectorMeasure.variation.map (torusOrbitProjection G basis) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  change ((1 • R.metricOneCurrent.control.map (torusOrbitProjection G basis) :
    FiniteMeasure (TorusOrbit G basis)) : Measure (TorusOrbit G basis)) = _
  rw [one_smul, FiniteMeasure.toMeasure_map, R.metricOneCurrent_control]

/-- For every Lipschitz quotient test, the boundary of the intrinsic
pushforward is the pushforward of the finite signed atomic boundary. -/
theorem quotientRectifiableMetricOneCurrent_boundary (R : TorusIntegerRectifiableOne basis)
    (d : Torus basis →₀ ℤ) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ π : LipschitzTest (TorusOrbit G basis),
      (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π =
        MinMax.flatCurrentAtomEval π (d.mapDomain (torusOrbitProjection G basis)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro π
  let q := torusOrbitProjection G basis
  let ρ := π.comp q A.lipschitzWith_orbitProjection
  change R.metricOneCurrent.action ((LipschitzTest.const 1).comp q A.lipschitzWith_orbitProjection) ρ = _
  have hone : (LipschitzTest.const 1).comp q A.lipschitzWith_orbitProjection = LipschitzTest.const 1 := by
    simp only [LipschitzTest.comp, LipschitzTest.const, zero_mul, Function.comp_def]
  rw [hone, R.metricOneCurrent_boundary d hR]
  have h : endpointEval ρ = (MinMax.flatCurrentAtomEval π).comp (Finsupp.mapDomain.addMonoidHom q) := by
    apply Finsupp.addHom_ext
    intro x n
    rw [endpointEval_single, AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single]
    rw [MinMax.flatCurrentAtomEval, Finsupp.liftAddHom_apply_single]
    rfl
  exact DFunLike.congr_fun h d

/-- The completed relative endpoint vanishes exactly when the intrinsic
boundary of the pushed rectifiable representative is even on mirror-zero tests. -/
theorem relativeEndpointCompletion_project_eq_zero_iff_metricBoundary
    [Fintype G]
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion R.modTwoClass) = 0 ↔
      ∃ e : TorusOrbit G basis →₀ ℤ, ∀ π : LipschitzTest (TorusOrbit G basis),
        π.lipschitzConstant = 1 → (∀ q ∈ A.quotientMirrorLocus, π q = 0) →
        (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π =
          MinMax.flatCurrentAtomEval π (2 • e) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  have hClass := A.relativeEndpointCompletion_project_eq_zero_iff_current_tests R d hR
  dsimp only at hClass
  rw [hClass]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun π hπ hMirror => ?_⟩
    rw [A.quotientRectifiableMetricOneCurrent_boundary R d hR]
    exact he π (hπ ▸ π.lipschitzWith) hMirror
  · rintro ⟨e, he⟩
    refine ⟨e, fun f hf hMirror => ?_⟩
    let π : LipschitzTest (TorusOrbit G basis) := ⟨f, 1, hf⟩
    simpa only [A.quotientRectifiableMetricOneCurrent_boundary R d hR] using he π rfl hMirror

end AffineTorusAction

end MinMax.FlatTorus
