import MinMax.FlatTorus.TorusArcParityCompatibility
import MinMax.FlatTorus.TorusAmbientArcMass
import MinMax.FlatTorus.TorusAmbientMassAlgebra

/-! # The ambient flat sum of a summable torus loop family -/

namespace MinMax.FlatTorus.SupportedLoopFamily

open Filter MeasureTheory Metric Set Topology UniformSpace

variable {basis : LatticeBasis} {H : Set (Torus basis)} (D : SupportedLoopFamily H)

/-- A component loop, viewed as a finite oriented arc chain. -/
noncomputable def loopArcChain (j : D.Index) : torusArcGeneratedOneChains basis :=
  ⟨D.loopMeasure j, .arc (D.initialLift j) (D.initialLift_coe j) (D.lipschitz j) (D.simple j) (subset_univ _)⟩

@[simp] theorem endpoint_loopArcChain (j : D.Index) : torusArcGeneratedEndpoint basis (D.loopArcChain j) = 0 := by
  unfold loopArcChain loopMeasure
  rw [torusArcGeneratedEndpoint_arc (D.initialLift j) (D.loop j) (D.initialLift_coe j) (D.lipschitz j), sub_self]

/-- The ambient flat cycle obtained by summing the component loop classes. -/
noncomputable def ambientLoopSum : TorusAmbientFlatChains basis :=
  letI := torusAmbientPolyhedralFlatGroup basis
  ∑' j, torusArcGeneratedInAmbientCompletion basis (D.loopArcChain j)

/-- A summable loop family converges absolutely in the ambient flat norm,
and the relaxed mass of the sum is bounded by the total loop length. -/
theorem summable_ambientLoopClasses : letI := torusAmbientPolyhedralFlatGroup basis
    Summable (fun j => ‖torusArcGeneratedInAmbientCompletion basis (D.loopArcChain j)‖) ∧
    Summable (fun j => torusArcGeneratedInAmbientCompletion basis (D.loopArcChain j)) ∧
    HasTorusAmbientMassBound D.ambientLoopSum D.totalLength := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  exact hasTorusAmbientMassBound_tsum (fun j => torusArcGeneratedInAmbientCompletion basis (D.loopArcChain j))
    D.length (fun j => hasTorusAmbientMassBound_torusArcGeneratedInAmbientCompletion_arc
      (D.initialLift j) (D.loop j) (D.initialLift_coe j) (D.lipschitz j) (D.loopArcChain j).property)
    D.length_nonneg D.summableLength

theorem ambientEndpoint_ambientLoopSum_eq_zero : torusAmbientEndpoint basis D.ambientLoopSum = 0 := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let E := torusAmbientEndpoint basis
  let Z (j : D.Index) := torusArcGeneratedInAmbientCompletion basis (D.loopArcChain j)
  have hZ (j : D.Index) : E (Z j) = 0 := by
    apply torusAmbientEndpoint_eq_zero_of_even_arc_endpoint
    rw [endpoint_loopArcChain, Finsupp.mapRange_zero]
  have hSum : Tendsto (fun s : Finset D.Index => ∑ j ∈ s, Z j) atTop (𝓝 D.ambientLoopSum) :=
    D.summable_ambientLoopClasses.2.1.hasSum
  have hT : Tendsto (fun s : Finset D.Index => E (∑ j ∈ s, Z j)) atTop (𝓝 (E D.ambientLoopSum)) :=
    E.continuous.continuousAt.tendsto.comp hSum
  have hZero (s : Finset D.Index) : E (∑ j ∈ s, Z j) = 0 := by
    simp only [map_sum, hZ, Finset.sum_const_zero]
  have hC : Tendsto (fun s : Finset D.Index => E (∑ j ∈ s, Z j)) atTop (𝓝 0) := by
    simp_rw [hZero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hT hC

/-- The ambient sum of a summable even-winding loop representation agrees
with the completion image of its analytic indicator parity. -/
theorem ambientLoopSum_eq_indicatorBoundary_of_parity
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hD : D.Represents U) (z : lattice basis) (hz : U univ = (z : Plane) + (z : Plane))
    (c : IndicatorFilling.ComplementQuotient (latticeArea basis)) (hc : HasTorusDensityParity U c) :
    D.ambientLoopSum = torusIndicatorBoundaryInAmbientCompletion basis c := by
  classical
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusIndicatorFlatMetric (basis := basis)
  let Z (j : D.Index) := torusArcGeneratedInAmbientCompletion basis (D.loopArcChain j)
  let J := torusIndicatorBoundaryInAmbientCompletion basis
  have hSum : Tendsto (fun s : Finset D.Index => ∑ j ∈ s, Z j) atTop (𝓝 D.ambientLoopSum) :=
    D.summable_ambientLoopClasses.2.1.hasSum
  have hLength : Tendsto (fun s : Finset D.Index => ∑ j ∈ s, D.length j) atTop (𝓝 D.totalLength) :=
    D.summableLength.hasSum
  have hTailLimit : Tendsto (fun s : Finset D.Index => (D.totalLength - ∑ j ∈ s, D.length j)^2 / (4 * Real.pi))
      atTop (𝓝 0) := by
    have hTail : Tendsto (fun s : Finset D.Index => D.totalLength - ∑ j ∈ s, D.length j) atTop (𝓝 0) :=
      sub_self D.totalLength ▸ tendsto_const_nhds.sub hLength
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_div] using (hTail.pow 2).div_const (4 * Real.pi)
  obtain ⟨u, hu, hC⟩ := hc
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  let s₀ := D.finite_nonzeroLoopWinding.toFinset
  have hNear := (Metric.tendsto_nhds.mp hSum) (ε / 2) (half_pos hε)
  have hSmall := hTailLimit.eventually_lt_const (half_pos hε)
  obtain ⟨s, hs, hNearS, hSmallS⟩ := ((eventually_ge_atTop s₀).and (hNear.and hSmall)).exists
  have hWind (j : D.Index) (hj : D.loopMeasure j univ ≠ 0) : j ∈ s :=
    hs (D.finite_nonzeroLoopWinding.mem_toFinset.mpr hj)
  obtain ⟨d, hd, hNorm, hTrace⟩ := D.exists_tail_integerDensity hD s hWind
  let V := ∑ j ∈ s, D.loopArcChain j
  have hVSum : V.val = ∑ j ∈ s, D.loopMeasure j := by
    change (torusArcGeneratedOneChains basis).subtype (∑ j ∈ s, D.loopArcChain j) = _
    rw [map_sum]
    rfl
  have hVEnd : torusArcGeneratedEndpoint basis V = 0 := by simp [V]
  have hVec : V.val univ = U univ := by
    let T : VectorMeasure (Torus basis) Plane →+ Plane := ⟨⟨fun W => W univ, rfl⟩, fun _ _ => rfl⟩
    change T V.val = _
    rw [hVSum, map_sum]
    change (∑ j ∈ s, D.loopMeasure j univ) = U univ
    exact (hasSum_sum_of_ne_finset_zero (fun j hj => by
      by_contra hn
      exact hj (hWind j hn))).unique (hD univ MeasurableSet.univ)
  have hRel : HasTorusRelativeDensity V.val (u - d) := by
    refine ⟨ae_integerDensity_sub hu.1 hd, fun ω hω => ?_⟩
    let _ := V.property.isFiniteMeasure_variation
    rw [map_sub, hu.2 ω hω, hTrace ω hω, hVec]
    rw [← hVSum, vectorMeasureOneFormEval_sub U V.val ω]
    ring
  let g := densityParityFilling (u - d) hRel.1
  let g₀ := densityParityFilling u hu.1
  let c' := IndicatorFilling.project (latticeArea basis) g
  have hJ : torusArcGeneratedInAmbientCompletion basis V = J c' :=
    torusArcGeneratedInAmbientCompletion_eq_indicatorBoundary_of_parity V hVEnd z (hVec.trans hz) c' ⟨u - d, hRel, rfl⟩
  have hJD : dist (J c') (J c) ≤ ‖d‖ := by
    rw [← hC]
    unfold J
    rw [isometry_torusIndicatorBoundaryInAmbientCompletion.dist_eq]
    change torusFillingFlatCost g g₀ ≤ ‖d‖
    apply ((torusFillingFlatCost_comparison g g₀).1.trans (min_le_left _ _)).trans
    change ‖densityParity (u - d) - densityParity u‖ ≤ ‖d‖
    have h := (lipschitzWith_densityParity (μ := latticeArea basis)).dist_le_mul (u - d) u
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, show u - d - u = -d by abel, norm_neg] at h
    exact h
  have hSub : (∑ j ∈ s, Z j) = J c' := by
    change (∑ j ∈ s, torusArcGeneratedInAmbientCompletion basis (D.loopArcChain j)) = _
    rw [← map_sum]
    exact hJ
  have hP : dist D.ambientLoopSum (J c') < ε / 2 := by
    rw [← hSub, dist_comm]
    exact hNearS
  change dist D.ambientLoopSum (J c) ≤ 0 + ε
  have hQ : dist (J c') (J c) < ε / 2 := hJD.trans_lt (hNorm.trans_lt hSmallS)
  exact (dist_triangle _ (J c') _).trans (by linarith)

end MinMax.FlatTorus.SupportedLoopFamily
