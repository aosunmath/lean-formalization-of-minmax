import MinMax.FlatTorus.TorusDensityFlatCompactness
import MinMax.FlatTorus.TorusPolygonalReferenceChains
import MinMax.FlatTorus.TorusVectorMeasureCompactness

/-!
# Integer densities for weak limits of closed polyhedral chains

A uniformly mass-bounded weak limit of closed oriented polyhedral chains has a
lattice-valued total vector.  After the lattice label stabilizes, subtracting
its fixed polygonal reference turns every chain in a tail into the boundary of
an integer polyhedral density.  Compactness of normalized integer densities
then supplies a relative integer density for the weak limit.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology

variable {basis : LatticeBasis}

private theorem ae_integer_probabilityAreaDensity
    {v : Lp ℝ 1 (latticeProbability basis)}
    (hv : ∀ᵐ q ∂latticeProbability basis, ∃ m : ℤ, v q = m) :
    ∀ᵐ q ∂latticeArea basis, ∃ m : ℤ, probabilityAreaDensity v q = m := by
  rw [← ae_latticeArea_eq_probability] at hv
  filter_upwards [coeFn_probabilityAreaDensity v, hv] with q hq hInt
  exact hq.symm ▸ hInt

set_option maxHeartbeats 1400000 in
/-- A weak limit of uniformly mass-bounded closed oriented polyhedral torus
chains has lattice winding and is the boundary of an integer density relative
to that winding's canonical lattice reference. -/
theorem exists_hasTorusRelativeDensity_of_weak_closed_polyhedral
    (P : ℕ → torusPolyhedralOneChains basis)
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    {B : ℝ} (hMass : ∀ n, (P n).val.variation.real univ ≤ B)
    (hClosed : ∀ n, torusPolyhedralEndpoint basis (P n) = 0)
    (hWeak : ∀ ω : SmoothTorusOneForm basis,
      Tendsto (fun n => vectorMeasureOneFormEval (P n).val ω.val) atTop
        (𝓝 (vectorMeasureOneFormEval V ω.val))) :
    V univ ∈ lattice basis ∧ ∃ u, HasTorusRelativeDensity V u := by
  have hTotal : Tendsto (fun n => (P n).val univ) atTop (𝓝 (V univ)) :=
    tendsto_torusVectorMeasure_total_of_weak (fun ω hω => hWeak ⟨ω, hω⟩)
  have hLattice (n : ℕ) : (P n).val univ ∈ lattice basis := by
    obtain ⟨z, hz, -⟩ := exists_torusPolyhedralBoundary_sub_latticeReference (P n) (hClosed n)
    exact hz ▸ z.property
  have hLatticeClosed : IsClosed ((lattice basis).toAddSubgroup : Set Plane) :=
    (lattice basis).toAddSubgroup.isClosed_of_discreteTopology
  have hVLattice : V univ ∈ lattice basis :=
    hLatticeClosed.mem_of_tendsto hTotal (Eventually.of_forall hLattice)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_eq_of_tendsto_lattice hLattice hVLattice hTotal)
  let s (n : ℕ) := n + N
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_right h N
  have hLabel (n : ℕ) : (P (s n)).val univ = V univ :=
    hN (s n) (Nat.le_add_left _ _)
  let z : lattice basis := ⟨V univ, hVLattice⟩
  let R := torusPolyhedralLatticeReference basis z
  have hBoundary (n : ℕ) : P (s n) - R ∈ TorusPolyhedralBoundaries basis := by
    apply (mem_torusPolyhedralBoundaries_iff_endpoint_and_totalVector_eq_zero _).mpr
    constructor
    · rw [map_sub, hClosed, torusPolyhedralEndpoint_latticeReference, sub_zero]
    · change (P (s n)).val univ - R.val univ = 0
      rw [totalVector_torusPolyhedralLatticeReference, hLabel]
      change V univ - V univ = 0
      rw [sub_self]
  choose a ha using hBoundary
  let p (n : ℕ) := areaProbabilityDensity basis (a n).val
  let A := |signedLatticeArea basis|
  have hA : 0 < A := abs_pos.mpr (signedLatticeArea_ne_zero basis)
  have hInt (n : ℕ) : ∀ᵐ q ∂latticeProbability basis, ∃ m : ℤ, p n q = m := by
    filter_upwards [coeFn_areaProbabilityDensity (a n).val,
      (ae_integer_of_mem_torusPolyhedralDensities (a n).property).filter_mono
        (ae_latticeArea_eq_probability basis).ge] with q hq hm
    exact hq.symm ▸ hm
  have hTrace (n : ℕ) (ω : SmoothTorusOneForm basis) :
      densityBoundaryTrace basis (p n) ω =
        (vectorMeasureOneFormEval (P (s n)).val ω.val -
          vectorMeasureOneFormEval R.val ω.val) / A := by
    apply (eq_div_iff hA.ne').mpr
    rw [mul_comm, ← areaDensityBoundary_eq_normalized (a n).val ω,
      torusPolyhedralBoundary_apply (a n) ω, ha n]
    change vectorMeasureOneFormEval ((P (s n)).val - R.val) ω.val = _
    rw [vectorMeasureOneFormEval_sub]
  let M := B + R.val.variation.real univ
  have hB : 0 ≤ B := measureReal_nonneg.trans (hMass 0)
  have hM : 0 ≤ M / A := div_nonneg (add_nonneg hB measureReal_nonneg) hA.le
  have hVar (n : ℕ) : TorusVariationBound (p n) (M / A) := by
    apply torusVariationBound_of_densityBoundaryTrace hM
    intro ω
    rw [hTrace, norm_div, Real.norm_of_nonneg hA.le]
    apply (div_le_iff₀ hA).mpr
    have hEval (W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure W.variation] :
        ‖vectorMeasureOneFormEval W ω.val‖ ≤ ‖ω.val‖ * W.variation.real univ := by
      rw [Real.norm_eq_abs]
      exact abs_vectorMeasureOneFormEval_le W ω.val.continuous.measurable ω.val.norm_coe_le_norm
    calc
      _ ≤ ‖vectorMeasureOneFormEval (P (s n)).val ω.val‖ +
          ‖vectorMeasureOneFormEval R.val ω.val‖ := norm_sub_le _ _
      _ ≤ ‖ω.val‖ * B + ‖ω.val‖ * R.val.variation.real univ :=
        add_le_add
          ((hEval _).trans (mul_le_mul_of_nonneg_left (hMass (s n)) (norm_nonneg ω.val)))
          (hEval _)
      _ = _ := by
        rw [← mul_add, mul_right_comm (M / A), div_mul_cancel₀ _ hA.ne']
        exact mul_comm _ _
  let b (ω : SmoothTorusOneForm basis) :=
    (vectorMeasureOneFormEval V ω.val - vectorMeasureOneFormEval R.val ω.val) / A
  have hTraceWeak (ω : SmoothTorusOneForm basis) :
      Tendsto (fun n => densityBoundaryTrace basis (p n) ω) atTop (𝓝 (b ω)) := by
    simp_rw [hTrace]
    exact (((hWeak ω).comp hs.tendsto_atTop).sub_const _).div_const A
  obtain ⟨v, _, _, _, hv, hb, _, _, _, _⟩ :=
    exists_subseq_integralDensity_flatFillings_of_trace p b hM hVar hInt hTraceWeak
  let u := probabilityAreaDensity v
  have hu : HasTorusRelativeDensity V u := by
    refine ⟨ae_integer_probabilityAreaDensity hv, fun ω hω => ?_⟩
    let o : SmoothTorusOneForm basis := ⟨ω, hω⟩
    show areaDensityBoundary o.val o.property u = _
    rw [areaDensityBoundary_eq_normalized u o,
      areaProbabilityDensity_probabilityAreaDensity, hb]
    change A * ((vectorMeasureOneFormEval V ω - vectorMeasureOneFormEval R.val ω) / A) = _
    rw [eval_torusPolyhedralLatticeReference]
    change A * ((vectorMeasureOneFormEval V ω - latticeReferenceEval (V univ) ω) / A) = _
    rw [mul_comm A, div_mul_cancel₀ _ hA.ne']
  exact ⟨hVLattice, u, hu⟩

end MinMax.FlatTorus
