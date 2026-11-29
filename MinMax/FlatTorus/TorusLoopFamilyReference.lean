import MinMax.FlatTorus.PlanarLiftedLoopFamilies
import MinMax.FlatTorus.TorusLatticeReference

/-!
# Integer fillings of loop families relative to the lattice reference

The per-loop relative fillings are summable when the loop lengths are
summable. The linear reference of the sum depends only on its total vector.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

variable {basis : LatticeBasis}

set_option maxHeartbeats 650000 in
/-- A countable represented cycle minus the reference determined by its
total vector has an integer filling, with no inessentiality hypothesis. -/
theorem exists_integralDensity_loopFamily_sub_latticeReference {H : Set (Torus basis)}
    {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane} (hD : D.Represents U) :
    ∃ u : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) ∧
      ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
        areaDensityBoundary ω hω u = vectorMeasureOneFormEval U ω - latticeReferenceEval (U univ) ω := by
  obtain ⟨C, _, hC⟩ := exists_uniform_integralDensity_torusLoop_sub_latticeReference basis
  obtain ⟨sec, _, hSec, hSecProj⟩ := exists_measurable_fundamentalDomain_section basis
  let x (j : D.Index) := sec (D.base j)
  have hx (j : D.Index) : (x j : Torus basis) = D.base j := hSecProj _
  have hxNorm (j : D.Index) : ‖x j‖ ≤ latticeFundamentalRadius basis := by
    have h := ZSpan.norm_fract_le basis (x j)
    rwa [ZSpan.fract_eq_self.mpr (hSec (D.base j))] at h
  choose v hInt hMass hBoundary using fun j => hC (x j) (D.loop j) (hx j) (D.lipschitz j)
  have hSummable : Summable (fun j => ‖v j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (hMass j).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hxNorm j) (D.length_nonneg j))))
      ((D.summable_sq_length.mul_left C).add (D.summableLength.mul_left (latticeFundamentalRadius basis)))
  have hV : HasSum v (∑' j, v j) := (Summable.of_norm hSummable).hasSum
  refine ⟨∑' j, v j, ae_integer_of_hasSum_L1 hInt hV, ?_⟩
  intro ω hω
  have hTerm (j : D.Index) : areaDensityBoundary ω hω (v j) = vectorMeasureOneFormEval (D.loopMeasure j) ω -
      latticeReferenceEval (D.loopMeasure j univ) ω := by
    have he : torusPathVectorMeasure (x j) (D.loop j) (hx j) = D.loopMeasure j :=
      torusPathVectorMeasure_eq_of_same_source (x j) (D.initialLift j) (D.loop j) (hx j) (D.initialLift_coe j)
    simpa only [he] using hBoundary j ω hω
  have hVar : Summable fun j => (D.loopMeasure j).variation.real univ := by
    simpa only [Measure.real_def, D.variation_loopMeasure_univ] using D.summableLength
  have hSum := hasSum_vectorMeasureOneFormEval D.loopMeasure U D.variation_loopMeasure_lt_top hVar hD
    ω.continuous.measurable ω.norm_coe_le_norm
  let φ : Plane →L[ℝ] ℝ :=
    ⟨{ toFun := fun z => latticeReferenceEval z ω
       map_add' := fun z w => latticeReferenceEval_add z w ω
       map_smul' := fun r z => by
         simp only [latticeReferenceEval, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
         ring }, continuous_latticeReferenceEval ω⟩
  have hRef : HasSum (fun j => latticeReferenceEval (D.loopMeasure j univ) ω) (latticeReferenceEval (U univ) ω) :=
    (hD univ MeasurableSet.univ).mapL φ
  exact (hV.mapL (areaDensityBoundary ω hω)).unique (by simpa only [hTerm] using hSum.sub hRef)

end MinMax.FlatTorus
