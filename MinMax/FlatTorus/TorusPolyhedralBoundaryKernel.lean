import MinMax.FlatTorus.TorusPolyhedralBoundaryMap
import MinMax.FlatTorus.TorusIndicatorPerimeter
import MinMax.FlatTorus.TorusPolyhedralParityApproximation

/-! # The kernel of the projected polyhedral boundary map -/

namespace MinMax.FlatTorus

open MeasureTheory

variable {basis : LatticeBasis}

private theorem exists_finite_integer_combination {ι M : Type*} [AddCommGroup M]
    (f : ι → M) {u : M} (hu : u ∈ AddSubgroup.closure (Set.range f)) :
    ∃ c : ι →₀ ℤ, u = c.sum fun i n => n • f i := by
  have hSpan : u ∈ Submodule.span ℤ (Set.range f) := by
    change u ∈ (Submodule.span ℤ (Set.range f)).toAddSubgroup
    rwa [Submodule.span_int_eq_addSubgroupClosure]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hSpan
  exact ⟨c, hc.symm⟩

/-- A projected one-chain has a finite list of signed integer segment coefficients. -/
theorem exists_integer_segment_combination (U : torusPolyhedralOneChains basis) :
    ∃ c : (Plane × Plane) →₀ ℤ,
      U.val = c.sum fun v n => n • torusSegmentVectorMeasure basis v.1 v.2 :=
  exists_finite_integer_combination _ U.property

/-- A projected two-chain has a finite list of signed integer triangle coefficients. -/
theorem exists_integer_triangle_combination (u : torusPolyhedralDensities basis) :
    ∃ c : (Plane × Plane × Plane) →₀ ℤ,
      u.val = c.sum fun t n => n • torusTriangleDensity basis t.1 t.2.1 t.2.2 :=
  exists_finite_integer_combination _ u.property

/-- A polyhedral density has vanishing boundary exactly when it is an
integer multiple of the fundamental torus density. -/
theorem torusPolyhedralBoundary_eq_zero_iff (u : torusPolyhedralDensities basis) :
    torusPolyhedralBoundary basis u = 0 ↔
      ∃ k : ℤ, u.val = Lp.const 1 (latticeArea basis) (k : ℝ) := by
  constructor
  · intro hu
    have hZero (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
        (∫ q, (u.val q - (0 : ℝ)) * exteriorDerivativeCoefficient ω q ∂latticeArea basis) = 0 := by
      simp only [sub_zero, ← areaDensityBoundary_apply ω hω]
      rw [torusPolyhedralBoundary_apply u ⟨ω, hω⟩, hu]
      exact vectorMeasureOneFormEval_zero _
    obtain ⟨k, hAE, _⟩ := exists_int_of_same_distributional_boundary (L1.integrable_coeFn u.val)
      (integrable_zero _ _ _) (ae_integer_of_mem_torusPolyhedralDensities u.property)
      (Filter.Eventually.of_forall fun _ => ⟨0, by simp⟩) hZero
    refine ⟨k, Lp.ext ?_⟩
    filter_upwards [hAE, Lp.coeFn_const (p := 1) (μ := latticeArea basis) (k : ℝ)] with q hq hc
    change u.val q - (0 : ℝ) = (k : ℝ) at hq
    rw [sub_zero] at hq
    exact hq.trans (hc.trans rfl).symm
  · rintro ⟨k, hk⟩
    let h := existsUnique_torusPolyhedralBoundary u
    apply h.unique (torusPolyhedralBoundary_apply u)
    intro ω
    rw [hk, areaDensityBoundary_const]
    exact (vectorMeasureOneFormEval_zero _).symm

/-- Two projected polyhedral densities fill the same oriented chain
precisely when they differ by a whole number of fundamental torus densities. -/
theorem torusPolyhedralBoundary_eq_iff (u v : torusPolyhedralDensities basis) :
    torusPolyhedralBoundary basis u = torusPolyhedralBoundary basis v ↔
      ∃ k : ℤ, u.val - v.val = Lp.const 1 (latticeArea basis) (k : ℝ) := by
  rw [← sub_eq_zero, ← map_sub]
  exact torusPolyhedralBoundary_eq_zero_iff (u - v)

/-- A difference of two oriented polyhedral boundaries that is twice
another polyhedral boundary gives equal mod-two filling classes. -/
theorem torusPolyhedralParity_eq_of_even_polyhedral_boundary
    (u v w : torusPolyhedralDensities basis)
    (h : torusPolyhedralBoundary basis u - torusPolyhedralBoundary basis v =
      torusPolyhedralBoundary basis w + torusPolyhedralBoundary basis w) :
    torusPolyhedralParity u = torusPolyhedralParity v := by
  apply (densityParityFilling_project_eq_iff_even_areaDensityBoundary _ _ _ _).mpr
  refine ⟨w.val, ae_integer_of_mem_torusPolyhedralDensities w.property, fun ω hω => ?_⟩
  let U := torusPolyhedralBoundary basis u
  let V := torusPolyhedralBoundary basis v
  let W := torusPolyhedralBoundary basis w
  have he : U.val - V.val = W.val + W.val :=
    congrArg (fun Z : torusPolyhedralOneChains basis => Z.val) h
  rw [torusPolyhedralBoundary_apply u ⟨ω, hω⟩, torusPolyhedralBoundary_apply v ⟨ω, hω⟩,
    torusPolyhedralBoundary_apply w ⟨ω, hω⟩]
  change vectorMeasureOneFormEval U.val ω - vectorMeasureOneFormEval V.val ω =
    2 * vectorMeasureOneFormEval W.val ω
  rw [← vectorMeasureOneFormEval_sub, he,
    vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm, two_mul]

end MinMax.FlatTorus
