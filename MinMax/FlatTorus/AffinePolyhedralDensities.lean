import MinMax.FlatTorus.AffineDensityRepresentatives
import MinMax.FlatTorus.TorusPolyhedralParityApproximation

/-! # Affine transport preserves projected polyhedral densities -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The pullback test on a segment evaluates the same line integral as
the original test on the lifted affine image segment. -/
theorem torusSegmentEval_pullbackOneForm (g : G) (t : Plane) (ht : (t : Torus basis) = A.translation g)
    (a b : Plane) (ω : ContinuousOneForm basis) :
    torusSegmentEval a b (A.pullbackOneForm g ω) =
      torusSegmentEval (A.linear g a + t) (A.linear g b + t) ω := by
  unfold torusSegmentEval planeSegmentEval
  apply intervalIntegral.integral_congr
  intro r _
  let L := A.linear g
  change ω (A.smulHomeomorph g ((a + r • (b - a) : Plane) : Torus basis)) (L (b - a)) =
    ω ((((L a + t) + r • ((L b + t) - (L a + t))) : Plane) : Torus basis) ((L b + t) - (L a + t))
  have hVector : (L b + t) - (L a + t) = L (b - a) := by rw [map_sub]; abel
  have hPoint : L (a + r • (b - a)) + t = (L a + t) + r • L (b - a) := by
    rw [map_add, map_smul]
    abel
  rw [A.smul_homeomorph_lift g t ht, hVector, hPoint]

private theorem transportDensity_triangle_mem_polyhedral (g : G) (a b c : Plane) :
    A.transportDensity g 1 (torusTriangleDensity basis a b c) ∈ torusPolyhedralDensities basis := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  let L := A.linear g
  let δ := LinearMap.det L.toLinearMap
  let u := torusTriangleDensity basis a b c
  let v := torusTriangleDensity basis (L a + t) (L b + t) (L c + t)
  have hV : v ∈ torusPolyhedralDensities basis := torusTriangleDensity_mem_polyhedral _ _ _
  have hScaled : δ • v ∈ torusPolyhedralDensities basis := by
    rcases det_isometry_eq_one_or_neg_one L with h | h
    · simpa only [show δ = 1 from h, one_smul] using hV
    · simpa only [show δ = -1 from h, neg_smul, one_smul] using neg_mem hV
  have hInt : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, A.transportDensity g 1 u q = k := by
    have hm := A.measurePreserving_flatArea_torusMulAction g⁻¹
    have hIntU := ae_integer_torusTriangleDensity (basis := basis) a b c
    filter_upwards [A.ae_transportDensity g 1 u, hm.quasiMeasurePreserving.ae hIntU] with q hq hq'
    obtain ⟨k, hk⟩ := hq'
    exact ⟨k, by rw [hq, one_mul]; exact hk⟩
  obtain ⟨k, hk, _⟩ := exists_integerConstant_of_same_areaDensityBoundary hInt
    (ae_integer_of_mem_torusPolyhedralDensities hScaled) (fun ω => by
      rw [A.transportDensity_boundary, one_mul, map_smul, smul_eq_mul]
      change δ * areaDensityBoundary (A.pullbackOneForm g ω.val) (A.contDiff_pullbackOneForm g ω) u =
        δ * areaDensityBoundary ω.val ω.property v
      rw [show u = _ from rfl, show v = _ from rfl, areaDensityBoundary_torusTriangleDensity,
        areaDensityBoundary_torusTriangleDensity, A.torusSegmentEval_pullbackOneForm g t ht,
        A.torusSegmentEval_pullbackOneForm g t ht, A.torusSegmentEval_pullbackOneForm g t ht])
  have hEq : A.transportDensity g 1 u = Lp.const 1 (latticeArea basis) (k : ℝ) + δ • v :=
    sub_eq_iff_eq_add.mp hk
  change A.transportDensity g 1 u ∈ torusPolyhedralDensities basis
  rw [hEq]
  exact add_mem (torusPolyhedralDensities_const_int k) hScaled

/-- Affine transport of a projected polyhedral density is again a
projected polyhedral density. -/
theorem transportDensity_one_mem_polyhedral (g : G)
    {u : Lp ℝ 1 (latticeArea basis)} (hu : u ∈ torusPolyhedralDensities basis) :
    A.transportDensity g 1 u ∈ torusPolyhedralDensities basis := by
  let μ := latticeArea basis
  let T : Lp ℝ 1 μ →ₗ[ℝ] Lp ℝ 1 μ :=
    Lp.compMeasurePreservingₗ ℝ (A.smulHomeomorph g⁻¹) (A.measurePreserving_flatArea_torusMulAction g⁻¹)
  have hT (v : Lp ℝ 1 μ) : T v = A.transportDensity g 1 v := by
    rw [transportDensity, one_smul]
    rfl
  rw [← hT]
  apply AddSubgroup.closure_induction (p := fun v _ => T v ∈ torusPolyhedralDensities basis) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨⟨a, b, c⟩, rfl⟩
    rw [hT]
    exact A.transportDensity_triangle_mem_polyhedral g a b c
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a _ ha
    rw [map_neg]
    exact neg_mem ha

end MinMax.FlatTorus.AffineTorusAction
