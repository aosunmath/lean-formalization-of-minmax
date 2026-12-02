import MinMax.FlatTorus.AffineQuotientSegmentTransfer
import MinMax.FlatTorus.QuotientBoundaryMeasure

/-! # Exact segment transfer in a regular quotient chart -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- In a sufficiently small chart around a regular point, transferring a
short segment multiplies its quotient Hausdorff length by the covering degree. -/
theorem exists_regularBall_segmentTransfer_mass (x : Torus basis)
    (hFree : ∀ g : G, A.smulHomeomorph g x = x → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ r > (0 : ℝ), ∀ P : ShortTorusSegment basis, P.carrier ⊆ ball x r →
      ∃ U : torusPolyhedralOneChains basis,
        torusPolyhedralOneChainModTwo basis U = A.orbitPolyhedralTransfer
          (torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩) ∧
        U.val.variation univ = (Nat.card G : ℝ≥0∞) *
          (μH[1] : Measure (TorusOrbit G basis)) (torusOrbitProjection G basis '' P.carrier) ∧
        ∀ V : torusPolyhedralOneChains basis,
          torusPolyhedralOneChainModTwo basis V = torusPolyhedralOneChainModTwo basis U →
          U.val.variation ≤ V.val.variation := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  obtain ⟨R, hR, hSep⟩ := exists_radius_of_orbit_separation G (Torus basis) x
  obtain ⟨ρ, hρ, hIso, _⟩ := A.exists_quotientBoundaryMeasure_apply_of_trivial_stabilizer
    (0 : VectorMeasure (Torus basis) Plane) (by simp) x hFree
  let r := min R ρ
  have hr : 0 < r := lt_min hR hρ
  refine ⟨r, hr, fun P hP => ?_⟩
  have hDis : Pairwise fun g k : G => Disjoint ((A.smulHomeomorph g) '' P.carrier) ((A.smulHomeomorph k) '' P.carrier) := by
    intro g k hgk
    apply disjoint_left.mpr
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    have hk : (k⁻¹ * g) • x ≠ x := fun h => hgk (inv_mul_eq_one.mp (hFree _ h)).symm
    have hS := hSep (k⁻¹ * g) hk
    have hEqual : dist ((k⁻¹ * g) • x) x = dist (g • x) (k • x) := by
      rw [mul_smul, ← (A.isometry_smul k⁻¹).dist_eq (g • x) (k • x), inv_smul_smul]
    rw [hEqual] at hS
    change k • v = g • u at he
    have h1 : dist (g • u) (g • x) < R := by
      rw [(A.isometry_smul g).dist_eq]
      exact (hP hu).trans_le (min_le_left _ _)
    have h2 : dist (g • u) (k • x) < R := by
      rw [← he, (A.isometry_smul k).dist_eq]
      exact (hP hv).trans_le (min_le_left _ _)
    have hTri := dist_triangle (g • x) (g • u) (k • x)
    rw [dist_comm (g • x) (g • u)] at hTri
    linarith
  have hPρ : P.carrier ⊆ ball x ρ := hP.trans (ball_subset_ball (min_le_right _ _))
  let S : Set (ball x ρ) := Subtype.val ⁻¹' P.carrier
  have hImg : Subtype.val '' S = P.carrier := by
    refine image_preimage_eq_inter_range.trans (inter_eq_self_of_subset_left ?_)
    intro y hy
    exact ⟨⟨y, hPρ hy⟩, rfl⟩
  have hVol : (μH[1] : Measure (TorusOrbit G basis)) (q '' P.carrier) =
      (μH[1] : Measure (Torus basis)) P.carrier := by
    rw [← hImg, image_image]
    refine (hIso.hausdorffMeasure_image (Or.inl zero_le_one) S).trans ?_
    exact (isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one) S).symm
  obtain ⟨U, hU, hMass, hLeast⟩ := A.exists_leastVariation_orbitPolyhedralTransfer_shortSegment P hDis
  refine ⟨U, hU, ?_, hLeast⟩
  change _ = (Nat.card G : ℝ≥0∞) * (μH[1] : Measure (TorusOrbit G basis)) (q '' P.carrier)
  rw [hVol]
  exact hMass

end MinMax.FlatTorus.AffineTorusAction
