import MinMax.FlatTorus.QuotientGeodesicSegments
import MinMax.FlatTorus.QuotientRelativeMirrorInvolutions
import MinMax.FlatTorus.QuotientRelativePolyhedralConing

/-! # Local cone fillings of relative polyhedral cycles -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- In a small ball about a plane lift of any quotient point, radial
segments descend modulo the affine lift relations and the mirror relations. -/
theorem exists_relativeRadialEndpointHom_on_plane_ball
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (o : Plane) :
    letI := A.torusMulAction
    ∃ r : ℝ, 0 < r ∧ ∃ R : A.QuotientInteriorOrbit → A.RelativePolyhedralOneChains,
      ∀ p ∈ ball o r,
        A.relativePolyhedralSegment o p = A.relativeRadialEndpointHom R
          (A.relativeEndpointPoint (torusOrbitProjection G basis (p : Torus basis))) := by
  classical
  let _ := A.torusMulAction
  let q := torusOrbitProjection G basis
  let x := (o : Torus basis)
  obtain ⟨s, hs, hSep⟩ := exists_radius_of_orbit_separation G (Torus basis) x
  obtain ⟨δ, hδ, hIso⟩ := exists_torusProjection_edist_eq_of_lt basis
  obtain ⟨w, hw, hSys⟩ := exists_latticeSystole_eq basis
  let σ : ℝ := ‖(w : Plane)‖
  have hσ : 0 < σ := norm_pos_iff.mpr (fun h => hw (Subtype.ext h))
  let r := min s (min (δ / 2) (σ / 2))
  have hr : 0 < r := lt_min hs (lt_min (half_pos hδ) (half_pos hσ))
  have hrs : r ≤ s := min_le_left _ _
  have hrδ : r ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrσ : r ≤ σ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hLiftDist (p : Plane) (hp : p ∈ ball o r) : dist (p : Torus basis) x < r := by
    have h := (lipschitzWith_torusProjection basis).dist_le_mul p o
    rw [NNReal.coe_one, one_mul] at h
    exact h.trans_lt (mem_ball.mp hp)
  have hFix (g : G) {p v : Plane} (hp : p ∈ ball o r) (hv : v ∈ ball o r)
      (h : g • (p : Torus basis) = (v : Torus basis)) : g • x = x := by
    by_contra hn
    have hSep' := hSep g hn
    have hTri := dist_triangle (g • x) (g • (p : Torus basis)) x
    have h₁ : dist (g • x) (g • (p : Torus basis)) < r := by
      rw [(A.isometry_smul g).dist_eq, dist_comm]
      exact hLiftDist p hp
    have h₂ : dist (g • (p : Torus basis)) x < r := by
      rw [h]
      exact hLiftDist v hv
    linarith
  have hAgree {p v : Plane} (hp : p ∈ ball o r) (hv : v ∈ ball o r)
      (he : q (p : Torus basis) = q (v : Torus basis)) :
      A.relativePolyhedralSegment o p = A.relativePolyhedralSegment o v := by
    obtain ⟨g, hg⟩ := Quotient.exact he.symm
    change g • (p : Torus basis) = (v : Torus basis) at hg
    have hg₀ := hFix g hp hv hg
    let t := o - A.linear g o
    have ht : (t : Torus basis) = A.translation g := by
      have h : A.linearTorus g x + A.translation g = x := hg₀
      change ((o - A.linear g o : Plane) : Torus basis) = _
      rw [QuotientAddGroup.mk_sub]
      change x - A.linearTorus g x = _
      calc
        _ = A.linearTorus g x + A.translation g - A.linearTorus g x :=
          congrArg (fun y : Torus basis => y - A.linearTorus g x) h.symm
        _ = _ := by abel
    have ho : A.linear g o + t = o := by dsimp [t]; abel
    let y := A.linear g p + t
    have hyT : (y : Torus basis) = (v : Torus basis) := by
      change ((A.linear g p + t : Plane) : Torus basis) = _
      rw [QuotientAddGroup.mk_add, ht]
      exact hg
    have hy : y ∈ ball o r := by
      rw [mem_ball, ← ho]
      change dist (A.linear g p + t) (A.linear g o + t) < r
      rw [dist_add_right, (A.linear g).isometry.dist_eq]
      exact mem_ball.mp hp
    have hClose : dist y v < δ := by
      have htri := dist_triangle y o v
      have hy' := mem_ball.mp hy
      have hv' := mem_ball.mp hv
      rw [dist_comm o v] at htri
      linarith
    have hY : y = v := by
      have h := hIso y v hClose
      rw [hyT, edist_self] at h
      exact edist_eq_zero.mp h.symm
    simpa only [ho, show A.linear g p + t = v from hY] using
      (A.relativePolyhedralSegment_affine_image g t ht o p).symm
  let R (z : A.QuotientInteriorOrbit) : A.RelativePolyhedralOneChains :=
    if h : ∃ p ∈ ball o r, q (p : Torus basis) = z.val then A.relativePolyhedralSegment o h.choose else 0
  refine ⟨r, hr, R, fun p hp => ?_⟩
  by_cases h : q (p : Torus basis) ∈ A.quotientMirrorLocus
  · rw [A.relativeRadialEndpointHom_point_of_mem R _ h]
    have hm : (p : Torus basis) ∈ A.reversingFixedPoints := by
      change (p : Torus basis) ∈ q ⁻¹' (q '' A.reversingFixedPoints) at h
      rwa [A.preimage_image_reversingFixedPoints] at h
    obtain ⟨g, hg, hgp⟩ := hm
    have hgo := hFix g hp hp hgp
    have hShort : ENNReal.ofReal (2 * ‖p - o‖) < latticeSystole basis := by
      rw [hSys]
      apply (ENNReal.ofReal_lt_ofReal_iff hσ).mpr
      have hD : ‖p - o‖ < r := by simpa only [dist_eq_norm] using mem_ball.mp hp
      linarith
    exact A.projectRelativePolyhedralOne_eq_zero_of_reversing_fixed hEffective g o p hg hgo hgp hShort
  · rw [A.relativeRadialEndpointHom_point_of_not_mem R _ h]
    let hExist : ∃ v ∈ ball o r, q (v : Torus basis) = q (p : Torus basis) := ⟨p, hp, rfl⟩
    change A.relativePolyhedralSegment o p = R ⟨q (p : Torus basis), h⟩
    dsimp only [R]
    rw [dite_eq_left hExist]
    exact hAgree hp hExist.choose_spec.1 hExist.choose_spec.2.symm

/-- Every small relative cycle represented by segments in one lifted ball
bounds a fan of triangles with a radius-times-length area estimate. -/
theorem exists_relativePolyhedralCone_on_plane_ball
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (o : Plane) :
    letI := A.torusMulAction
    ∃ r : ℝ, 0 < r ∧ ∀ {ι : Type} (s : Finset ι) (a b : ι → Plane),
      (∀ i ∈ s, a i ∈ ball o r) → (∀ i ∈ s, b i ∈ ball o r) →
      let z := ∑ i ∈ s, A.relativePolyhedralSegment (a i) (b i)
      A.relativePolyhedralBoundaryOne z = 0 →
      ∃ v : torusPolyhedralDensities basis,
        A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo v) = z ∧
        ‖v.val‖ ≤ (r / 2) * ∑ i ∈ s, ‖b i - a i‖ := by
  let _ := A.torusMulAction
  obtain ⟨r, hr, R, hR⟩ := A.exists_relativeRadialEndpointHom_on_plane_ball hEffective o
  refine ⟨r, hr, ?_⟩
  intro ι s a b ha hb z hz
  exact A.exists_relativePolyhedralCone_of_radial_chains s o a b
    (fun i hi => le_of_lt (by simpa only [dist_eq_norm] using mem_ball.mp (ha i hi)))
    R (fun i hi => hR _ (ha i hi)) (fun i hi => hR _ (hb i hi)) hz

/-- A short segment whose initial orbit is near a chart center admits a
lift with both endpoints in the chart's plane ball. -/
theorem exists_relativePolyhedralSegment_lift_in_plane_ball (o a b : Plane) {r : ℝ} :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let q := torusOrbitProjection G basis
    dist (q (a : Torus basis)) (q (o : Torus basis)) < r / 2 → ‖b - a‖ < r / 2 →
    ∃ p v : Plane, p ∈ ball o r ∧ v ∈ ball o r ∧ ‖v - p‖ = ‖b - a‖ ∧
      A.relativePolyhedralSegment p v = A.relativePolyhedralSegment a b := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro q ha hl
  obtain ⟨p, hp, hDist⟩ := A.exists_affineQuotientPlaneLift_dist_eq o (q (a : Torus basis))
  obtain ⟨g, hg⟩ := Quotient.exact hp
  change g • (a : Torus basis) = (p : Torus basis) at hg
  let t := p - A.linear g a
  let v := A.linear g b + t
  have ha' : A.linear g a + t = p := by dsimp only [t]; abel
  have ht : (t : Torus basis) = A.translation g := by
    change ((p - A.linear g a : Plane) : Torus basis) = _
    rw [QuotientAddGroup.mk_sub]
    change (p : Torus basis) - A.linearTorus g (a : Torus basis) = _
    have h : A.linearTorus g (a : Torus basis) + A.translation g = (p : Torus basis) := hg
    rw [← h]
    abel
  have hv : dist v p = ‖b - a‖ := by
    rw [← ha']
    change dist (A.linear g b + t) (A.linear g a + t) = _
    rw [dist_add_right, (A.linear g).isometry.dist_eq, dist_eq_norm]
  have hpClose : dist p o < r / 2 := hDist.trans_lt ha
  have hr : 0 < r := by linarith [norm_nonneg (b - a)]
  refine ⟨p, v, mem_ball.mpr (hpClose.trans (half_lt_self hr)), ?_, ?_, ?_⟩
  · apply mem_ball.mpr
    linarith [dist_triangle v p o]
  · rwa [dist_eq_norm] at hv
  · simpa only [ha', v] using A.relativePolyhedralSegment_affine_image g t ht a b

end MinMax.FlatTorus.AffineTorusAction
