import MinMax.FlatTorus.LocalOrbitGeometry

/-!
# The singular locus in a planar covering chart

On a sufficiently small torus chart only the stabilizer of the center
can fix a point. Each of its nonidentity elements has a proper linear
fixed space, contained in an affine line through the chosen lift.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Metric Set

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Near each lift, the preimage of the singular locus of an effective
finite affine action is contained in finitely many affine lines. -/
theorem exists_local_singularLines
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (x : Plane) :
    letI := A.torusMulAction
    ∃ (r : ℝ) (n : ℕ) (ξ : Fin n → Plane →L[ℝ] ℝ), 0 < r ∧ (∀ i, ξ i ≠ 0) ∧
      ∀ p ∈ ball x r, (∀ i, ξ i p ≠ ξ i x) →
        ∀ g : G, g • (p : Torus basis) = (p : Torus basis) → g = 1 := by
  classical
  let _ := A.torusMulAction
  let π (p : Plane) := (p : Torus basis)
  obtain ⟨δ, hδ, hLocal⟩ := exists_torusProjection_edist_eq_of_lt basis
  obtain ⟨s, hs, hSep⟩ := exists_radius_of_orbit_separation G (Torus basis) (π x)
  let r := min (δ / 3) (s / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrδ : r ≤ δ / 3 := min_le_left _ _
  have hrs : r ≤ s / 2 := min_le_right _ _
  let H := {g : G // g ≠ 1 ∧ g • π x = π x}
  let _ := Fintype.ofFinite H
  let e := Fintype.equivFin H
  have hLin (g : H) : A.linear g.val ≠ 1 := by
    intro h
    have hId (q : Torus basis) : A.linearTorus g.val q = q := by
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q
      change π (A.linear g.val v) = π v
      rw [h]
      rfl
    have hAt : A.linearTorus g.val (π x) + A.translation g.val = π x := g.property.2
    rw [hId] at hAt
    exact g.property.1 (hEffective g.val h (add_left_cancel (hAt.trans (add_zero _).symm)))
  have hWitness (g : H) : ∃ ξ : Plane →L[ℝ] ℝ, ξ ≠ 0 ∧
      ∀ p : Plane, A.linear g.val p = p → ξ p = 0 := by
    let D := (A.linear g.val).toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ Plane
    have hD : ∃ z : Plane, D z ≠ 0 := by
      by_contra! h
      apply hLin g
      apply LinearIsometryEquiv.ext
      intro z
      exact sub_eq_zero.mp (h z)
    obtain ⟨z, hz⟩ := hD
    have hI : ∃ i : Fin 2, D z i ≠ 0 := by
      by_contra! hh
      exact hz (by ext i; exact hh i)
    obtain ⟨i, hi⟩ := hI
    let ξ := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ).comp D
    refine ⟨ξ, fun h => hi (congrArg (fun L : Plane →L[ℝ] ℝ => L z) h), ?_⟩
    intro p hp
    change (A.linear g.val p - p) i = 0
    rw [hp, sub_self]
    rfl
  choose ξ hξ hFix using hWitness
  refine ⟨r, Fintype.card H, ξ ∘ e.symm, hr, fun i => hξ (e.symm i), ?_⟩
  intro p hp hOff g hg
  by_contra hgOne
  have hpD : dist p x < r := hp
  have hSmall : dist p x < δ := by linarith
  have hD : dist (π p) (π x) = dist p x := by
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using congrArg ENNReal.toReal (hLocal p x hSmall)
  have hAt : g • π x = π x := by
    by_contra h
    have hDist := hSep g h
    have hTriangle := dist_triangle (g • π x) (g • π p) (π x)
    have hDx := (A.isometry_smul g).dist_eq (π x) (π p)
    rw [hDx, hg, dist_comm (π x) (π p)] at hTriangle
    linarith
  let g' : H := ⟨g, hgOne, hAt⟩
  let u := p - x
  have hP : π p = π x + π u := by
    rw [← QuotientAddGroup.mk_add, show x + u = p by dsimp [u]; abel]
  have hAction : g • π p = π (x + A.linear g u) := by
    rw [hP]
    change A.linearTorus g (π x + π u) + A.translation g = π (x + A.linear g u)
    rw [map_add, show π (x + A.linear g u) = π x + π (A.linear g u) from
      QuotientAddGroup.mk_add (lattice basis).toAddSubgroup _ _]
    have hL : A.linearTorus g (π u) = π (A.linear g u) := rfl
    have hC : A.linearTorus g (π x) + A.translation g = π x := hAt
    calc
      _ = (A.linearTorus g (π x) + A.translation g) + A.linearTorus g (π u) := by abel
      _ = _ := by rw [hC, hL]
  have hProj : π (x + A.linear g u) = π p := hAction.symm.trans hg
  have hu : ‖u‖ < r := by simpa only [u, dist_eq_norm] using hpD
  have hDA : dist (x + A.linear g u) p < δ := by
    have hTriangle := dist_triangle (x + A.linear g u) x p
    have hNorm : dist (x + A.linear g u) x = ‖u‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, (A.linear g).norm_map]
    rw [hNorm, dist_comm x p] at hTriangle
    linarith
  have hpEq : x + A.linear g u = p := by
    have he := hLocal (x + A.linear g u) p hDA
    change edist (π (x + A.linear g u)) (π p) = _ at he
    rw [hProj, edist_self] at he
    exact edist_eq_zero.mp he.symm
  have hU : A.linear g u = u := by
    dsimp [u]
    exact eq_sub_iff_add_eq'.mpr (by simpa only [u] using hpEq)
  have he := hFix g' u hU
  apply hOff (e g')
  change ξ (e.symm (e g')) p = ξ (e.symm (e g')) x
  rw [e.symm_apply_apply]
  exact sub_eq_zero.mp ((map_sub (ξ g') p x).symm.trans he)

end MinMax.FlatTorus.AffineTorusAction
