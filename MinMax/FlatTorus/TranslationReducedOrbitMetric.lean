import MinMax.FlatTorus.LocalOrbitGeometry

/-! # Translation reduction preserves the flat orbit metric -/

namespace MinMax.FlatTorus.AffineTorusAction

open Metric Set

variable {G : Type*} [Group G] {basis b : LatticeBasis} (A : AffineTorusAction G basis)

/-- The map to the superlattice torus takes each open ball onto the open
ball of the same radius. -/
theorem image_ball_translationReductionMap
    (hb : lattice b = translationPreimage basis A.translationSubgroup) (x : Torus basis) (r : ℝ) :
    A.translationReductionMap hb '' ball x r = ball (A.translationReductionMap hb x) r := by
  let F := A.translationReductionMap hb
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h : ‖z - x‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz
    obtain ⟨u, hu, hr⟩ := QuotientAddGroup.norm_lt_iff.mp h
    rw [mem_ball, dist_eq_norm, ← map_sub, ← hu]
    exact (QuotientAddGroup.norm_mk_le_norm (S := (lattice b).toAddSubgroup)).trans_lt hr
  · intro hy
    have h : ‖y - F x‖ < r := by simpa only [mem_ball, dist_eq_norm] using hy
    obtain ⟨u, hu, hr⟩ := QuotientAddGroup.norm_lt_iff.mp h
    refine ⟨(u : Torus basis) + x, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact QuotientAddGroup.norm_mk_le_norm.trans_lt hr
    · change F ((u : Torus basis) + x) = y
      rw [map_add, show F (u : Torus basis) = (u : Torus b) from rfl, hu, sub_add_cancel]

variable [Finite G]

/-- The translation reduction of an affine orbit quotient is isometric for
the two flat quotient metrics. -/
theorem isometry_translationReducedOrbitHomeomorph
    (hb : lattice b = translationPreimage basis A.translationSubgroup) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    letI : Finite A.linear.range := Finite.of_surjective _ A.linear.rangeRestrict_surjective
    letI := A.orbitMetric
    letI := (A.pointGroupAction hb).orbitMetric
    Isometry (A.translationReducedOrbitHomeomorph hb) := by
  let B := A.pointGroupAction hb
  let := A.torusMulAction
  let := B.torusMulAction
  let _ : Finite A.linear.range := Finite.of_surjective _ A.linear.rangeRestrict_surjective
  let := A.orbitMetric
  let := B.orbitMetric
  let q := orbitQuotientProjection G (Torus basis)
  let p := orbitQuotientProjection A.linear.range (Torus b)
  let F := A.translationReductionMap hb
  let e := A.translationReducedOrbitHomeomorph hb
  have hComm (x : Torus basis) : e (q x) = p (F x) := rfl
  have hBall (x : Torus basis) (r : ℝ) : e '' ball (q x) r = ball (e (q x)) r := by
    calc
      _ = e '' (q '' ball x r) := by rw [image_ball_orbitQuotientProjection G (Torus basis) A.isometry_smul]
      _ = p '' (F '' ball x r) := by rw [image_image, image_image]; exact rfl
      _ = _ := by
        rw [A.image_ball_translationReductionMap, image_ball_orbitQuotientProjection A.linear.range (Torus b)
          B.isometry_smul, hComm]
  apply Isometry.of_dist_eq
  intro u v
  have hSurj : Function.Surjective q :=
    @Quotient.mk'_surjective (Torus basis) (MulAction.orbitRel G (Torus basis))
  obtain ⟨x, rfl⟩ := hSurj v
  have hLt (r : ℝ) : dist (e u) (e (q x)) < r ↔ dist u (q x) < r := by
    change e u ∈ ball (e (q x)) r ↔ u ∈ ball (q x) r
    rw [← hBall]
    exact (e.injective.mem_set_image)
  apply le_antisymm
  · by_contra! h
    obtain ⟨r, hr, hR⟩ := exists_between h
    exact hR.not_gt ((hLt r).mpr hr)
  · by_contra! h
    obtain ⟨r, hr, hR⟩ := exists_between h
    exact hR.not_gt ((hLt r).mp hr)

end MinMax.FlatTorus.AffineTorusAction
