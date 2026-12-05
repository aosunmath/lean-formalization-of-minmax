import MinMax.FlatTorus.QuotientPerimeterPlanarSheets
import MinMax.FlatTorus.QuotientGeodesicSegments
import MinMax.FlatTorus.QuotientRegularIsometricCover

/-!
# Planar isometric charts on the regular affine quotient

Every point of the regular affine quotient has a small quotient ball which is
isometric to a Euclidean ball through the lifted quotient projection.  A
Lindelöf argument selects countably many such charts.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

/-- At a regular orbit, the lifted plane-to-quotient projection restricts to
an isometric equivalence between sufficiently small open balls. -/
theorem exists_isometryEquiv_lifted_projection_ball_subset_regularOrbit
    (x : Plane)
    (hx : letI := A.torusMulAction
      letI := A.orbitMetric
      torusOrbitProjection G basis (x : Torus basis) ∈ A.regularOrbitLocus) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let P (p : Plane) := torusOrbitProjection G basis (p : Torus basis)
    ∃ r : ℝ, 0 < r ∧
      ∃ e : ball x r ≃ᵢ ball (P x) r,
        (∀ z, (e z).val = P z.val) ∧
        Isometry (fun z : ball (x : Torus basis) r =>
          torusOrbitProjection G basis z.val) ∧
        ball (P x) r ⊆ A.regularOrbitLocus := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  let P (p : Plane) := q (p : Torus basis)
  obtain ⟨R, hR, hqIso, hRegular⟩ :=
    A.exists_isometry_projection_ball_subset_regularOrbit (x : Torus basis) hx
  obtain ⟨δ, hδ, hLocal⟩ := exists_torusProjection_edist_eq_of_lt basis
  let r := min R (δ / 2)
  have hr : 0 < r := lt_min hR (half_pos hδ)
  have hrR : r ≤ R := min_le_left _ _
  have hTwoR : 2 * r ≤ δ := by
    have hrδ : r ≤ δ / 2 := min_le_right _ _
    linarith
  let f : ball x r → ball (P x) r := fun z =>
    ⟨P z.val, by
      rw [← A.image_ball_lifted_torusOrbitProjection x r]
      exact ⟨z.val, z.property, rfl⟩⟩
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro u v
    have huR : (u.val : Torus basis) ∈ ball (x : Torus basis) R := by
      have hπ := (lipschitzWith_torusProjection basis).dist_le_mul u.val x
      calc
        dist (u.val : Torus basis) (x : Torus basis) ≤ (1 : ℝ) * dist u.val x := hπ
        _ = dist u.val x := one_mul _
        _ < r := by simpa only [mem_ball] using u.property
        _ ≤ R := hrR
    have hvR : (v.val : Torus basis) ∈ ball (x : Torus basis) R := by
      have hπ := (lipschitzWith_torusProjection basis).dist_le_mul v.val x
      calc
        dist (v.val : Torus basis) (x : Torus basis) ≤ (1 : ℝ) * dist v.val x := hπ
        _ = dist v.val x := one_mul _
        _ < r := by simpa only [mem_ball] using v.property
        _ ≤ R := hrR
    let uT : ball (x : Torus basis) R := ⟨(u.val : Torus basis), huR⟩
    let vT : ball (x : Torus basis) R := ⟨(v.val : Torus basis), hvR⟩
    have huvδ : dist u.val v.val < δ := by
      calc
        dist u.val v.val ≤ dist u.val x + dist x v.val := dist_triangle _ _ _
        _ < r + r := add_lt_add (by simpa only [mem_ball] using u.property)
          (by simpa only [mem_ball, dist_comm] using v.property)
        _ ≤ δ := by linarith
    have hπdist : dist (u.val : Torus basis) (v.val : Torus basis) =
        dist u.val v.val := by
      have h := hLocal u.val v.val huvδ
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
        congrArg ENNReal.toReal h
    calc
      dist (f u) (f v) = dist (q (u.val : Torus basis)) (q (v.val : Torus basis)) := rfl
      _ = dist uT vT := hqIso.dist_eq uT vT
      _ = dist (u.val : Torus basis) (v.val : Torus basis) := rfl
      _ = dist u.val v.val := hπdist
      _ = dist u v := rfl
  have hfSurj : Surjective f := by
    intro y
    have hy : y.val ∈ P '' ball x r := by
      rw [A.image_ball_lifted_torusOrbitProjection x r]
      exact y.property
    obtain ⟨z, hz, hzy⟩ := hy
    exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩
  choose g hg using hfSurj
  let e : ball x r ≃ᵢ ball (P x) r := IsometryEquiv.mk' f g hg hf
  have hqIso' : Isometry (fun z : ball (x : Torus basis) r => q z.val) := by
    apply Isometry.of_dist_eq
    intro u v
    let uR : ball (x : Torus basis) R :=
      ⟨u.val, ball_subset_ball hrR u.property⟩
    let vR : ball (x : Torus basis) R :=
      ⟨v.val, ball_subset_ball hrR v.property⟩
    exact hqIso.dist_eq uR vR
  refine ⟨r, hr, e, fun _ => rfl, hqIso', ?_⟩
  exact (ball_subset_ball hrR).trans hRegular

/-- The regular orbit locus has a countable cover by quotient balls equipped
with explicit inverse planar isometric charts. -/
theorem exists_countable_isometric_planar_regularOrbit_cover :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let P (p : Plane) := torusOrbitProjection G basis (p : Torus basis)
    ∃ c : A.regularOrbitLocus → Plane,
      ∃ r : A.regularOrbitLocus → ℝ,
      ∃ e : ∀ y : A.regularOrbitLocus, ball (c y) (r y) ≃ᵢ ball y.val (r y),
      ∃ J : Set A.regularOrbitLocus,
        J.Countable ∧
        (∀ y : A.regularOrbitLocus,
          P (c y) = y.val ∧
          0 < r y ∧
          (∀ z, (e y z).val = P z.val) ∧
          Isometry (fun z : ball ((c y : Plane) : Torus basis) (r y) =>
            torusOrbitProjection G basis z.val) ∧
          ball y.val (r y) ⊆ A.regularOrbitLocus) ∧
        A.regularOrbitLocus = ⋃ y ∈ J, ball y.val (r y) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  let P (p : Plane) := q (p : Torus basis)
  have hLift (y : A.regularOrbitLocus) : ∃ x : Plane, P x = y.val := by
    obtain ⟨z, hz⟩ := Quotient.mk''_surjective y.val
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨x, by simpa only [P, q, torusOrbitProjection, hx] using hz⟩
  choose c hc using hLift
  have hLocal (y : A.regularOrbitLocus) :
      ∃ s : ℝ, 0 < s ∧
        ∃ E : ball (c y) s ≃ᵢ ball y.val s,
          (∀ z, (E z).val = P z.val) ∧
          Isometry (fun z : ball ((c y : Plane) : Torus basis) s =>
            torusOrbitProjection G basis z.val) ∧
          ball y.val s ⊆ A.regularOrbitLocus := by
    have hy : P (c y) ∈ A.regularOrbitLocus := by
      rw [hc y]
      exact y.property
    rw [← hc y]
    exact A.exists_isometryEquiv_lifted_projection_ball_subset_regularOrbit (c y) hy
  choose r hr e he hqIso hRegular using hLocal
  let U (y : A.regularOrbitLocus) : Set (TorusOrbit G basis) := ball y.val (r y)
  have hCover : A.regularOrbitLocus ⊆ ⋃ y : A.regularOrbitLocus, U y := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩
  obtain ⟨J, hJ, hJC⟩ :=
    (HereditarilyLindelofSpace.isLindelof A.regularOrbitLocus).elim_countable_subcover
      U (fun _ => isOpen_ball) hCover
  refine ⟨c, r, e, J, hJ, fun y => ⟨hc y, hr y, he y, hqIso y, hRegular y⟩, ?_⟩
  apply subset_antisymm hJC
  exact iUnion_subset fun y => iUnion_subset fun _ => hRegular y

end MinMax.FlatTorus.AffineTorusAction
