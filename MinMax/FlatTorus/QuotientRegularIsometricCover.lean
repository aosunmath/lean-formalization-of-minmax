import MinMax.FlatTorus.QuotientRegularArcDecomposition
import Mathlib.Topology.Compactness.Lindelof

/-!
# Isometric charts on the regular locus of an affine torus quotient

The regular orbit locus is open.  Every regular orbit has a quotient ball
which is the isometric image of one torus ball and remains entirely regular;
Lindelöf then supplies a countable family of such charts.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

/-- A regular orbit has an isometric torus-ball sheet whose entire quotient
ball remains in the regular locus. -/
theorem exists_isometry_projection_ball_subset_regularOrbit (x : Torus basis)
    (hx : letI := A.torusMulAction
      letI := A.orbitMetric
      torusOrbitProjection G basis x ∈ A.regularOrbitLocus) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ r : ℝ, 0 < r ∧
      Isometry (fun y : ball x r => torusOrbitProjection G basis y.val) ∧
      ball (torusOrbitProjection G basis x) r ⊆ A.regularOrbitLocus := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  obtain ⟨a, ha, hIso⟩ := A.exists_isometry_projection_ball_of_regularOrbit x hx
  obtain ⟨b, hb, hBall⟩ := Metric.isOpen_iff.mp A.isOpen_regularOrbitLocus (q x) hx
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  refine ⟨r, hr, ?_, (ball_subset_ball (min_le_right a b)).trans hBall⟩
  apply Isometry.of_dist_eq
  intro u v
  let u' : ball x a := ⟨u.val, u.property.trans_le (min_le_left a b)⟩
  let v' : ball x a := ⟨v.val, v.property.trans_le (min_le_left a b)⟩
  change dist (torusOrbitProjection G basis u.val)
    (torusOrbitProjection G basis v.val) = dist u.val v.val
  calc
    _ = dist u' v' := hIso.dist_eq u' v'
    _ = dist u.val v.val := rfl

/-- The regular orbit locus has a countable cover by quotient balls, each the
isometric image of a chosen torus ball. -/
theorem exists_countable_isometric_regularOrbit_cover :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ c : A.regularOrbitLocus → Torus basis,
      ∃ r : A.regularOrbitLocus → ℝ,
      ∃ J : Set A.regularOrbitLocus,
        J.Countable ∧
        (∀ y : A.regularOrbitLocus,
          torusOrbitProjection G basis (c y) = y.val ∧
          0 < r y ∧
          Isometry (fun z : ball (c y) (r y) => torusOrbitProjection G basis z.val) ∧
          ball y.val (r y) ⊆ A.regularOrbitLocus) ∧
        A.regularOrbitLocus = ⋃ y ∈ J, ball y.val (r y) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  choose c hc using fun y : A.regularOrbitLocus =>
    Quotient.mk''_surjective y.val
  have hLocal (y : A.regularOrbitLocus) : ∃ r : ℝ, 0 < r ∧
      Isometry (fun z : ball (c y) r => q z.val) ∧
      ball y.val r ⊆ A.regularOrbitLocus := by
    have hy : q (c y) ∈ A.regularOrbitLocus := by
      change Quotient.mk'' (c y) ∈ A.regularOrbitLocus
      rw [hc y]
      exact y.property
    obtain ⟨r, hr, hIso, hSub⟩ :=
      A.exists_isometry_projection_ball_subset_regularOrbit (c y) hy
    exact ⟨r, hr, hIso, by rw [← hc y]; exact hSub⟩
  choose r hr hIso hSub using hLocal
  let U (y : A.regularOrbitLocus) : Set (TorusOrbit G basis) := ball y.val (r y)
  have hCover : A.regularOrbitLocus ⊆ ⋃ y : A.regularOrbitLocus, U y := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩
  obtain ⟨J, hJ, hJC⟩ :=
    (HereditarilyLindelofSpace.isLindelof A.regularOrbitLocus).elim_countable_subcover
      U (fun _ => isOpen_ball) hCover
  refine ⟨c, r, J, hJ, fun y => ⟨hc y, hr y, hIso y, hSub y⟩, ?_⟩
  apply subset_antisymm hJC
  exact iUnion_subset fun y => iUnion_subset fun _ => hSub y

end MinMax.FlatTorus.AffineTorusAction
