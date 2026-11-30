import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

/-!
# Finite collars of subdivided cubical cells

This file isolates the combinatorics needed to attach finitely many splice
stages to the boundary of one cubical parameter cell.  It is deliberately
independent of the target cycle space.
-/

namespace MinMax.CubicalCollar

open Finset

private theorem int_abs_add_le (a b : ℤ) : |a + b| ≤ |a| + |b| := by
  rw [abs_le]
  have ha := (abs_le.mp (le_refl |a|))
  have hb := (abs_le.mp (le_refl |b|))
  constructor <;> omega

private theorem real_abs_add_le (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  rw [abs_le]
  have ha := (abs_le.mp (le_refl |a|))
  have hb := (abs_le.mp (le_refl |b|))
  constructor <;> linarith

/-- Integer vertices of a centered `(d + 1)`-dimensional cube. -/
abbrev Vertex (d : ℕ) := Fin (d + 1) → ℤ

/-- Membership in the centered integer cube of radius `L`. -/
def InCube {d : ℕ} (L : ℤ) (x : Vertex d) : Prop :=
  ∀ i, |x i| ≤ L

/-- Membership in the boundary of the centered integer cube of radius `L`. -/
def OnBoundary {d : ℕ} (L : ℤ) (x : Vertex d) : Prop :=
  InCube L x ∧ ∃ i, |x i| = L

/-- Coordinatewise lattice closeness. -/
def CoordinatewiseClose {d : ℕ} (x y : Vertex d) : Prop :=
  ∀ i, |x i - y i| ≤ 1

/-- An axis lattice edge changes at most one coordinate, by at most one. -/
def AxisAdjacent {d : ℕ} (x y : Vertex d) : Prop :=
  ∃ i, (∀ j, j ≠ i → x j = y j) ∧ |x i - y i| ≤ 1

/-- Replace the coordinates in `s` by those of `y`, leaving the others from `x`. -/
def patch {d : ℕ} (s : Finset (Fin (d + 1))) (x y : Vertex d) : Vertex d :=
  fun i => if i ∈ s then y i else x i

private theorem patch_mem_cube {d : ℕ} {L : ℤ} {x y : Vertex d}
    (hx : InCube L x) (hy : InCube L y) (s : Finset (Fin (d + 1))) :
    InCube L (patch s x y) := by
  intro i
  by_cases hi : i ∈ s
  · simpa [patch, hi] using hy i
  · simpa [patch, hi] using hx i

private theorem patch_onBoundary_of_not_mem {d : ℕ} {L : ℤ} {x y : Vertex d}
    (hx : InCube L x) (hy : InCube L y) {i : Fin (d + 1)} (hi : |x i| = L)
    (s : Finset (Fin (d + 1))) (his : i ∉ s) :
    OnBoundary L (patch s x y) := by
  refine ⟨patch_mem_cube hx hy s, i, ?_⟩
  simp [patch, his, hi]

private theorem axisAdjacent_patch_insert {d : ℕ} {x y : Vertex d}
    (hxy : CoordinatewiseClose x y) (s : Finset (Fin (d + 1)))
    {i : Fin (d + 1)} (hi : i ∉ s) :
    AxisAdjacent (patch s x y) (patch (insert i s) x y) := by
  refine ⟨i, ?_, ?_⟩
  · intro j hji
    by_cases hjs : j ∈ s
    · simp [patch, hjs]
    · have hjins : j ∉ insert i s := by simp [hji, hjs]
      simp [patch, hjs, hjins]
  · simpa [patch, hi] using hxy i

private theorem axisAdjacent_patch_erase {d : ℕ} {x y : Vertex d}
    (hxy : CoordinatewiseClose x y) (i : Fin (d + 1)) :
    AxisAdjacent (patch (Finset.univ.erase i) x y) y := by
  refine ⟨i, ?_, ?_⟩
  · intro j hji
    simp [patch, hji]
  · simpa [patch] using hxy i

/-- Coordinatewise close boundary vertices can be connected by at most
`2 * d` axis edges on the boundary.  The conclusion is stated directly as
the metric estimate needed by collar constructions. -/
theorem boundary_dist_le {d : ℕ} (hd : 0 < d) {L : ℤ} {Y : Type*}
    [PseudoMetricSpace Y] (f : Vertex d → Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hEdge : ∀ {x y}, OnBoundary L x → OnBoundary L y → AxisAdjacent x y →
      dist (f x) (f y) ≤ δ)
    {x y : Vertex d} (hx : OnBoundary L x) (hy : OnBoundary L y)
    (hxy : CoordinatewiseClose x y) :
    dist (f x) (f y) ≤ (2 * d : ℕ) * δ := by
  obtain ⟨i, hi⟩ := hx.2
  have hPath : ∀ s : Finset (Fin (d + 1)), i ∉ s →
      dist (f x) (f (patch s x y)) ≤ s.card * δ := by
    intro s his
    induction s using Finset.induction_on with
    | empty =>
        have he : patch ∅ x y = x := by
          funext j
          simp [patch]
        simp [he]
    | @insert a s has ih =>
        have hias : i ∉ s := fun his' => his (Finset.mem_insert_of_mem his')
        have hai : a ≠ i := by
          intro hai
          subst a
          exact his (Finset.mem_insert_self i s)
        have hsa : OnBoundary L (patch s x y) :=
          patch_onBoundary_of_not_mem hx.1 hy.1 hi s hias
        have hins : OnBoundary L (patch (insert a s) x y) :=
          patch_onBoundary_of_not_mem hx.1 hy.1 hi (insert a s) his
        calc
          dist (f x) (f (patch (insert a s) x y)) ≤
              dist (f x) (f (patch s x y)) +
                dist (f (patch s x y)) (f (patch (insert a s) x y)) :=
            dist_triangle _ _ _
          _ ≤ s.card * δ + δ := add_le_add (ih hias)
            (hEdge hsa hins (axisAdjacent_patch_insert hxy s has))
          _ = (insert a s).card * δ := by
            simp [has]
            ring
  let z := patch (Finset.univ.erase i) x y
  have hzi : OnBoundary L z :=
    patch_onBoundary_of_not_mem hx.1 hy.1 hi _ (by simp)
  have hz : dist (f x) (f z) ≤ d * δ := by
    have h := hPath (Finset.univ.erase i) (by simp)
    simpa [z, Finset.card_erase_of_mem (Finset.mem_univ i), Fintype.card_fin] using h
  have hzy : dist (f z) (f y) ≤ δ :=
    hEdge hzi hy (axisAdjacent_patch_erase hxy i)
  calc
    dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
    _ ≤ d * δ + δ := add_le_add hz hzy
    _ ≤ (2 * d : ℕ) * δ := by
      have hdim : (d : ℝ) + 1 ≤ 2 * d := by
        exact_mod_cast (show d + 1 ≤ 2 * d by omega)
      simpa [add_mul, Nat.cast_mul] using mul_le_mul_of_nonneg_right hdim hδ

/-- A centered integer vertex bundled with its positive supremum radius.
The extreme-coordinate field is the finite-dimensional attainment statement. -/
structure RadialVertex (d : ℕ) where
  coord : Vertex d
  radius : ℤ
  radius_pos : 0 < radius
  coord_le : ∀ i, |coord i| ≤ radius
  extreme : ∃ i, coord i = radius ∨ coord i = -radius

instance {d : ℕ} : CoeFun (RadialVertex d) (fun _ => Fin (d + 1) → ℤ) :=
  ⟨RadialVertex.coord⟩

/-- The real radial projection from radius `x.radius` to radius `L`. -/
noncomputable def radialCoordinate {d : ℕ} (L : ℤ) (x : RadialVertex d)
    (i : Fin (d + 1)) : ℝ :=
  (L : ℝ) * (x i : ℝ) / (x.radius : ℝ)

/-- Coordinatewise floor of the radial projection to the coarse cube. -/
noncomputable def roundedProjection {d : ℕ} (L : ℤ) (x : RadialVertex d) : Vertex d :=
  fun i => ⌊radialCoordinate L x i⌋

/-- The supremum radii of coordinatewise close radial vertices differ by at most one. -/
theorem radius_close {d : ℕ} {x y : RadialVertex d}
    (hxy : CoordinatewiseClose x.coord y.coord) :
    |x.radius - y.radius| ≤ 1 := by
  have hxy' : ∀ i, |x i - y i| ≤ 1 := hxy
  have hxr : x.radius ≤ y.radius + 1 := by
    obtain ⟨i, hi | hi⟩ := x.extreme
    · have habs : |x i| = x.radius := by simp [hi, le_of_lt x.radius_pos]
      calc
        x.radius = |x i| := habs.symm
        _ = |(x i - y i) + y i| := by ring_nf
        _ ≤ |x i - y i| + |y i| := int_abs_add_le _ _
        _ ≤ 1 + y.radius := add_le_add (hxy' i) (y.coord_le i)
        _ = y.radius + 1 := by ring
    · have habs : |x i| = x.radius := by simp [hi, le_of_lt x.radius_pos]
      calc
        x.radius = |x i| := habs.symm
        _ = |(x i - y i) + y i| := by ring_nf
        _ ≤ |x i - y i| + |y i| := int_abs_add_le _ _
        _ ≤ 1 + y.radius := add_le_add (hxy' i) (y.coord_le i)
        _ = y.radius + 1 := by ring
  have hyr : y.radius ≤ x.radius + 1 := by
    obtain ⟨i, hi | hi⟩ := y.extreme
    · have habs : |y i| = y.radius := by simp [hi, le_of_lt y.radius_pos]
      calc
        y.radius = |y i| := habs.symm
        _ = |(y i - x i) + x i| := by ring_nf
        _ ≤ |y i - x i| + |x i| := int_abs_add_le _ _
        _ ≤ 1 + x.radius := add_le_add (by simpa [abs_sub_comm] using hxy' i) (x.coord_le i)
        _ = x.radius + 1 := by ring
    · have habs : |y i| = y.radius := by simp [hi, le_of_lt y.radius_pos]
      calc
        y.radius = |y i| := habs.symm
        _ = |(y i - x i) + x i| := by ring_nf
        _ ≤ |y i - x i| + |x i| := int_abs_add_le _ _
        _ ≤ 1 + x.radius := add_le_add (by simpa [abs_sub_comm] using hxy' i) (x.coord_le i)
        _ = x.radius + 1 := by ring
  rw [abs_le]
  constructor <;> omega

/-- Rounding the radial projection stays on the coarse cubical boundary. -/
theorem roundedProjection_mem_boundary {d : ℕ} (L : ℤ) (hL : 0 ≤ L)
    (x : RadialVertex d) :
    OnBoundary L (roundedProjection L x) := by
  have hq : (0 : ℝ) < x.radius := by exact_mod_cast x.radius_pos
  have hcube : InCube L (roundedProjection L x) := by
    intro i
    rw [abs_le]
    have hLr : (0 : ℝ) ≤ L := by exact_mod_cast hL
    have hcoord : |(x i : ℝ)| ≤ (x.radius : ℝ) := by exact_mod_cast x.coord_le i
    have hbounds := (abs_le.mp hcoord)
    have hlo : -(L : ℝ) ≤ radialCoordinate L x i := by
      rw [radialCoordinate, le_div_iff₀ hq]
      simpa only [mul_neg, neg_mul] using mul_le_mul_of_nonneg_left hbounds.1 hLr
    have hhi : radialCoordinate L x i ≤ (L : ℝ) := by
      rw [radialCoordinate, div_le_iff₀ hq]
      exact mul_le_mul_of_nonneg_left hbounds.2 hLr
    constructor
    · exact (Int.le_floor).2 (by simpa using hlo)
    · have hf := Int.floor_mono hhi
      simpa [roundedProjection] using hf
  refine ⟨hcube, ?_⟩
  obtain ⟨i, hi | hi⟩ := x.extreme
  · refine ⟨i, ?_⟩
    have he : radialCoordinate L x i = (L : ℝ) := by
      rw [radialCoordinate, hi]
      field_simp
    simp [roundedProjection, he, hL]
  · refine ⟨i, ?_⟩
    have he : radialCoordinate L x i = -(L : ℝ) := by
      rw [radialCoordinate, hi]
      push_cast
      field_simp
    have hfloor : ⌊-(L : ℝ)⌋ = -L := by
      rw [show -(L : ℝ) = ((-L : ℤ) : ℝ) by push_cast; rfl]
      exact Int.floor_intCast (-L)
    simp [roundedProjection, he, hfloor, hL]

private theorem abs_radialCoordinate_sub_le_half {d : ℕ} {L M : ℤ}
    (hL : 0 < L) (hM : 8 ≤ M) {x y : RadialVertex d}
    (hxShell : M * L ≤ 2 * x.radius)
    (hxy : CoordinatewiseClose x.coord y.coord) (i : Fin (d + 1)) :
    |radialCoordinate L x i - radialCoordinate L y i| ≤ (1 / 2 : ℝ) := by
  have hq : (0 : ℝ) < x.radius := by exact_mod_cast x.radius_pos
  have hr : (0 : ℝ) < y.radius := by exact_mod_cast y.radius_pos
  have hLr : (0 : ℝ) ≤ L := by exact_mod_cast (le_of_lt hL)
  have hcoord : |(x i : ℝ) - (y i : ℝ)| ≤ 1 := by
    exact_mod_cast hxy i
  have hycoord : |(y i : ℝ)| ≤ (y.radius : ℝ) := by
    exact_mod_cast y.coord_le i
  have hrad : |(x.radius : ℝ) - (y.radius : ℝ)| ≤ 1 := by
    exact_mod_cast radius_close hxy
  have hdecomp : radialCoordinate L x i - radialCoordinate L y i =
      (L : ℝ) * ((x i : ℝ) - (y i : ℝ)) / x.radius +
        (L : ℝ) * (y i : ℝ) * ((y.radius : ℝ) - x.radius) /
          ((x.radius : ℝ) * y.radius) := by
    rw [radialCoordinate, radialCoordinate]
    field_simp
    ring
  rw [hdecomp]
  calc
    |(L : ℝ) * ((x i : ℝ) - (y i : ℝ)) / x.radius +
        (L : ℝ) * (y i : ℝ) * ((y.radius : ℝ) - x.radius) /
          ((x.radius : ℝ) * y.radius)| ≤
        |(L : ℝ) * ((x i : ℝ) - (y i : ℝ)) / x.radius| +
          |(L : ℝ) * (y i : ℝ) * ((y.radius : ℝ) - x.radius) /
            ((x.radius : ℝ) * y.radius)| := real_abs_add_le _ _
    _ ≤ (L : ℝ) / x.radius + (L : ℝ) / x.radius := by
      apply add_le_add
      · rw [abs_div, abs_mul, abs_of_nonneg hLr, abs_of_pos hq]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hLr hcoord) (le_of_lt hq)
      · rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg hLr,
          abs_of_pos hq, abs_of_pos hr]
        have hrad' : |(y.radius : ℝ) - x.radius| ≤ 1 := by
          simpa [abs_sub_comm] using hrad
        apply (div_le_iff₀ (mul_pos hq hr)).2
        have heq : (L : ℝ) / x.radius * ((x.radius : ℝ) * y.radius) =
            (L : ℝ) * y.radius := by
          field_simp
        rw [heq]
        calc
          (L : ℝ) * |(y i : ℝ)| * |(y.radius : ℝ) - x.radius| ≤
              (L : ℝ) * |(y i : ℝ)| * 1 :=
            mul_le_mul_of_nonneg_left hrad'
              (mul_nonneg hLr (abs_nonneg (y i : ℝ)))
          _ = (L : ℝ) * |(y i : ℝ)| := by ring
          _ ≤ (L : ℝ) * y.radius := mul_le_mul_of_nonneg_left hycoord hLr
    _ = 2 * (L : ℝ) / x.radius := by ring
    _ ≤ 1 / 2 := by
      apply (div_le_iff₀ hq).2
      have hML : (8 : ℤ) * L ≤ M * L :=
        mul_le_mul_of_nonneg_right hM (le_of_lt hL)
      have hq4 : (4 : ℝ) * L ≤ x.radius := by
        exact_mod_cast (show (4 : ℤ) * L ≤ x.radius by omega)
      nlinarith

/-- Adjacent outer-shell vertices have coordinatewise close rounded projections.
The shell inequality is the division-free form `radius ≥ M * L / 2`. -/
theorem roundedProjection_close {d : ℕ} {L M : ℤ}
    (hL : 0 < L) (hM : 8 ≤ M) {x y : RadialVertex d}
    (hxShell : M * L ≤ 2 * x.radius)
    (hxy : CoordinatewiseClose x.coord y.coord) :
    CoordinatewiseClose (roundedProjection L x) (roundedProjection L y) := by
  intro i
  let a := radialCoordinate L x i
  let b := radialCoordinate L y i
  have habs : |a - b| ≤ (1 / 2 : ℝ) :=
    abs_radialCoordinate_sub_le_half hL hM hxShell hxy i
  have hab : a ≤ b + 1 := by
    have := (abs_le.mp habs).2
    linarith
  have hba : b ≤ a + 1 := by
    have := (abs_le.mp habs).1
    linarith
  have hu : ⌊a⌋ ≤ ⌊b⌋ + 1 := by
    have := Int.floor_mono hab
    simpa using this
  have hl : ⌊b⌋ - 1 ≤ ⌊a⌋ := by
    have := Int.floor_mono hba
    simpa using this
  change |⌊a⌋ - ⌊b⌋| ≤ 1
  rw [abs_le]
  constructor <;> omega

/-- On an outer boundary of radius `M * L`, radial rounding is the usual
coordinatewise refinement map. -/
theorem roundedProjection_outer {d : ℕ} {L M : ℤ} (hL : 0 < L) (hM : 0 < M)
    (x : RadialVertex d) (hx : x.radius = M * L) (i : Fin (d + 1)) :
    roundedProjection L x i = ⌊(x i : ℝ) / M⌋ := by
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hL)
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  rw [roundedProjection, radialCoordinate, hx]
  push_cast
  field_simp

end MinMax.CubicalCollar
