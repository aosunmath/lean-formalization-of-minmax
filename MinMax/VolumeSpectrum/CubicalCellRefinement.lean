import MinMax.VolumeSpectrum.CubicalCollarDiscretization
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-! # Refinement of a whole cubical cell from simultaneous stages -/

namespace MinMax.CubicalCollar

open Finset

/-- The boundary of an integer cube has finitely many lattice vertices. -/
theorem finite_setOf_onBoundary (d : ℕ) (L : ℤ) :
    ({z : Vertex d | OnBoundary L z} : Set (Vertex d)).Finite :=
  (Set.Finite.pi' (fun _ : Fin (d + 1) => Set.finite_Icc (-L) L)).subset
    (fun _ hx i => abs_le.mp (hx.1 i))

/-- The integer supremum radius of a centered lattice vertex. -/
def vertexRadius {d : ℕ} (x : Vertex d) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |x i|

theorem abs_coordinate_le_vertexRadius {d : ℕ} (x : Vertex d) (i : Fin (d + 1)) :
    |x i| ≤ vertexRadius x :=
  Finset.le_sup' (f := fun j => |x j|) (Finset.mem_univ i)

theorem vertexRadius_nonneg {d : ℕ} (x : Vertex d) : 0 ≤ vertexRadius x :=
  (abs_nonneg (x 0)).trans (abs_coordinate_le_vertexRadius x 0)

theorem vertexRadius_le_iff {d : ℕ} (x : Vertex d) (r : ℤ) :
    vertexRadius x ≤ r ↔ InCube r x := by
  simp only [vertexRadius, Finset.sup'_le_iff, Finset.mem_univ, true_implies, InCube]

private def radialVertex {d : ℕ} (x : Vertex d) (hx : 0 < vertexRadius x) : RadialVertex d where
  coord := x
  radius := vertexRadius x
  radius_pos := hx
  coord_le := abs_coordinate_le_vertexRadius x
  extreme := by
    obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => |x i|
    exact ⟨i, (abs_eq hx.le).mp h.symm⟩

private theorem zero_of_vertexRadius_nonpos {d : ℕ} (x : Vertex d) (hx : vertexRadius x ≤ 0) :
    x = 0 := by
  funext i
  exact abs_eq_zero.mp (le_antisymm ((abs_coordinate_le_vertexRadius x i).trans hx) (abs_nonneg _))

/-- Refine an entire cube by applying the collar to its positive-radius
vertices and using its final anchor at the center. This preserves a
pointwise bound and gives the coordinatewise refinement on every outer
face, with an explicit bound on all fine edges. -/
theorem exists_cubical_refinement_of_splice_stages_all_dimensions {d : ℕ} {L M N : ℤ}
    (hL : 0 < L) (hM : 8 ≤ M) (hN : 0 ≤ N) (hR : 2 * N + 2 ≤ M * L)
    {Y : Type*} [PseudoMetricSpace Y] (F : ℤ → Vertex d → Y) (a : Y)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hAxis : ∀ t {z w}, 0 ≤ t → t ≤ N → OnBoundary L z → OnBoundary L w →
      AxisAdjacent z w → dist (F t z) (F t w) ≤ δ)
    (hVertical : ∀ t z, 0 ≤ t → t < N → OnBoundary L z → dist (F t z) (F (t + 1) z) ≤ ε)
    (hFinal : ∀ z, OnBoundary L z → F N z = a)
    (P : Y → Prop) (hP : ∀ t z, 0 ≤ t → t ≤ N → OnBoundary L z → P (F t z)) (ha : P a) :
    ∃ Q : Vertex d → Y,
      (∀ x, OnBoundary (M * L) x → Q x = F 0 (fun i => ⌊(x i : ℝ) / M⌋)) ∧
      (∀ x y, InCube (M * L) x → InCube (M * L) y → CoordinatewiseClose x y →
        dist (Q x) (Q y) ≤ (2 * d : ℕ) * δ + ε) ∧
      (∀ x, InCube (M * L) x → P (Q x)) ∧
      ∀ x, 2 * vertexRadius x ≤ M * L → Q x = a := by
  let R := M * L
  have hRlarge : 8 ≤ R := by
    have h := mul_le_mul_of_nonneg_right hM hL.le
    change 8 * L ≤ R at h
    omega
  have hRpos : 0 < R := by omega
  let Q (x : Vertex d) := if h : 0 < vertexRadius x then
    collarLabel F L R N (radialVertex x h) else a
  have hCenter (x : Vertex d) (hx : 2 * vertexRadius x ≤ R) : Q x = a := by
    by_cases h : 0 < vertexRadius x
    · simp only [Q, dite_eq_left h]
      exact collarLabel_eq_anchor_of_inner F a hFinal hL.le (radialVertex x h) hR hx
    · exact dite_eq_right h
  refine ⟨Q, ?_, ?_, ?_, hCenter⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hx.2
    have hLower : R ≤ vertexRadius x := hi.symm.trans_le (abs_coordinate_le_vertexRadius x i)
    have hxRadius : vertexRadius x = R :=
      le_antisymm ((vertexRadius_le_iff x R).mpr hx.1) hLower
    have hp : 0 < vertexRadius x := hxRadius.symm ▸ hRpos
    simp only [Q, dite_eq_left hp]
    rw [collarLabel_outer F hN _ hxRadius]
    congr 1
    funext i
    exact roundedProjection_outer hL (by omega) (radialVertex x hp) hxRadius i
  · intro x y hx hy hxy
    have hNonneg : 0 ≤ (2 * d : ℕ) * δ + ε := by positivity
    have hX := (vertexRadius_le_iff x R).mpr hx
    have hY := (vertexRadius_le_iff y R).mpr hy
    by_cases hxs : R ≤ 2 * vertexRadius x
    · have hxp : 0 < vertexRadius x := by omega
      have hyp : 0 < vertexRadius y := by
        by_contra! h
        have hy0 := zero_of_vertexRadius_nonpos y h
        have hx1 : vertexRadius x ≤ 1 := (vertexRadius_le_iff x 1).mpr
          (fun i => by simpa [hy0] using hxy i)
        omega
      simp only [Q, dite_eq_left hxp, dite_eq_left hyp]
      exact dist_collarLabel_le_of_pos_radius hL hM hN F hδ hε hAxis hVertical hX hY hxs hxy
    · by_cases hys : R ≤ 2 * vertexRadius y
      · have hyp : 0 < vertexRadius y := by omega
        have hxy' : CoordinatewiseClose y x := fun i => by simpa [abs_sub_comm] using hxy i
        have hxp : 0 < vertexRadius x := by
          by_contra! h
          have hx0 := zero_of_vertexRadius_nonpos x h
          have hy1 : vertexRadius y ≤ 1 := (vertexRadius_le_iff y 1).mpr
            (fun i => by simpa [hx0] using hxy' i)
          omega
        rw [dist_comm]
        simp only [Q, dite_eq_left hyp, dite_eq_left hxp]
        exact dist_collarLabel_le_of_pos_radius hL hM hN F hδ hε hAxis hVertical hY hX hys hxy'
      · rw [hCenter x (by omega), hCenter y (by omega), dist_self]
        exact hNonneg
  · intro x hx
    by_cases h : 0 < vertexRadius x
    · simp only [Q, dite_eq_left h]
      exact collarLabel_property F P hL.le hN hP (radialVertex x h) ((vertexRadius_le_iff x R).mpr hx)
    · simpa only [Q, dite_eq_right h] using ha

/-- Whole-cell refinement in dimension at least two. -/
theorem exists_cubical_refinement_of_splice_stages {d : ℕ} (_hd : 0 < d) {L M N : ℤ}
    (hL : 0 < L) (hM : 8 ≤ M) (hN : 0 ≤ N) (hR : 2 * N + 2 ≤ M * L)
    {Y : Type*} [PseudoMetricSpace Y] (F : ℤ → Vertex d → Y) (a : Y)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hAxis : ∀ t {z w}, 0 ≤ t → t ≤ N → OnBoundary L z → OnBoundary L w →
      AxisAdjacent z w → dist (F t z) (F t w) ≤ δ)
    (hVertical : ∀ t z, 0 ≤ t → t < N → OnBoundary L z → dist (F t z) (F (t + 1) z) ≤ ε)
    (hFinal : ∀ z, OnBoundary L z → F N z = a)
    (P : Y → Prop) (hP : ∀ t z, 0 ≤ t → t ≤ N → OnBoundary L z → P (F t z)) (ha : P a) :
    ∃ Q : Vertex d → Y,
      (∀ x, OnBoundary (M * L) x → Q x = F 0 (fun i => ⌊(x i : ℝ) / M⌋)) ∧
      (∀ x y, InCube (M * L) x → InCube (M * L) y → CoordinatewiseClose x y →
        dist (Q x) (Q y) ≤ (2 * d : ℕ) * δ + ε) ∧
      (∀ x, InCube (M * L) x → P (Q x)) ∧
      ∀ x, 2 * vertexRadius x ≤ M * L → Q x = a :=
  exists_cubical_refinement_of_splice_stages_all_dimensions hL hM hN hR F a hδ hε
    hAxis hVertical hFinal P hP ha

end MinMax.CubicalCollar
