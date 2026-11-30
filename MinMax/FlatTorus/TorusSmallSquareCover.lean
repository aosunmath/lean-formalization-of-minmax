import MinMax.FlatTorus.PlanarDyadicSquares
import MinMax.FlatTorus.PlanarBoxRestriction
import MinMax.FlatTorus.TorusPlanarDensityCharts
import MinMax.FlatTorus.QuotientPerimeterPlanarSheets

/-!
# Finite torus covers by small squares

For any positive side length, interiors of projected squares cover the
torus. A finite subcover also gives a cover by the half-open squares.
-/

namespace MinMax.FlatTorus

open Metric Set

variable {basis : LatticeBasis}

private noncomputable def squareLowerCorner (x : Plane) (r : ℝ) : Plane :=
  WithLp.toLp 2 (fun i => x i - r / 2)

/-- A torus ball of radius `r` is contained in the image of a square of
side `2 * r`. The square is centered at any lift of the ball's center. -/
theorem exists_ball_subset_torusDyadicSquare (q : Torus basis) (r : ℝ) :
    ∃ o : Plane, ball q r ⊆ (fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o (2 * r) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨squareLowerCorner x (2 * r), ?_⟩
  rw [← image_ball_torusProjection x r]
  apply image_mono
  intro p hp i
  have hDist : ‖p - x‖ < r := by simpa only [mem_ball, dist_eq_norm] using hp
  have hCoord : |p i - x i| < r := by
    have h := PiLp.norm_apply_le (p - x) i
    change ‖p i - x i‖ ≤ ‖p - x‖ at h
    exact (Real.norm_eq_abs _ ▸ h).trans_lt hDist
  obtain ⟨hl, hu⟩ := abs_lt.mp hCoord
  change x i - 2 * r / 2 ≤ p i ∧ p i < x i - 2 * r / 2 + 2 * r
  exact ⟨by linarith, by linarith⟩

/-- Finitely many projected half-open squares of the given side length
cover a flat torus. -/
theorem exists_finite_torusDyadicSquare_cover (basis : LatticeBasis) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset Plane, (⋃ o ∈ s, (fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o r) =
      univ := by
  classical
  let π (p : Plane) := (p : Torus basis)
  let O (o : Plane) := planarOpenBox (o 0) (o 0 + r) (o 1) (o 1 + r)
  have hOpen (o : Plane) : IsOpen (π '' O o) := by
    apply QuotientAddGroup.isOpenMap_coe
    change IsOpen {p : Plane | o 0 < p 0 ∧ p 0 < o 0 + r ∧ o 1 < p 1 ∧ p 1 < o 1 + r}
    let e (i : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    exact (isOpen_lt continuous_const (e 0).continuous).inter
      ((isOpen_lt (e 0).continuous continuous_const).inter
        ((isOpen_lt continuous_const (e 1).continuous).inter
          (isOpen_lt (e 1).continuous continuous_const)))
  have hIn (o : Plane) : O o ⊆ planarDyadicSquare o r := by
    intro p hp i
    change o 0 < p 0 ∧ p 0 < o 0 + r ∧ o 1 < p 1 ∧ p 1 < o 1 + r at hp
    fin_cases i
    · exact ⟨hp.1.le, hp.2.1⟩
    · exact ⟨hp.2.2.1.le, hp.2.2.2⟩
  have hCover : (univ : Set (Torus basis)) ⊆ ⋃ o, π '' O o := by
    intro q _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine mem_iUnion.mpr ⟨squareLowerCorner x r, mem_image_of_mem π ?_⟩
    change (x 0 - r / 2 < x 0 ∧ x 0 < x 0 - r / 2 + r ∧
      x 1 - r / 2 < x 1 ∧ x 1 < x 1 - r / 2 + r)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun o => π '' O o) hOpen hCover
  refine ⟨s, univ_subset_iff.mp (hs.trans ?_)⟩
  intro q hq
  obtain ⟨o, ho⟩ := mem_iUnion.mp hq
  obtain ⟨hos, hqo⟩ := mem_iUnion.mp ho
  exact mem_iUnion.mpr ⟨o, mem_iUnion.mpr ⟨hos, image_mono (hIn o) hqo⟩⟩

end MinMax.FlatTorus
