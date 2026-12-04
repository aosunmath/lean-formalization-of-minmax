import MinMax.FlatTorus.QuotientRelativeAmbientProjection
import MinMax.FlatTorus.TorusAmbientMassAlgebra

/-! # Relaxed mass and relative projection -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Metric Set Topology UniformSpace

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A real upper bound on relative mass, obtained by relaxing the length of
oriented polyhedral lifts in the relative flat metric. -/
def HasRelativePolyhedralMassBound (x : Completion A.RelativePolyhedralOneChains) (B : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ U : torusPolyhedralOneChains basis,
    dist (A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis U) :
      Completion A.RelativePolyhedralOneChains) x < ε ∧ U.val.variation.real univ < B + ε

/-- Projecting an ambient flat chain to the relative completion cannot
increase its relaxed mass. -/
theorem hasRelativePolyhedralMassBound_project {x : TorusAmbientFlatChains basis} {B : ℝ}
    (hx : HasTorusAmbientMassBound x B) :
    A.HasRelativePolyhedralMassBound (A.projectRelativePolyhedralOneCompletion x) B := by
  intro ε hε
  obtain ⟨U, hDist, hMass⟩ := hx ε hε
  refine ⟨U, ?_, hMass⟩
  rw [← A.projectRelativePolyhedralOneCompletion_coe]
  apply lt_of_le_of_lt _ hDist
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact A.norm_projectRelativePolyhedralOneCompletion_le _

/-- The relative flat norm is bounded by the relaxed length. -/
theorem norm_le_of_hasRelativePolyhedralMassBound (x : Completion A.RelativePolyhedralOneChains)
    {B : ℝ} (hB : A.HasRelativePolyhedralMassBound x B) : ‖x‖ ≤ B := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨U, hD, hU⟩ := hB (ε / 2) (half_pos hε)
  let p := A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis U)
  have hP : ‖p‖ ≤ U.val.variation.real univ := by
    apply A.norm_relativePolyhedralOne_le_flatCost p
    refine ⟨U, 0, by simp [p], ?_⟩
    change _ = _ + ‖(0 : Lp ℝ 1 (latticeArea basis))‖
    rw [norm_zero, add_zero]
  have hDist : dist x (p : Completion A.RelativePolyhedralOneChains) ≤ ε / 2 := by
    rw [dist_comm]
    exact hD.le
  have h := norm_le_norm_add_const_of_dist_le hDist
  rw [Completion.norm_coe] at h
  linarith only [h, hP, hU]

/-- Relative mass bounds are lower semicontinuous for flat convergence. -/
theorem hasRelativePolyhedralMassBound_of_tendsto
    {x : Completion A.RelativePolyhedralOneChains} {B : ℝ}
    {u : ℕ → Completion A.RelativePolyhedralOneChains} {b : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 B))
    (hBound : ∀ n, A.HasRelativePolyhedralMassBound (u n) (b n)) :
    A.HasRelativePolyhedralMassBound x B := by
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  have hNear := Metric.tendsto_nhds.mp hu (ε / 2) hδ
  have hCap : ∀ᶠ n in atTop, b n < B + ε / 2 := hb.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))
  obtain ⟨n, hn, hn'⟩ := (hNear.and hCap).exists
  obtain ⟨U, hU, hMass⟩ := hBound n (ε / 2) hδ
  refine ⟨U, ?_, by linarith only [hMass, hn']⟩
  have hTriangle := dist_triangle
    (A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis U) : Completion A.RelativePolyhedralOneChains)
    (u n) x
  linarith only [hU, hn, hTriangle]

end MinMax.FlatTorus.AffineTorusAction
