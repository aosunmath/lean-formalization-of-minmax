import MinMax.FlatTorus.QuotientRelativeAmbientProjection
import MinMax.FlatTorus.TorusAmbientMassAlgebra

/-! # Relaxed mass and relative projection -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set Topology UniformSpace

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

end MinMax.FlatTorus.AffineTorusAction
