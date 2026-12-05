import MinMax.FlatTorus.MetricCurrentAtomlessControl
import MinMax.FlatTorus.QuotientConePoints
import MinMax.FlatTorus.QuotientRegularArcDecomposition
import MinMax.FlatTorus.QuotientRelativeMetricPolyhedralDescent

/-! # Relative action of the regular part of an intrinsic quotient current -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

omit [Finite G] in
/-- Mirrors are disjoint from the regular orbit locus. -/
theorem quotientMirrorLocus_subset_compl_regularOrbitLocus :
    letI := A.torusMulAction
    A.quotientMirrorLocus ⊆ A.regularOrbitLocusᶜ := by
  let _ := A.torusMulAction
  rintro _ ⟨x, ⟨g, hDet, hFix⟩, rfl⟩ hReg
  have hg : g ∈ MulAction.stabilizer G x := hFix
  rw [A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus x hReg, Subgroup.mem_bot] at hg
  subst g
  rw [map_one] at hDet
  change LinearMap.det (1 : Plane →ₗ[ℝ] Plane) < 0 at hDet
  norm_num at hDet

/-- The singular part of an arbitrary intrinsic one-current has the same
action as its mirror restriction. Isolated cone points carry no
one-current action, even if the control has atoms there. -/
theorem intrinsicCurrent_action_eq_regular_add_mirror
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : MetricOneCurrent (TorusOrbit G basis)) (f π : LipschitzTest (TorusOrbit G basis)),
      T.action f π = (T.restrictBorel A.regularOrbitLocus A.isOpen_regularOrbitLocus.measurableSet).action f π +
        (T.restrictBorel A.quotientMirrorLocus A.isClosed_quotientMirrorLocus.measurableSet).action f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T f π
  have hR := A.isOpen_regularOrbitLocus.measurableSet
  have hM := A.isClosed_quotientMirrorLocus.measurableSet
  have hC := (A.finite_quotientConeLocus hEffective).countable
  have hSplit : A.quotientMirrorLocus ∪ A.quotientConeLocus = A.regularOrbitLocusᶜ := by
    rw [quotientConeLocus, union_sdiff_self, union_eq_right.mpr A.quotientMirrorLocus_subset_compl_regularOrbitLocus]
  have hDis : Disjoint A.quotientMirrorLocus A.quotientConeLocus :=
    disjoint_left.mpr fun _ hm hc => hc.2 hm
  have hSing := T.restrictBorel_disjoint_union_action hM hC.measurableSet hDis f π
  rw [T.restrictBorel_countable_action_eq_zero hC, add_zero] at hSing
  have hSame (D : Set (TorusOrbit G basis)) (hD : MeasurableSet D)
      (h : D = A.regularOrbitLocusᶜ) :
      (T.restrictBorel D hD).action f π = (T.restrictBorel A.regularOrbitLocusᶜ hR.compl).action f π := by
    subst D
    rfl
  exact (T.action_eq_restrictBorel_add_compl hR f π).trans
    (congrArg (_ + ·) ((hSame _ _ hSplit).symm.trans hSing))

/-- Regular restriction preserves both the relative one-current action and
the boundary on scalar tests vanishing on the mirrors. -/
theorem intrinsicCurrent_regular_part_relative_actions
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ T : MetricOneCurrent (TorusOrbit G basis),
      (∀ f π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest f →
        T.action f π = (T.restrictBorel A.regularOrbitLocus A.isOpen_regularOrbitLocus.measurableSet).action f π) ∧
      ∀ π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest π →
        T.action (LipschitzTest.const 1) π =
          (T.restrictBorel A.regularOrbitLocus A.isOpen_regularOrbitLocus.measurableSet).action
            (LipschitzTest.const 1) π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T
  let hM := A.isClosed_quotientMirrorLocus.measurableSet
  have hMirrorZero (f : LipschitzTest (TorusOrbit G basis))
      (hf : ∀ y ∈ A.quotientMirrorLocus, f y = 0) (π : LipschitzTest (TorusOrbit G basis)) :
      (T.restrictBorel A.quotientMirrorLocus hM).action f π = 0 :=
    T.restrictBorel_action_eq_zero_of_coefficient hM f π hf
  refine ⟨fun f π hf => ?_, fun π hπ => ?_⟩
  · rw [A.intrinsicCurrent_action_eq_regular_add_mirror hEffective T f π,
      hMirrorZero f hf π, add_zero]
  · rw [A.intrinsicCurrent_action_eq_regular_add_mirror hEffective T (LipschitzTest.const 1) π,
      (T.restrictBorel A.quotientMirrorLocus hM).boundary_eq_zero_on_relative_test
        A.quotientMirrorLocus hMirrorZero π hπ, add_zero]

end MinMax.FlatTorus.AffineTorusAction
