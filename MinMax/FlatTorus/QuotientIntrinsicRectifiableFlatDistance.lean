import MinMax.FlatTorus.QuotientIntrinsicMixedFlatCosts
import MinMax.FlatTorus.QuotientIntrinsicRectifiableCycles
import MinMax.FlatTorus.QuotientIntrinsicRectifiableLift

/-! # Intrinsic relative flat distance with planar integer fillings -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set UniformSpace
open MinMax.MetricCurrent
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Intrinsic signed one-currents with integer coordinates and rectifiable control. -/
abbrev IntrinsicRectifiableOne : letI := A.torusMulAction; letI := A.orbitMetric; Type := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact {T : MetricOneCurrent (TorusOrbit G basis) // T.IsIntegerRectifiable}

/-- Flat distance of intrinsic one-current test actions modulo doubles and
mirrors. Both rectifiable terms are intrinsic, and area terms are planar
integer sheet fillings. -/
noncomputable def intrinsicRectifiableFlatDist (T U : A.IntrinsicRectifiableOne) : ℝ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact sInf (A.relativeIntrinsicMixedActionCosts (fun f π => T.val.action f.val π - U.val.action f.val π)
    {S | S.IsIntegerRectifiable})

/-- Relative signed action determines a formal mod-two class, independent
of which rectifiable torus representative is chosen. -/
noncomputable def intrinsicRectifiableRelativeClass
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T : A.IntrinsicRectifiableOne) : Completion A.RelativePolyhedralOneChains := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact A.projectRelativePolyhedralOneCompletion
    (A.exists_relative_rectifiable_lift_of_integerRectifiable hEffective T.val T.property).choose.modTwoClass

theorem intrinsicRectifiableRelativeClass_eq_of_lift
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T : A.IntrinsicRectifiableOne) (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ f π, A.IsRelativeCoefficientTest f → T.val.action f π = (A.quotientRectifiableMetricOneCurrent R).action f π) →
    A.intrinsicRectifiableRelativeClass hEffective T = A.projectRelativePolyhedralOneCompletion R.modTwoClass := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hR
  let h := A.exists_relative_rectifiable_lift_of_integerRectifiable hEffective T.val T.property
  exact A.projected_relative_class_eq_of_relative_action_eq hEffective h.choose R
    (fun f π hf => (h.choose_spec.2.1 f π hf).symm.trans (hR f π hf))

/-- The projected and intrinsic cost infima agree when all independent
integer-rectifiable one-currents are allowed in both intrinsic terms. -/
theorem sInf_relativeIntrinsicMixedFlatCosts_eq_projected_integerRectifiable
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (P : TorusIntegerFlatPresentation basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    sInf (A.relativeIntrinsicMixedFlatCosts P {T | T.IsIntegerRectifiable}) =
      sInf (A.relativeProjectedMixedFlatCosts P) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  apply A.sInf_relativeIntrinsicMixedFlatCosts_eq_projected hEffective
  · intro T hT
    obtain ⟨R, hMass, hAction, _⟩ := A.exists_relative_rectifiable_lift_of_integerRectifiable hEffective T hT
    exact ⟨R, ENNReal.toReal_mono (measure_ne_top _ _) (hMass.trans (measure_mono (subset_univ _))),
      fun f π hf => (hAction f π hf).symm⟩
  · exact A.exists_relative_intrinsic_integerRectifiable_of_projected hEffective

/-- The intrinsic cost induces exactly the flat distance of the relative
polyhedral completion on rectifiable classes. -/
theorem intrinsicRectifiableFlatDist_eq_dist
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T U : A.IntrinsicRectifiableOne) :
    A.intrinsicRectifiableFlatDist T U =
      dist (A.intrinsicRectifiableRelativeClass hEffective T) (A.intrinsicRectifiableRelativeClass hEffective U) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.relativeProjectedNormalFlatGroup hEffective
  obtain ⟨R, _, hR, _⟩ := A.exists_relative_rectifiable_lift_of_integerRectifiable hEffective T.val T.property
  obtain ⟨S, _, hS, _⟩ := A.exists_relative_rectifiable_lift_of_integerRectifiable hEffective U.val U.property
  let P : TorusIntegerFlatPresentation basis := (R.toRectifiableMeasure, 0) - (S.toRectifiableMeasure, 0)
  have hArea : A.quotientMetricAreaAction (0 : Lp ℝ 1 (latticeArea basis)) = 0 := by
    funext f π ρ
    unfold quotientMetricAreaAction
    exact torusDensityCurrentAction_zero _ _ _
  have hDiff : (fun (f : {f : LipschitzTest (TorusOrbit G basis) // A.IsRelativeCoefficientTest f}) π =>
      T.val.action f.val π - U.val.action f.val π) = A.relativeProjectedMixedAction P := by
    dsimp only [P]
    rw [map_sub]
    funext f π
    simp only [Pi.sub_apply, A.relativeProjectedMixedAction_apply, ZeroMemClass.coe_zero,
      hArea, Pi.zero_apply, add_zero, hR f.val π f.property, hS f.val π f.property]
  unfold intrinsicRectifiableFlatDist
  rw [hDiff]
  change sInf (A.relativeIntrinsicMixedFlatCosts P {W | W.IsIntegerRectifiable}) = _
  rw [A.sInf_relativeIntrinsicMixedFlatCosts_eq_projected_integerRectifiable hEffective,
    A.sInf_relativeProjectedMixedFlatCosts_sub_eq_dist hEffective R S,
    A.intrinsicRectifiableRelativeClass_eq_of_lift hEffective T R hR,
    A.intrinsicRectifiableRelativeClass_eq_of_lift hEffective U S hS,
    ← (A.isometry_relativeProjectedRectifiableMetricToCompletion hEffective).dist_eq,
    A.relativeProjectedRectifiableMetricToCompletion_class, A.relativeProjectedRectifiableMetricToCompletion_class]

end MinMax.FlatTorus.AffineTorusAction
