import MinMax.FlatTorus.QuotientIntrinsicAreaCurrentRepresentation
import MinMax.FlatTorus.QuotientMetricCurrentFlatCosts
import MinMax.FlatTorus.QuotientIntrinsicMetricCycleEquivalence

/-! # Intrinsic metric flat topology of finite-mass relative quotient cycles -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The flat-cost infimum over independent intrinsic metric two-currents
equals the planar infimum on every relative test-pair action. -/
theorem sInf_relativeMetricCurrentMixedActionCosts_eq_planar
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ a, sInf (A.relativeMetricCurrentMixedActionCosts a) =
      sInf (A.relativeIntrinsicMixedActionCosts a {T | T.IsIntegerRectifiable}) :=
  A.sInf_relativeMetricCurrentMixedActionCosts_eq_planar_of_realization hEffective
    (A.exists_integerRectifiable_areaCurrent_of_regularPlanarFilling hEffective)

/-- The intrinsic metric flat distance on two signed integer-rectifiable
one-currents, allowing arbitrary intrinsic integer-rectifiable fillings. -/
noncomputable def intrinsicRectifiableMetricFlatDist (T U : A.IntrinsicRectifiableOne) : ℝ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact sInf (A.relativeMetricCurrentMixedActionCosts (fun f π => T.val.action f.val π - U.val.action f.val π))

theorem intrinsicRectifiableMetricFlatDist_eq_dist
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T U : A.IntrinsicRectifiableOne) :
    A.intrinsicRectifiableMetricFlatDist T U =
      dist (A.intrinsicRectifiableRelativeClass hEffective T) (A.intrinsicRectifiableRelativeClass hEffective U) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  rw [intrinsicRectifiableMetricFlatDist, A.sInf_relativeMetricCurrentMixedActionCosts_eq_planar hEffective]
  exact A.intrinsicRectifiableFlatDist_eq_dist hEffective T U

/-- The metric on the verified relative cycle space is the cost obtained
from intrinsic integer-rectifiable remainders, fillings, and doubles. -/
theorem intrinsicRelativeMetricCycles_dist_mk
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T U : A.IntrinsicRelativeCycleRepresentative) :
    letI := A.intrinsicRelativeCyclePseudoMetric hEffective
    dist (SeparationQuotient.mk T) (SeparationQuotient.mk U) = A.intrinsicRectifiableMetricFlatDist T.val U.val := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  change A.intrinsicRectifiableFlatDist T.val U.val = A.intrinsicRectifiableMetricFlatDist T.val U.val
  rw [A.intrinsicRectifiableFlatDist_eq_dist hEffective, A.intrinsicRectifiableMetricFlatDist_eq_dist hEffective]

end MinMax.FlatTorus.AffineTorusAction
