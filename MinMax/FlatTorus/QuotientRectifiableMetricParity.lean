import MinMax.FlatTorus.QuotientInvariantMetricCurrentSheets
import MinMax.FlatTorus.QuotientRegularCarrierProjection
import MinMax.FlatTorus.TorusAmbientCyclesRectifiable
import MinMax.FlatTorus.AffineRectifiableCurrentPush

/-! # Parity of relative rectifiable metric actions -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A finite sum of rectifiable torus measures has odd carrier given by the
pointwise parity of the summands' odd carriers. -/
theorem TorusIntegerRectifiableOne.exists_finite_sum_with_oddCarrier {J : Type*}
    (s : Finset J) (R : J → TorusIntegerRectifiableOne basis) :
    ∃ Q : TorusIntegerRectifiableOne basis,
      Q.toVectorMeasure = ∑ j ∈ s, (R j).toVectorMeasure ∧
      Q.oddCarrier = finiteParityCarrier s (fun j => (R j).oddCarrier) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨S, _⟩ := (0 : torusIntegerRectifiableOneMeasures basis).property
    let Q := S.restrict ∅ MeasurableSet.empty
    refine ⟨Q, ?_, ?_⟩
    · simp [Q]
    · ext x
      simp [Q, TorusIntegerRectifiableOne.restrict, TorusIntegerRectifiableOne.oddCarrier,
        oddMultiplicityCarrier]
  | insert j s hj ih =>
    obtain ⟨S, hS, hOdd⟩ := ih
    obtain ⟨Q, hQ, hQOdd, _⟩ := (R j).exists_add S
    refine ⟨Q, ?_, ?_⟩
    · rw [hQ, hS, Finset.sum_insert hj]
    · rw [hQOdd, hOdd, finiteParityCarrier_insert _ _ hj]

namespace AffineTorusAction

variable {G : Type*} [Group G] [Fintype G] (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- If the signed rectifiable action of a torus representative is invisible
on the relative quotient tests, its projected mod-two class is zero. The
affine representatives carry the ordinary pushforward and its odd carrier. -/
theorem projectRelative_modTwoClass_eq_zero_of_relativeMetricVanishing_of_affineRepresentatives
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R : TorusIntegerRectifiableOne basis) (Q : G → TorusIntegerRectifiableOne basis)
    (hQ : ∀ g, (Q g).toVectorMeasure = A.pushVectorMeasure g R.toVectorMeasure)
    (hOdd : ∀ g, (Q g).oddCarrier = (A.smulHomeomorph g) '' R.oddCarrier) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ f π : LipschitzTest (TorusOrbit G basis), (∀ y ∈ A.quotientMirrorLocus, f y = 0) →
      (A.quotientRectifiableMetricOneCurrent R).action f π = 0) →
    A.projectRelativePolyhedralOneCompletion R.modTwoClass = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hInvisible
  obtain ⟨S, hS, hSOdd⟩ := TorusIntegerRectifiableOne.exists_finite_sum_with_oddCarrier Finset.univ Q
  have hInv (g : G) : A.pushVectorMeasure g S.toVectorMeasure = S.toVectorMeasure := by
    rw [hS, map_sum]
    simp only [hQ, ← A.pushVectorMeasure_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun k => A.pushVectorMeasure k R.toVectorMeasure)
  have hSum : S.metricOneCurrent.action = ∑ g, (Q g).metricOneCurrent.action := by
    have hClass : S.toRectifiableMeasure = ∑ g, (Q g).toRectifiableMeasure := by
      apply Subtype.ext
      change (torusIntegerRectifiableOneMeasures basis).subtype S.toRectifiableMeasure =
        (torusIntegerRectifiableOneMeasures basis).subtype (∑ g, (Q g).toRectifiableMeasure)
      rw [map_sum]
      exact hS
    simpa only [map_sum, torusRectifiableToMetricAction_of_presentation] using
      congrArg (torusRectifiableToMetricAction basis) hClass
  let q := torusOrbitProjection G basis
  have hRelative (f π : LipschitzTest (TorusOrbit G basis)) (hf : ∀ y ∈ A.quotientMirrorLocus, f y = 0) :
      (A.quotientRectifiableMetricOneCurrent S).action f π = 0 := by
    let F := f.comp q A.lipschitzWith_orbitProjection
    let P := π.comp q A.lipschitzWith_orbitProjection
    have hSummand (g : G) : (Q g).metricOneCurrent.action F P = 0 := by
      rw [← A.metricOneCurrent_pushMetricOneCurrent_action_eq g R (Q g) (hQ g)]
      change R.metricOneCurrent.action (F.comp (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g))
        (P.comp (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g)) = 0
      have hF : F.comp (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g) =ᵐ[(R.metricOneCurrent.control : Measure (Torus basis))] F :=
        Filter.Eventually.of_forall fun x => congrArg f.toFun (A.torusOrbitProjection_affine g x)
      rw [R.metricOneCurrent.action_eq_of_ae_coefficient hF]
      rw [R.metricOneCurrent.action_eq_of_eqOn_open_coordinate F (ρ := P) isOpen_univ
        (fun _ _ => trivial) (fun x _ => congrArg π.toFun (A.torusOrbitProjection_affine g x))]
      exact hInvisible f π hf
    change S.metricOneCurrent.action F P = 0
    rw [hSum, Finset.sum_apply, Finset.sum_apply]
    simp only [hSummand, Finset.sum_const_zero]
  have hReg := A.variation_regular_eq_zero_of_relative_metric_vanishing S hInv hRelative
  obtain ⟨T, hT, hClass, hFiber⟩ := A.exists_quotientRegularCarrierClass_of_projectedCarrier hEffective
    R.oddCarrier R.measurableSet_oddCarrier R.length_oddCarrier_lt_top R.modTwoClass_spec
  let μ := (μH[1] : Measure (Torus basis))
  let E := q ⁻¹' A.regularOrbitLocus
  have hE : MeasurableSet E := A.isOpen_regularOrbitLocus.measurableSet.preimage
    (continuous_torusOrbitProjection G basis).measurable
  have hPreimage : μ (q ⁻¹' T) = 0 := by
    rw [hFiber, ← show S.oddCarrier = finiteParityCarrier Finset.univ (fun g : G => (A.smulHomeomorph g) '' R.oddCarrier)
      from by simpa only [hOdd] using hSOdd, inter_comm, ← Measure.restrict_apply hE]
    exact le_antisymm ((S.restrict_oddCarrier_le_variation E).trans_eq hReg) zero_le
  have hLength : (μH[1] : Measure (TorusOrbit G basis)) T = 0 := by
    have hImage : q '' (q ⁻¹' T) = T := Set.image_preimage_eq T Quotient.mk''_surjective
    have h := A.lipschitzWith_orbitProjection.hausdorffMeasure_image_le (d := 1) zero_le_one (q ⁻¹' T)
    change (μH[1] : Measure (TorusOrbit G basis)) (q '' (q ⁻¹' T)) ≤ _ at h
    simpa only [hImage, show (μH[1] : Measure (Torus basis)) (q ⁻¹' T) = 0 from hPreimage,
      mul_zero, nonpos_iff_eq_zero] using h
  have hMass := hClass.massBound A hT
  rw [hLength, ENNReal.toReal_zero] at hMass
  exact norm_eq_zero.mp (le_antisymm (A.norm_le_of_hasRelativePolyhedralMassBound _ hMass) (norm_nonneg _))

/-- Relative invisibility of the intrinsic pushforward forces the projected
mod-two rectifiable class to vanish. -/
theorem projectRelative_modTwoClass_eq_zero_of_relativeMetricVanishing
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ f π : LipschitzTest (TorusOrbit G basis), (∀ y ∈ A.quotientMirrorLocus, f y = 0) →
      (A.quotientRectifiableMetricOneCurrent R).action f π = 0) →
    A.projectRelativePolyhedralOneCompletion R.modTwoClass = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  choose Q hQ hOdd using fun g => A.exists_integerRectifiableOne_push g R
  exact A.projectRelative_modTwoClass_eq_zero_of_relativeMetricVanishing_of_affineRepresentatives
    hEffective R Q hQ hOdd

end AffineTorusAction

end MinMax.FlatTorus
