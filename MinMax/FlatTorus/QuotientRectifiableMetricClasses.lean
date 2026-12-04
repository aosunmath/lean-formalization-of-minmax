import MinMax.FlatTorus.QuotientRectifiableMetricParity
import MinMax.FlatTorus.QuotientMetricRegularCarrier
import MinMax.FlatTorus.QuotientRelativeMetricPolyhedralDescent
import MinMax.FlatTorus.TorusPolyhedralMetricAction

/-! # Projected rectifiable relative metric classes -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory UniformSpace
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The additive action of a projected rectifiable torus measure on the
scalar Lipschitz test pairs of the quotient. -/
noncomputable def quotientRectifiableToMetricAction :
    letI := A.torusMulAction
    letI := A.orbitMetric
    torusIntegerRectifiableOneMeasures basis →+ A.QuotientMetricTestPairAction :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  { toFun := fun R f π => torusRectifiableToMetricAction basis R
      (f.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
      (π.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
    map_zero' := by funext f π; simp only [map_zero, Pi.zero_apply]
    map_add' := fun R S => by funext f π; simp only [map_add, Pi.add_apply] }

@[simp] theorem quotientRectifiableToMetricAction_of_presentation (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.quotientRectifiableToMetricAction R.toRectifiableMeasure = (A.quotientRectifiableMetricOneCurrent R).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  funext f π
  exact congrFun (congrFun (torusRectifiableToMetricAction_of_presentation R) _) _

private noncomputable abbrev signedProjectedRectifiableMetricActions :
    letI := A.torusMulAction
    letI := A.orbitMetric
    AddSubgroup A.QuotientMetricTestPairAction :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  A.quotientRectifiableToMetricAction.range

/-- A signed projected rectifiable action on the quotient. -/
noncomputable abbrev SignedProjectedRectifiableMetricAction :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Type :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  A.signedProjectedRectifiableMetricActions

private noncomputable def relativeVanishingProjectedRectifiableMetricActions :
    letI := A.torusMulAction
    letI := A.orbitMetric
    AddSubgroup A.SignedProjectedRectifiableMetricAction :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  { carrier := {T | ∀ f, A.IsRelativeCoefficientTest f → ∀ π, T.val f π = 0}
    zero_mem' := fun _ _ _ => rfl
    add_mem' := by
      intro T S hT hS f hf π
      change T.val f π + S.val f π = 0
      rw [hT f hf π, hS f hf π, add_zero]
    neg_mem' := by
      intro T hT f hf π
      change -T.val f π = 0
      rw [hT f hf π, neg_zero] }

private noncomputable def projectedRectifiableMetricRelations :
    letI := A.torusMulAction
    letI := A.orbitMetric
    AddSubgroup A.SignedProjectedRectifiableMetricAction :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  (nsmulAddMonoidHom (2 : ℕ)).range ⊔ A.relativeVanishingProjectedRectifiableMetricActions

/-- Mod-two projected rectifiable actions relative to the quotient mirror. -/
noncomputable abbrev RelativeProjectedRectifiableMetricActions :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Type :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  A.SignedProjectedRectifiableMetricAction ⧸ A.projectedRectifiableMetricRelations

private noncomputable def projectRectifiableMeasureToRelativeCompletion :
    torusIntegerRectifiableOneMeasures basis →+ Completion A.RelativePolyhedralOneChains :=
  A.projectRelativePolyhedralOneCompletion.toAddMonoidHom.comp (torusIntegerRectifiableOneReduction basis)

variable (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)

include hEffective in
private theorem projectRectifiableMeasureToRelativeCompletion_eq_zero_of_tests
    (R : torusIntegerRectifiableOneMeasures basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ f, A.IsRelativeCoefficientTest f → ∀ π, A.quotientRectifiableToMetricAction R f π = 0) →
    A.projectRectifiableMeasureToRelativeCompletion R = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hR
  obtain ⟨P, hP⟩ := R.property
  have h : P.toRectifiableMeasure = R := Subtype.ext hP
  rw [← h] at hR ⊢
  simp only [A.quotientRectifiableToMetricAction_of_presentation] at hR
  change A.projectRelativePolyhedralOneCompletion (torusIntegerRectifiableOneReduction basis P.toRectifiableMeasure) = 0
  rw [torusIntegerRectifiableOneReduction_of_presentation]
  exact A.projectRelative_modTwoClass_eq_zero_of_relativeMetricVanishing hEffective P (fun f π hf => hR f hf π)

include hEffective in
private theorem ker_quotientRectifiableToMetricAction_rangeRestrict_le :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.quotientRectifiableToMetricAction.rangeRestrict.ker ≤
      A.projectRectifiableMeasureToRelativeCompletion.ker := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro R hR
  apply A.projectRectifiableMeasureToRelativeCompletion_eq_zero_of_tests hEffective R
  have hz : A.quotientRectifiableToMetricAction R = 0 := congrArg Subtype.val
    (show A.quotientRectifiableToMetricAction.rangeRestrict R = 0 from hR)
  intro f _ π
  rw [hz]
  rfl

private noncomputable def signedProjectedRectifiableMetricToCompletion :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.SignedProjectedRectifiableMetricAction →+ Completion A.RelativePolyhedralOneChains := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let F : torusIntegerRectifiableOneMeasures basis →+ A.SignedProjectedRectifiableMetricAction :=
    A.quotientRectifiableToMetricAction.rangeRestrict
  have hF : Function.Surjective F := A.quotientRectifiableToMetricAction.rangeRestrict_surjective
  exact (QuotientAddGroup.lift F.ker A.projectRectifiableMeasureToRelativeCompletion
    (A.ker_quotientRectifiableToMetricAction_rangeRestrict_le hEffective)).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective F hF).symm.toAddMonoidHom

private theorem signedProjectedRectifiableMetricToCompletion_apply
    (R : torusIntegerRectifiableOneMeasures basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.signedProjectedRectifiableMetricToCompletion hEffective
      (A.quotientRectifiableToMetricAction.rangeRestrict R) =
      A.projectRectifiableMeasureToRelativeCompletion R := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let F : torusIntegerRectifiableOneMeasures basis →+ A.SignedProjectedRectifiableMetricAction :=
    A.quotientRectifiableToMetricAction.rangeRestrict
  let E := QuotientAddGroup.quotientKerEquivOfSurjective F A.quotientRectifiableToMetricAction.rangeRestrict_surjective
  have h : E (QuotientAddGroup.mk R) = F R := rfl
  have hE : E.symm (F R) = QuotientAddGroup.mk R := E.symm_apply_eq.mpr h
  exact congrArg (QuotientAddGroup.lift F.ker A.projectRectifiableMeasureToRelativeCompletion
    (A.ker_quotientRectifiableToMetricAction_rangeRestrict_le hEffective)) hE

omit [Fintype G] in
private theorem relativeCompletion_add_self (x : Completion A.RelativePolyhedralOneChains) : x + x = 0 := by
  refine Completion.induction_on x (isClosed_eq (continuous_id.add continuous_id) continuous_const) ?_
  intro c
  rw [← Completion.coe_add, A.add_self_relativePolyhedralOneChains, Completion.coe_zero]

include hEffective in
private theorem signedProjectedRectifiableMetricToCompletion_eq_zero_of_relativeVanishing :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativeVanishingProjectedRectifiableMetricActions ≤
      (A.signedProjectedRectifiableMetricToCompletion hEffective).ker := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T hT
  obtain ⟨R, hR⟩ := T.property
  have hRT : A.quotientRectifiableToMetricAction.rangeRestrict R = T := Subtype.ext hR
  have hT' : ∀ f, A.IsRelativeCoefficientTest f → ∀ π, T.val f π = 0 := hT
  have hR' : ∀ f, A.IsRelativeCoefficientTest f → ∀ π,
      A.quotientRectifiableToMetricAction R f π = 0 := fun f hf π => by
    rw [hR]
    exact hT' f hf π
  change A.signedProjectedRectifiableMetricToCompletion hEffective T = 0
  rw [← hRT, A.signedProjectedRectifiableMetricToCompletion_apply hEffective]
  exact A.projectRectifiableMeasureToRelativeCompletion_eq_zero_of_tests hEffective R hR'

/-- Metric equality, doubling and relative invisibility all descend to the
formal completed relative classes of projected rectifiable currents. -/
noncomputable def relativeProjectedRectifiableMetricToCompletion :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.RelativeProjectedRectifiableMetricActions →+ Completion A.RelativePolyhedralOneChains := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let F := A.signedProjectedRectifiableMetricToCompletion hEffective
  apply QuotientAddGroup.lift A.projectedRectifiableMetricRelations F
  apply sup_le
  · intro T hT
    obtain ⟨H, hH⟩ := hT
    have hEq : (2 : ℕ) • H = T := hH
    have hZero : F ((2 : ℕ) • H) = 0 := by
      rw [map_nsmul, two_nsmul, A.relativeCompletion_add_self]
    exact (congrArg F hEq).symm.trans hZero
  · exact A.signedProjectedRectifiableMetricToCompletion_eq_zero_of_relativeVanishing hEffective

/-- Send a signed rectifiable torus vector measure to its mod-two projected
relative action class. -/
noncomputable def torusRectifiableToRelativeProjectedMetric :
    letI := A.torusMulAction
    letI := A.orbitMetric
    torusIntegerRectifiableOneMeasures basis →+ A.RelativeProjectedRectifiableMetricActions :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  (QuotientAddGroup.mk' A.projectedRectifiableMetricRelations).comp
    A.quotientRectifiableToMetricAction.rangeRestrict

/-- The relative metric class of the intrinsic pushforward of a rectifiable
torus current. -/
noncomputable def relativeProjectedRectifiableMetricClass (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.RelativeProjectedRectifiableMetricActions :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  A.torusRectifiableToRelativeProjectedMetric R.toRectifiableMeasure

@[simp] theorem torusRectifiableToRelativeProjectedMetric_of_presentation (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.torusRectifiableToRelativeProjectedMetric R.toRectifiableMeasure =
      A.relativeProjectedRectifiableMetricClass R := rfl

/-- Every class has a signed rectifiable torus presentation. -/
theorem exists_relativeProjectedRectifiableMetricClass_presentation :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ T : A.RelativeProjectedRectifiableMetricActions,
      ∃ R : TorusIntegerRectifiableOne basis, A.relativeProjectedRectifiableMetricClass R = T := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective T
  obtain ⟨r, hr⟩ := t.property
  obtain ⟨R, hR⟩ := r.property
  have h : R.toRectifiableMeasure = r := Subtype.ext hR
  refine ⟨R, ?_⟩
  change QuotientAddGroup.mk (A.quotientRectifiableToMetricAction.rangeRestrict R.toRectifiableMeasure) = _
  rw [h]
  exact congrArg QuotientAddGroup.mk (Subtype.ext hr)

/-- Addition of projected rectifiable classes can be tested on relative
Lipschitz pairs. -/
theorem relativeProjectedRectifiableMetricClass_eq_add_of_relativeTests
    (T R S : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ f π, A.IsRelativeCoefficientTest f →
      (A.quotientRectifiableMetricOneCurrent T).action f π =
        (A.quotientRectifiableMetricOneCurrent R).action f π +
          (A.quotientRectifiableMetricOneCurrent S).action f π) →
    A.relativeProjectedRectifiableMetricClass T =
      A.relativeProjectedRectifiableMetricClass R + A.relativeProjectedRectifiableMetricClass S := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro h
  let F := A.quotientRectifiableToMetricAction.rangeRestrict
  let b : A.SignedProjectedRectifiableMetricAction :=
    F T.toRectifiableMeasure - (F R.toRectifiableMeasure + F S.toRectifiableMeasure)
  have hb : b ∈ A.relativeVanishingProjectedRectifiableMetricActions := by
    change ∀ f, A.IsRelativeCoefficientTest f → ∀ π, b.val f π = 0
    intro f hf π
    change A.quotientRectifiableToMetricAction T.toRectifiableMeasure f π -
      (A.quotientRectifiableToMetricAction R.toRectifiableMeasure f π +
        A.quotientRectifiableToMetricAction S.toRectifiableMeasure f π) = 0
    simp only [A.quotientRectifiableToMetricAction_of_presentation]
    exact sub_eq_zero.mpr (h f π hf)
  let m := QuotientAddGroup.mk' A.projectedRectifiableMetricRelations
  have hle : A.relativeVanishingProjectedRectifiableMetricActions ≤
      A.projectedRectifiableMetricRelations := le_sup_right
  have hz : m b = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (hle hb)
  change m (F T.toRectifiableMeasure) = m (F R.toRectifiableMeasure) + m (F S.toRectifiableMeasure)
  exact sub_eq_zero.mp (by simpa only [b, map_sub, map_add] using hz)

/-- A signed projected rectifiable action represents zero modulo two if it
agrees with a doubled action on every relative test. -/
theorem relativeProjectedRectifiableMetricClass_eq_zero_of_two_relativeTests
    (T R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ f π, A.IsRelativeCoefficientTest f →
      (A.quotientRectifiableMetricOneCurrent T).action f π =
        2 * (A.quotientRectifiableMetricOneCurrent R).action f π) →
    A.relativeProjectedRectifiableMetricClass T = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro h
  let F := A.quotientRectifiableToMetricAction.rangeRestrict
  let t := F T.toRectifiableMeasure
  let r := F R.toRectifiableMeasure
  have hVan : t - (2 : ℕ) • r ∈ A.relativeVanishingProjectedRectifiableMetricActions := by
    change ∀ f, A.IsRelativeCoefficientTest f → ∀ π, (t - (2 : ℕ) • r).val f π = 0
    intro f hf π
    change A.quotientRectifiableToMetricAction T.toRectifiableMeasure f π -
      (2 : ℕ) • A.quotientRectifiableToMetricAction R.toRectifiableMeasure f π = 0
    simp only [A.quotientRectifiableToMetricAction_of_presentation]
    rw [h f π hf, two_nsmul, two_mul, sub_self]
  change (QuotientAddGroup.mk' A.projectedRectifiableMetricRelations) t = 0
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply AddSubgroup.mem_sup.mpr
  exact ⟨(2 : ℕ) • r, ⟨r, rfl⟩, t - (2 : ℕ) • r, hVan, add_sub_cancel _ _⟩

@[simp] theorem relativeProjectedRectifiableMetricToCompletion_class (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativeProjectedRectifiableMetricToCompletion hEffective
      (A.relativeProjectedRectifiableMetricClass R) = A.projectRelativePolyhedralOneCompletion R.modTwoClass := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  change A.signedProjectedRectifiableMetricToCompletion hEffective
    (A.quotientRectifiableToMetricAction.rangeRestrict R.toRectifiableMeasure) = _
  rw [A.signedProjectedRectifiableMetricToCompletion_apply hEffective]
  change A.projectRelativePolyhedralOneCompletion (torusIntegerRectifiableOneReduction basis R.toRectifiableMeasure) = _
  rw [torusIntegerRectifiableOneReduction_of_presentation]

/-- Every finite-mass formal relative cycle is represented by a projected
relative rectifiable metric action. -/
theorem exists_relativeProjectedRectifiableMetric_of_finiteMassCycle
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles)
    {B : ℝ} (hB : A.HasRelativePolyhedralMassBound x B) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ T : A.RelativeProjectedRectifiableMetricActions,
      A.relativeProjectedRectifiableMetricToCompletion hEffective T = x := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨R, hR, _⟩ := A.exists_relativeCycle_rectifiableMetricRepresentative hEffective x hx hB
  exact ⟨A.relativeProjectedRectifiableMetricClass R,
    (A.relativeProjectedRectifiableMetricToCompletion_class hEffective R).trans hR⟩

private theorem orientedSegmentSumToMetricAction_eq_projectedRectifiable
    (S : OrientedSegmentSum) (R : TorusIntegerRectifiableOne basis)
    (hR : R.toVectorMeasure = (signedSegmentSumToTorusPolyhedral basis S).val) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.orientedSegmentSumToMetricAction S = A.quotientRectifiableToMetricAction R.toRectifiableMeasure := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨T, hT⟩ := exists_metricOneCurrent_signedSegmentSum (basis := basis) S
  have hAct : T.action = R.metricOneCurrent.action := by
    apply metricOneCurrent_action_eq_of_smooth_torus_tests
    intro f π _ hπ
    have hπ' : ContDiff ℝ 2 (fun p : Plane => π (p : Torus basis)) := hπ.of_le (by simp)
    rw [hT, signedSegmentSumToTorusMetricAction_smooth S f π hπ', ← hR]
    exact (R.metricOneCurrent_represents f π hπ').symm
  rw [A.quotientRectifiableToMetricAction_of_presentation]
  funext f π
  rw [A.orientedSegmentSumToMetricAction_eq_torus_pullback S f π, ← hT, hAct]
  rfl

private theorem signedSegmentMetricActions_le_signedProjectedRectifiableMetricActions :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.signedSegmentMetricActions ≤ A.signedProjectedRectifiableMetricActions := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T hT
  obtain ⟨S, rfl⟩ := hT
  obtain ⟨R, hR, _⟩ := exists_rectifiable_presentation_of_polyhedral (signedSegmentSumToTorusPolyhedral basis S)
  exact ⟨R.toRectifiableMeasure, (A.orientedSegmentSumToMetricAction_eq_projectedRectifiable S R hR).symm⟩

/-- A finite projected segment action defines a projected rectifiable
action class, with the same doubling and mirror relations. -/
noncomputable def relativeSegmentMetricToProjectedRectifiable :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.RelativeSegmentMetricCurrentClasses →+ A.RelativeProjectedRectifiableMetricActions := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let I := AddSubgroup.inclusion A.signedSegmentMetricActions_le_signedProjectedRectifiableMetricActions
  let m := QuotientAddGroup.mk' A.projectedRectifiableMetricRelations
  refine QuotientAddGroup.lift A.relativeMetricActionRelations (m.comp I) ?_
  intro T hT
  obtain ⟨U, V, hEq, hV⟩ := (A.relativeSegmentMetricCurrentClass_mk_eq_zero_iff T).mp
    ((QuotientAddGroup.eq_zero_iff T).mpr hT)
  change m (I T) = 0
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  rw [hEq, map_add, map_nsmul]
  apply AddSubgroup.mem_sup.mpr
  exact ⟨(2 : ℕ) • I U, ⟨I U, rfl⟩, I V, hV, rfl⟩

theorem relativeSegmentMetricToProjectedRectifiable_signedPolyhedral
    (P : torusPolyhedralOneChains basis) (R : TorusIntegerRectifiableOne basis)
    (hR : R.toVectorMeasure = P.val) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativeSegmentMetricToProjectedRectifiable (A.signedPolyhedralToRelativeMetric P) =
      A.relativeProjectedRectifiableMetricClass R := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨S, rfl⟩ := surjective_signedSegmentSumToTorusPolyhedral P
  rw [A.signedPolyhedralToRelativeMetric_segmentSum]
  apply congrArg (QuotientAddGroup.mk' A.projectedRectifiableMetricRelations)
  exact Subtype.ext (A.orientedSegmentSumToMetricAction_eq_projectedRectifiable S R hR)

end MinMax.FlatTorus.AffineTorusAction
