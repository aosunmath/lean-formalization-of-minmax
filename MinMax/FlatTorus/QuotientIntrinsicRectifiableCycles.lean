import MinMax.FlatTorus.QuotientIntrinsicEndpointDescent
import MinMax.FlatTorus.QuotientFiniteMassMetricCycleComparison
import MinMax.FlatTorus.QuotientProjectedMixedFaithfulness
import MinMax.FlatTorus.QuotientProjectedIntegerCoordinates
import MinMax.FlatTorus.QuotientRelativeZeroComponent

/-! # The intrinsic finite atomic cycle condition on the orbit quotient -/

namespace MinMax.MetricCurrent.MetricOneCurrent

open MeasureTheory Set

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The boundary on relative scalar tests depends only on the relative
test-pair action. -/
theorem boundary_eq_of_relative_action_eq (T U : MetricOneCurrent X) (S : Set X)
    (hAction : ∀ f π : LipschitzTest X, (∀ x ∈ S, f x = 0) → T.action f π = U.action f π)
    (π : LipschitzTest X) (hπ : ∀ x ∈ S, π x = 0) :
    T.action (LipschitzTest.const 1) π = U.action (LipschitzTest.const 1) π := by
  let V := T.add U.negate
  have hV (f : LipschitzTest X) (hf : ∀ x ∈ S, f x = 0) (ρ : LipschitzTest X) : V.action f ρ = 0 := by
    change T.action f ρ + -(U.action f ρ) = 0
    rw [hAction f ρ hf, add_neg_cancel]
  have h := V.boundary_eq_zero_on_relative_test S hV π hπ
  change T.action (LipschitzTest.const 1) π + -(U.action (LipschitzTest.const 1) π) = 0 at h
  exact sub_eq_zero.mp h

end MinMax.MetricCurrent.MetricOneCurrent

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A signed intrinsic relative endpoint is represented by a finite atomic
measure when their scalar tests agree away from the mirrors. -/
def HasIntrinsicRelativeEndpoint :
    letI := A.torusMulAction
    letI := A.orbitMetric
    MetricOneCurrent (TorusOrbit G basis) → (TorusOrbit G basis →₀ ℤ) → Prop := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact fun T d => ∀ π : LipschitzTest (TorusOrbit G basis), π.lipschitzConstant = 1 →
    A.IsRelativeCoefficientTest π → T.action (LipschitzTest.const 1) π = MinMax.flatCurrentAtomEval π d

/-- The atomic cycle condition of an independent current agrees with the
formal relative endpoint of any torus lift of its signed relative action. -/
theorem completedRelativeCycle_iff_even_intrinsic_endpoint (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : MetricOneCurrent (TorusOrbit G basis)) (d : TorusOrbit G basis →₀ ℤ),
    A.HasIntrinsicRelativeEndpoint T d →
    (∀ f π, A.IsRelativeCoefficientTest f →
      T.action f π = (A.quotientRectifiableMetricOneCurrent R).action f π) →
    (A.projectRelativePolyhedralOneCompletion R.modTwoClass ∈ A.completedRelativeCycles ↔
      ∀ y ∉ A.quotientMirrorLocus, (d y : ZMod 2) = 0) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T d hT hAction
  exact A.relativeEndpointCompletion_eq_zero_iff_even_intrinsic_atoms R d (fun π hπ hRel =>
    (T.boundary_eq_of_relative_action_eq (A.quotientRectifiableMetricOneCurrent R)
      A.quotientMirrorLocus hAction π hRel).symm.trans (hT π hπ hRel))

/-- A projected current with a finite signed torus endpoint has an intrinsic
integer-rectifiable relative representative with the same pushed endpoint
on relative scalar tests. -/
theorem exists_intrinsic_integerRectifiable_with_projected_endpoint
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hd : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ T : MetricOneCurrent (TorusOrbit G basis), T.IsIntegerRectifiable ∧
      (T.control : Measure (TorusOrbit G basis)).real univ ≤ R.toVectorMeasure.variation.real univ ∧
      A.HasIntrinsicRelativeEndpoint T (d.mapDomain (torusOrbitProjection G basis)) ∧
      ∀ f π, A.IsRelativeCoefficientTest f → T.action f π = (A.quotientRectifiableMetricOneCurrent R).action f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨T, hT, hMass, hAction⟩ := A.exists_relative_intrinsic_integerRectifiable_of_projected hEffective R
  refine ⟨T, hT, hMass, ?_, hAction⟩
  intro π _ hπ
  exact (T.boundary_eq_of_relative_action_eq (A.quotientRectifiableMetricOneCurrent R) A.quotientMirrorLocus
    hAction π hπ).trans (A.quotientRectifiableMetricOneCurrent_boundary R d hd π)

/-- The relative formal class depends only on the signed relative
test-pair action of a rectifiable lift. -/
theorem projected_relative_class_eq_of_relative_action_eq
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R S : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ f π, A.IsRelativeCoefficientTest f → (A.quotientRectifiableMetricOneCurrent R).action f π =
      (A.quotientRectifiableMetricOneCurrent S).action f π) →
    A.projectRelativePolyhedralOneCompletion R.modTwoClass = A.projectRelativePolyhedralOneCompletion S.modTwoClass := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hAct
  let P : TorusIntegerFlatPresentation basis := (R.toRectifiableMeasure, 0)
  let W : TorusIntegerFlatPresentation basis := (S.toRectifiableMeasure, 0)
  have hArea : A.quotientMetricAreaAction (0 : Lp ℝ 1 (latticeArea basis)) = 0 := by
    funext f π ρ
    unfold quotientMetricAreaAction
    exact torusDensityCurrentAction_zero _ _ _
  have hZero : A.relativeProjectedMixedAction (P - W) = 0 := by
    rw [map_sub, sub_eq_zero]
    funext f π
    change A.relativeProjectedMixedAction (R.toRectifiableMeasure, 0) f π =
      A.relativeProjectedMixedAction (S.toRectifiableMeasure, 0) f π
    simp only [A.relativeProjectedMixedAction_apply, ZeroMemClass.coe_zero, hArea, Pi.zero_apply, add_zero]
    exact hAct f.val π f.property
  have h := A.relativeProjectedMixedReduction_eq_zero_of_tests hEffective (P - W) hZero
  rw [map_sub, sub_eq_zero] at h
  simpa only [P, W, A.relativeProjectedMixedReduction_apply, map_zero, add_zero] using h

/-- Every formal finite-mass relative cycle has an independently
integer-rectifiable representative with a finite even relative endpoint. -/
theorem exists_intrinsic_integerRectifiable_of_formal_relative_cycle
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : UniformSpace.Completion A.RelativePolyhedralOneChains)
    (hx : x ∈ A.completedRelativeCycles) (hMass : ∃ B, A.HasRelativePolyhedralMassBound x B) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ (T : MetricOneCurrent (TorusOrbit G basis)) (R : TorusIntegerRectifiableOne basis)
      (d : TorusOrbit G basis →₀ ℤ),
      T.IsIntegerRectifiable ∧ A.HasIntrinsicRelativeEndpoint T d ∧
      (∀ y ∉ A.quotientMirrorLocus, (d y : ZMod 2) = 0) ∧
      A.projectRelativePolyhedralOneCompletion R.modTwoClass = x ∧
      ∀ f π, A.IsRelativeCoefficientTest f → T.action f π = (A.quotientRectifiableMetricOneCurrent R).action f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.relativeProjectedNormalFlatGroup hEffective
  let e := A.relativeFiniteMassProjectedMetricCycleEquiv hEffective
  let Y := e.symm ⟨x, hx, hMass⟩
  obtain ⟨R, d, hClass, hEnd, _⟩ := Y.property
  have he : (e Y).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx, hMass⟩)
  have hR : A.projectRelativePolyhedralOneCompletion R.modTwoClass = x := by
    change A.relativeProjectedRectifiableMetricToCompletion hEffective Y.val = x at he
    rw [← hClass, A.relativeProjectedRectifiableMetricToCompletion_class] at he
    exact he
  obtain ⟨T, hT, _, hTE, hAction⟩ := A.exists_intrinsic_integerRectifiable_with_projected_endpoint hEffective R d hEnd
  refine ⟨T, R, _, hT, hTE, ?_, hR, hAction⟩
  exact (A.completedRelativeCycle_iff_even_intrinsic_endpoint R T _ hTE hAction).mp (hR.symm ▸ hx)

/-- A regular carrier class has an independently integer-rectifiable
representative with control equal to its full Hausdorff length measure. -/
theorem HasQuotientRegularCarrierClass.exists_intrinsic_rectifiable_representative
    {x : UniformSpace.Completion A.RelativePolyhedralOneChains} :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ {S : Set (TorusOrbit G basis)}, MeasurableSet S → A.HasQuotientRegularCarrierClass S x →
    ∃ R : TorusIntegerRectifiableOne basis,
      (A.quotientRectifiableMetricOneCurrent R).IsIntegerRectifiable ∧
      A.projectRelativePolyhedralOneCompletion R.modTwoClass = x ∧
      ((A.quotientRectifiableMetricOneCurrent R).control : Measure (TorusOrbit G basis)) =
        (μH[1] : Measure (TorusOrbit G basis)).restrict S := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro S hS hClass
  obtain ⟨R, hR, hControl⟩ := hClass.exists_rectifiableMetricRepresentative A hS
  obtain ⟨_, _, γ, K, hLip, hNull⟩ := hClass.exists_lipschitz_cover A
  refine ⟨R, ⟨?_, A.quotientRectifiableMetricOneCurrent_hasIntegerIntervalCoordinates R⟩, hR, hControl⟩
  rw [MetricOneCurrent.HasRectifiableControl, hControl]
  let η (n : ℕ) : ℝ → TorusOrbit G basis := γ n ∘ projIcc 0 1 zero_le_one
  have hη (n : ℕ) : LipschitzWith (K n) (η n) := by
    simpa only [η, mul_one] using (hLip n).comp (LipschitzWith.projIcc zero_le_one)
  refine ⟨Measure.absolutelyContinuous_of_le Measure.restrict_le_self,
    η, fun _ => Icc 0 1, K, fun n => (hη n).lipschitzOnWith, ?_⟩
  have hImage (n : ℕ) : η n '' Icc 0 1 = range (γ n) := by
    ext z
    constructor
    · rintro ⟨t, _, rfl⟩
      exact mem_range_self (projIcc 0 1 zero_le_one t)
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, congrArg (γ n) (projIcc_of_mem zero_le_one t.property)⟩
  simp only [hImage]
  apply ae_iff.mpr
  change ((μH[1] : Measure (TorusOrbit G basis)).restrict S) (⋃ n, range (γ n))ᶜ = 0
  rwa [Measure.restrict_apply' hS, inter_comm]

end MinMax.FlatTorus.AffineTorusAction
