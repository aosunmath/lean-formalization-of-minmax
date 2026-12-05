import MinMax.FlatTorus.QuotientIntrinsicMetricFlatComparison
import MinMax.FlatTorus.QuotientNormalMetricCycleComparison

/-! # Intrinsic quotient cycles with globally finite signed boundary -/

namespace MinMax.FlatTorus.AffineTorusAction

open MinMax.MetricCurrent
open UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A relative cycle representative whose signed boundary is atomic on the
whole quotient, including the mirrors. -/
abbrev IntrinsicNormalRelativeCycleRepresentative : Type := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact {T : A.IntrinsicRelativeCycleRepresentative // ∃ d : TorusOrbit G basis →₀ ℤ,
    (∀ f : LipschitzTest (TorusOrbit G basis),
      T.val.val.action (LipschitzTest.const 1) f = MinMax.flatCurrentAtomEval f d) ∧
    ∀ y ∉ A.quotientMirrorLocus, (d y : ZMod 2) = 0}

/-- Every intrinsic relative cycle class has a signed representative whose
boundary is finite on the full quotient. -/
theorem exists_intrinsicNormalRelativeCycleRepresentative
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.IntrinsicRelativeMetricCycles hEffective) :
    letI := A.intrinsicRelativeCyclePseudoMetric hEffective
    ∃ N : A.IntrinsicNormalRelativeCycleRepresentative, SeparationQuotient.mk N.val = x := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  let _ := A.relativeProjectedNormalFlatGroup hEffective
  let e := A.intrinsicRelativeMetricCycleEquiv hEffective
  let J := A.relativeFiniteMassProjectedMetricCycleEquiv hEffective
  let Y := J.symm (e x)
  obtain ⟨R, d, hClass, hEnd, _⟩ := Y.property
  have he : (J Y).val = (e x).val := congrArg Subtype.val (J.apply_symm_apply (e x))
  have hR : A.projectRelativePolyhedralOneCompletion R.modTwoClass = (e x).val := by
    change A.relativeProjectedRectifiableMetricToCompletion hEffective Y.val = _ at he
    rw [← hClass, A.relativeProjectedRectifiableMetricToCompletion_class] at he
    exact he
  let T := A.quotientRectifiableMetricOneCurrent R
  have hT : T.IsIntegerRectifiable := A.quotientRectifiableMetricOneCurrent_isIntegerRectifiable R
  let q := torusOrbitProjection G basis
  have hd : A.HasIntrinsicRelativeEndpoint T (d.mapDomain q) :=
    fun π _ _ => A.quotientRectifiableMetricOneCurrent_boundary R d hEnd π
  have hEven := (A.completedRelativeCycle_iff_even_intrinsic_endpoint R T (d.mapDomain q) hd
    (fun _ _ _ => rfl)).mp (hR.symm ▸ (e x).property.1)
  let N : A.IntrinsicNormalRelativeCycleRepresentative :=
    ⟨⟨⟨T, hT⟩, d.mapDomain q, hd, hEven⟩, d.mapDomain q,
      A.quotientRectifiableMetricOneCurrent_boundary R d hEnd, hEven⟩
  refine ⟨N, e.injective (Subtype.ext ?_)⟩
  change A.intrinsicRectifiableRelativeClass hEffective (⟨T, hT⟩ : A.IntrinsicRectifiableOne) = _
  exact (A.intrinsicRectifiableRelativeClass_eq_of_lift hEffective _ R (fun _ _ _ => rfl)).trans hR

/-- Global finite signed boundary gives the same intrinsic cycle space by an
isometry on the quotients by zero flat distance. -/
noncomputable def intrinsicNormalRelativeMetricCycleEquiv
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.intrinsicRelativeCyclePseudoMetric hEffective
    SeparationQuotient A.IntrinsicNormalRelativeCycleRepresentative ≃ᵢ
      A.IntrinsicRelativeMetricCycles hEffective := by
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  let F : SeparationQuotient A.IntrinsicNormalRelativeCycleRepresentative →
      A.IntrinsicRelativeMetricCycles hEffective := SeparationQuotient.lift
    (fun T => SeparationQuotient.mk T.val)
    (fun T U h => eq_of_dist_eq_zero h.dist_eq_zero)
  have hIso : Isometry F := by
    apply Isometry.of_dist_eq
    intro T U
    obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk T
    obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk U
    rfl
  have hSurj : Function.Surjective F := by
    intro x
    obtain ⟨N, hN⟩ := A.exists_intrinsicNormalRelativeCycleRepresentative hEffective x
    exact ⟨SeparationQuotient.mk N, hN⟩
  exact ⟨Equiv.ofBijective F ⟨hIso.injective, hSurj⟩, hIso⟩

/-- The flat distance on normal representatives uses arbitrary intrinsic
integer-rectifiable decompositions in both degrees. -/
theorem intrinsicNormalRelativeMetricCycles_dist_mk
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T U : A.IntrinsicNormalRelativeCycleRepresentative) :
    letI := A.intrinsicRelativeCyclePseudoMetric hEffective
    dist (SeparationQuotient.mk T) (SeparationQuotient.mk U) =
      A.intrinsicRectifiableMetricFlatDist T.val.val U.val.val := by
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  exact A.intrinsicRelativeMetricCycles_dist_mk hEffective T.val U.val

end MinMax.FlatTorus.AffineTorusAction
