import MinMax.FlatTorus.QuotientIntrinsicRectifiableFlatDistance

/-! # Relative cycles of intrinsic metric one-currents -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set UniformSpace
open MinMax.MetricCurrent
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The signed representatives of relative intrinsic cycles have a finite
atomic endpoint which is even outside the mirrors. -/
abbrev IntrinsicRelativeCycleRepresentative : Type := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact {T : A.IntrinsicRectifiableOne // ∃ d, A.HasIntrinsicRelativeEndpoint T.val d ∧
    ∀ y ∉ A.quotientMirrorLocus, (d y : ZMod 2) = 0}

/-- The intrinsic cost on signed relative cycle representatives is a
pseudometric. Currents giving the same mod-two relative class have distance zero. -/
@[instance_reducible] noncomputable def intrinsicRelativeCyclePseudoMetric
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    PseudoMetricSpace A.IntrinsicRelativeCycleRepresentative where
  dist T U := A.intrinsicRectifiableFlatDist T.val U.val
  dist_self T := by rw [A.intrinsicRectifiableFlatDist_eq_dist hEffective, dist_self]
  dist_comm T U := by simp only [A.intrinsicRectifiableFlatDist_eq_dist hEffective, dist_comm]
  dist_triangle T U V := by
    simp only [A.intrinsicRectifiableFlatDist_eq_dist hEffective]
    exact dist_triangle _ _ _

/-- Intrinsic relative cycles modulo zero distance for the integer planar
flat costs. -/
abbrev IntrinsicRelativeMetricCycles
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) : Type := by
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  exact SeparationQuotient A.IntrinsicRelativeCycleRepresentative

/-- Independent relative integer-rectifiable cycles with finite atomic
endpoints, with their intrinsic flat distance, are isometric to the finite-mass
cycles in the relative polyhedral completion. -/
noncomputable def intrinsicRelativeMetricCycleEquiv
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.intrinsicRelativeCyclePseudoMetric hEffective
    A.IntrinsicRelativeMetricCycles hEffective ≃ᵢ
      {x : Completion A.RelativePolyhedralOneChains // x ∈ A.completedRelativeCycles ∧
        ∃ B, A.HasRelativePolyhedralMassBound x B} := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  let F (T : A.IntrinsicRelativeCycleRepresentative) :
      {x : Completion A.RelativePolyhedralOneChains // x ∈ A.completedRelativeCycles ∧
        ∃ B, A.HasRelativePolyhedralMassBound x B} :=
    ⟨A.intrinsicRectifiableRelativeClass hEffective T.val, by
      obtain ⟨R, _, hR, _⟩ := A.exists_relative_rectifiable_lift_of_integerRectifiable hEffective T.val.val T.val.property
      obtain ⟨d, hd, hEven⟩ := T.property
      rw [A.intrinsicRectifiableRelativeClass_eq_of_lift hEffective T.val R hR]
      exact ⟨(A.completedRelativeCycle_iff_even_intrinsic_endpoint R T.val.val d hd hR).mpr hEven,
        _, A.hasRelativePolyhedralMassBound_project R.hasAmbientMassBound_modTwoClass⟩⟩
  have hDist (T U : A.IntrinsicRelativeCycleRepresentative) : dist (F T) (F U) = dist T U :=
    (A.intrinsicRectifiableFlatDist_eq_dist hEffective T.val U.val).symm
  let J : A.IntrinsicRelativeMetricCycles hEffective → _ := SeparationQuotient.lift F
    (fun T U h => eq_of_dist_eq_zero ((hDist T U).trans h.dist_eq_zero))
  have hIso : Isometry J := by
    apply Isometry.of_dist_eq
    intro T U
    obtain ⟨t, rfl⟩ := SeparationQuotient.surjective_mk T
    obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk U
    exact hDist t u
  have hSurj : Function.Surjective J := by
    rintro ⟨x, hx, hMass⟩
    obtain ⟨T, R, d, hT, hd, hEven, hR, hAction⟩ :=
      A.exists_intrinsic_integerRectifiable_of_formal_relative_cycle hEffective x hx hMass
    refine ⟨SeparationQuotient.mk ⟨⟨T, hT⟩, d, hd, hEven⟩, Subtype.ext ?_⟩
    exact (A.intrinsicRectifiableRelativeClass_eq_of_lift hEffective ⟨T, hT⟩ R hAction).trans hR
  exact ⟨Equiv.ofBijective J ⟨hIso.injective, hSurj⟩, hIso⟩

/-- Relaxed relative mass is the least total control of independent
integer-rectifiable representatives of a finite-mass relative cycle. -/
theorem hasRelativePolyhedralMassBound_iff_intrinsic_control
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles) (B : ℝ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.HasRelativePolyhedralMassBound x B ↔ ∃ T : A.IntrinsicRectifiableOne,
      A.intrinsicRectifiableRelativeClass hEffective T = x ∧
      (T.val.control : Measure (TorusOrbit G basis)).real univ ≤ B := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  constructor
  · intro hB
    obtain ⟨S, _, hS, hClass, _, _, _, _, hMass⟩ :=
      A.exists_intrinsic_quotientRelativeCycleCarrier hEffective x hx (hB.transfer A)
    obtain ⟨R, hR, hRep, hControl⟩ := hClass.exists_intrinsic_rectifiable_representative A hS
    refine ⟨⟨A.quotientRectifiableMetricOneCurrent R, hR⟩,
      (A.intrinsicRectifiableRelativeClass_eq_of_lift hEffective _ R (fun _ _ _ => rfl)).trans hRep, ?_⟩
    rw [hControl, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
    exact (hMass B).mp hB
  · rintro ⟨T, hClass, hT⟩
    obtain ⟨R, hMass, hR, _⟩ := A.exists_relative_rectifiable_lift_of_integerRectifiable hEffective T.val T.property
    have hRep := A.intrinsicRectifiableRelativeClass_eq_of_lift hEffective T R hR
    have hVar : R.toVectorMeasure.variation.real univ ≤ B :=
      (ENNReal.toReal_mono (measure_ne_top _ _) (hMass.trans (measure_mono (subset_univ _)))).trans hT
    rw [← hClass, hRep]
    intro ε hε
    obtain ⟨P, hDist, hLength⟩ := (A.hasRelativePolyhedralMassBound_project R.hasAmbientMassBound_modTwoClass) ε hε
    exact ⟨P, hDist, hLength.trans_le (add_le_add_left hVar ε)⟩

end MinMax.FlatTorus.AffineTorusAction
