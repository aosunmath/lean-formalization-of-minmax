import MinMax.FlatTorus.TorusDeRhamFlatComparison
import MinMax.FlatTorus.TorusAmbientCyclesRectifiable
import MinMax.FlatTorus.TorusAmbientCycleVarifold

/-! # The flat metric and completion of de Rham torus currents

The canonical comparison with integral-flat presentations transports the flat
seminorm to the independently defined quotient of de Rham functionals.  This
module identifies the transported distance with the infimum of the intrinsic
de Rham cost set, extends the isometry to completions, and pulls back the
established endpoint, zero component, and finite-mass cycle space.

The endpoint used here is the existing mod-two endpoint on the ambient
completion.  No signed boundary on finite-atomic representatives is defined
here; that independent construction belongs to the separate boundary module.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set Topology UniformSpace

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup torusIntegralFlatOneMetric

/-- The de Rham flat seminorm, transported from integral-flat presentations
through the canonical additive equivalence. -/
noncomputable def torusDeRhamIntegralFlatOneSeminorm (basis : LatticeBasis) :
    AddGroupSeminorm (TorusDeRhamIntegralFlatOneModTwo basis) where
  toFun x := torusIntegralFlatOneSeminorm basis
    ((torusIntegralFlatOneDeRhamEquiv basis).symm x)
  map_zero' := by simp
  add_le' x y := by
    simpa using (torusIntegralFlatOneSeminorm basis).add_le'
      ((torusIntegralFlatOneDeRhamEquiv basis).symm x)
      ((torusIntegralFlatOneDeRhamEquiv basis).symm y)
  neg' x := by simp

/-- The seminormed group structure on the independent de Rham quotient. -/
@[instance_reducible] noncomputable def torusDeRhamIntegralFlatOneMetric
    (basis : LatticeBasis) :
    SeminormedAddCommGroup (TorusDeRhamIntegralFlatOneModTwo basis) :=
  (torusDeRhamIntegralFlatOneSeminorm basis).toSeminormedAddCommGroup

attribute [local instance] torusDeRhamIntegralFlatOneMetric

/-- The norm of a de Rham class is exactly the infimum of its intrinsic de
Rham flat cost set. -/
theorem norm_torusDeRhamIntegralFlatOne_eq_sInf_costs
    (x : TorusDeRhamIntegralFlatOneModTwo basis) :
    ‖x‖ = sInf (torusDeRhamIntegralFlatOneCosts x) := by
  change sInf (torusIntegralFlatOneCosts
    ((torusIntegralFlatOneDeRhamEquiv basis).symm x)) = _
  rw [← torusDeRhamIntegralFlatOneCosts_equiv,
    (torusIntegralFlatOneDeRhamEquiv basis).apply_symm_apply]

/-- Explicit distance formula on the independent de Rham current quotient. -/
theorem dist_torusDeRhamIntegralFlatOne_eq_sInf_costs
    (x y : TorusDeRhamIntegralFlatOneModTwo basis) :
    dist x y = sInf (torusDeRhamIntegralFlatOneCosts (x - y)) := by
  rw [dist_eq_norm, norm_torusDeRhamIntegralFlatOne_eq_sInf_costs]

/-- With the transported metric, the canonical additive comparison is an
isometric equivalence. -/
noncomputable def torusIntegralFlatOneDeRhamIsometryEquiv (basis : LatticeBasis) :
    TorusIntegralFlatOneModTwo basis ≃ᵢ TorusDeRhamIntegralFlatOneModTwo basis where
  toEquiv := (torusIntegralFlatOneDeRhamEquiv basis).toEquiv
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    change torusIntegralFlatOneSeminorm basis
      ((torusIntegralFlatOneDeRhamEquiv basis).symm
        (torusIntegralFlatOneDeRhamEquiv basis x -
          torusIntegralFlatOneDeRhamEquiv basis y)) =
      torusIntegralFlatOneSeminorm basis (x - y)
    rw [← map_sub, (torusIntegralFlatOneDeRhamEquiv basis).symm_apply_apply]

private noncomputable def torusDeRhamIntegralFlatOneUniformEquivIntegralFlat
    (basis : LatticeBasis) :
    TorusDeRhamIntegralFlatOneModTwo basis ≃ᵤ TorusIntegralFlatOneModTwo basis :=
  (torusIntegralFlatOneDeRhamIsometryEquiv basis).symm.toEquiv.toUniformEquivOfIsUniformInducing
    (torusIntegralFlatOneDeRhamIsometryEquiv basis).symm.isometry.isUniformInducing

/-- Completion of the independent de Rham quotient for its intrinsic flat
metric. -/
noncomputable abbrev TorusDeRhamIntegralFlatOneCompletion (basis : LatticeBasis) :=
  Completion (TorusDeRhamIntegralFlatOneModTwo basis)

/-- The completion-level isometry from de Rham currents to integral-flat
presentations. -/
noncomputable def torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat
    (basis : LatticeBasis) :
    TorusDeRhamIntegralFlatOneCompletion basis ≃ᵢ TorusIntegralFlatOneCompletion basis where
  toEquiv := (Completion.mapEquiv
    (torusDeRhamIntegralFlatOneUniformEquivIntegralFlat basis)).toEquiv
  isometry_toFun := by
    change Isometry (Completion.map
      (torusIntegralFlatOneDeRhamIsometryEquiv basis).symm)
    exact (torusIntegralFlatOneDeRhamIsometryEquiv basis).symm.isometry.completion_map

@[simp] theorem torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat_coe
    (x : TorusDeRhamIntegralFlatOneModTwo basis) :
    torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat basis
        (x : TorusDeRhamIntegralFlatOneCompletion basis) =
      ((torusIntegralFlatOneDeRhamEquiv basis).symm x :
        TorusIntegralFlatOneCompletion basis) := by
  exact Completion.mapEquiv_coe
    (torusDeRhamIntegralFlatOneUniformEquivIntegralFlat basis) x

@[simp] theorem torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat_zero :
    torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat basis 0 = 0 := by
  rw [← Completion.coe_zero,
    torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat_coe, map_zero,
    Completion.coe_zero]

/-- The completion of independent de Rham currents is isometric to the
established ambient flat-chain completion. -/
noncomputable def torusDeRhamIntegralFlatOneCompletionEquiv (basis : LatticeBasis) :
    TorusDeRhamIntegralFlatOneCompletion basis ≃ᵢ TorusAmbientFlatChains basis :=
  (torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat basis).trans
    (torusIntegralFlatOneCompletionEquiv basis)

@[simp] theorem torusDeRhamIntegralFlatOneCompletionEquiv_coe
    (x : TorusDeRhamIntegralFlatOneModTwo basis) :
    torusDeRhamIntegralFlatOneCompletionEquiv basis
        (x : TorusDeRhamIntegralFlatOneCompletion basis) =
      torusDeRhamIntegralFlatOneAmbientComparison basis x := by
  rw [torusDeRhamIntegralFlatOneCompletionEquiv,
    IsometryEquiv.trans_apply,
    torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat_coe,
    torusIntegralFlatOneCompletionEquiv_coe]
  rfl

@[simp] theorem torusDeRhamIntegralFlatOneCompletionEquiv_zero :
    torusDeRhamIntegralFlatOneCompletionEquiv basis 0 = 0 := by
  rw [torusDeRhamIntegralFlatOneCompletionEquiv,
    IsometryEquiv.trans_apply,
    torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat_zero,
    torusIntegralFlatOneCompletionEquiv_zero]

/-- The endpoint on the completed de Rham quotient, transported from the
already established integral-flat completion. -/
noncomputable def torusDeRhamIntegralFlatOneEndpoint (basis : LatticeBasis) :
    TorusDeRhamIntegralFlatOneCompletion basis → TorusEndpointFlatChains basis :=
  torusIntegralFlatOneEndpoint basis ∘
    torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat basis

theorem continuous_torusDeRhamIntegralFlatOneEndpoint :
    Continuous (torusDeRhamIntegralFlatOneEndpoint basis) :=
  continuous_torusIntegralFlatOneEndpoint.comp
    (torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat basis).continuous

theorem torusDeRhamIntegralFlatOneEndpoint_eq_ambient
    (x : TorusDeRhamIntegralFlatOneCompletion basis) :
    torusDeRhamIntegralFlatOneEndpoint basis x =
      torusAmbientEndpoint basis (torusDeRhamIntegralFlatOneCompletionEquiv basis x) :=
  rfl

/-- The de Rham class of the boundary presentation associated to an
integrable integer area density. -/
noncomputable def torusIntegerDensityDeRhamFlatBoundary
    (basis : LatticeBasis) (u : torusIntegerAreaDensities basis) :
    TorusDeRhamIntegralFlatOneModTwo basis :=
  torusIntegralFlatOneDeRhamEquiv basis
    (torusIntegerDensityIntegralFlatBoundary basis u)

/-- The zero component of the completed de Rham endpoint kernel consists
exactly of boundaries of integrable integer area densities. -/
theorem connectedComponentIn_torusDeRhamIntegralFlatOneCycles_zero :
    connectedComponentIn
        {x : TorusDeRhamIntegralFlatOneCompletion basis |
          torusDeRhamIntegralFlatOneEndpoint basis x = 0} 0 =
      range (fun u : torusIntegerAreaDensities basis =>
        (torusIntegerDensityDeRhamFlatBoundary basis u :
          TorusDeRhamIntegralFlatOneCompletion basis)) := by
  let e := torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat basis
  let Z : Set (TorusDeRhamIntegralFlatOneCompletion basis) :=
    {x | torusDeRhamIntegralFlatOneEndpoint basis x = 0}
  let Y : Set (TorusIntegralFlatOneCompletion basis) :=
    {x | torusIntegralFlatOneEndpoint basis x = 0}
  have hZ : Z = e ⁻¹' Y := rfl
  have hY : e '' Z = Y := by rw [hZ, image_preimage_eq _ e.surjective]
  have h0 : (0 : TorusDeRhamIntegralFlatOneCompletion basis) ∈ Z := by
    rw [hZ]
    change torusIntegralFlatOneEndpoint basis (e 0) = 0
    rw [torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat_zero]
    change torusAmbientEndpoint basis
      (torusIntegralFlatOneCompletionEquiv basis 0) = 0
    rw [torusIntegralFlatOneCompletionEquiv_zero, map_zero]
  have hComp := e.toHomeomorph.image_connectedComponentIn h0
  change e '' connectedComponentIn Z 0 = connectedComponentIn (e '' Z) (e 0) at hComp
  rw [hY, show e 0 = 0 from
    torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat_zero,
    connectedComponentIn_torusIntegralFlatOneCycles_zero] at hComp
  apply e.injective.image_injective
  change e '' connectedComponentIn Z 0 = _
  rw [hComp]
  rw [← Set.range_comp']
  apply congrArg Set.range
  funext u
  rw [torusIntegerDensityDeRhamFlatBoundary,
    torusDeRhamIntegralFlatOneCompletionEquivIntegralFlat_coe,
    (torusIntegralFlatOneDeRhamEquiv basis).symm_apply_apply]

/-- Embed an oriented integer rectifiable current in the completed de Rham
space using its zero-filling presentation. -/
noncomputable def torusIntegerRectifiableOneToDeRhamCompletion
    (R : TorusIntegerRectifiableOne basis) :
    TorusDeRhamIntegralFlatOneCompletion basis :=
  (torusIntegralFlatOneDeRhamEquiv basis
    (QuotientAddGroup.mk
      ((R.toRectifiableMeasure, 0) : TorusIntegerFlatPresentation basis)) :
    TorusDeRhamIntegralFlatOneModTwo basis)

@[simp] theorem torusDeRhamIntegralFlatOneCompletionEquiv_rectifiable
    (R : TorusIntegerRectifiableOne basis) :
    torusDeRhamIntegralFlatOneCompletionEquiv basis
        (torusIntegerRectifiableOneToDeRhamCompletion R) = R.modTwoClass := by
  rw [torusIntegerRectifiableOneToDeRhamCompletion,
    torusDeRhamIntegralFlatOneCompletionEquiv_coe]
  simp only [torusDeRhamIntegralFlatOneAmbientComparison,
    AddMonoidHom.coe_comp, Function.comp_apply]
  change torusIntegralFlatOneAmbientComparison basis
      ((torusIntegralFlatOneDeRhamEquiv basis).symm
        (torusIntegralFlatOneDeRhamEquiv basis
          (QuotientAddGroup.mk
            ((R.toRectifiableMeasure, 0) : TorusIntegerFlatPresentation basis)))) =
    R.modTwoClass
  rw [(torusIntegralFlatOneDeRhamEquiv basis).symm_apply_apply]
  rw [torusIntegralFlatOneAmbientComparison_mk]
  change torusIntegerRectifiableOneReduction basis R.toRectifiableMeasure +
    torusIntegerDensityAmbientBoundary basis 0 = R.modTwoClass
  rw [map_zero, add_zero, torusIntegerRectifiableOneReduction_of_presentation]

/-- A real relaxed-mass bound on a completed de Rham current, defined through
the completion isometry with ambient flat chains. -/
def HasTorusDeRhamMassBound
    (x : TorusDeRhamIntegralFlatOneCompletion basis) (B : ℝ) : Prop :=
  HasTorusAmbientMassBound (torusDeRhamIntegralFlatOneCompletionEquiv basis x) B

/-- Finite-mass endpoint-zero cycles in the completed de Rham current space. -/
abbrev TorusFiniteMassDeRhamCycle (basis : LatticeBasis) :=
  {x : TorusDeRhamIntegralFlatOneCompletion basis //
    torusDeRhamIntegralFlatOneEndpoint basis x = 0 ∧
      ∃ B, HasTorusDeRhamMassBound x B}

/-- The completed comparison restricts to an isometry between the finite-mass
de Rham cycles and the established finite-mass ambient cycles. -/
noncomputable def torusFiniteMassDeRhamCycleEquiv (basis : LatticeBasis) :
    TorusFiniteMassDeRhamCycle basis ≃ᵢ TorusFiniteMassAmbientCycle basis where
  toFun x := ⟨torusDeRhamIntegralFlatOneCompletionEquiv basis x.val, by
    constructor
    · rw [← torusDeRhamIntegralFlatOneEndpoint_eq_ambient]
      exact x.property.1
    · exact x.property.2⟩
  invFun x := ⟨(torusDeRhamIntegralFlatOneCompletionEquiv basis).symm x.val, by
    constructor
    · rw [torusDeRhamIntegralFlatOneEndpoint_eq_ambient,
        (torusDeRhamIntegralFlatOneCompletionEquiv basis).apply_symm_apply]
      exact x.property.1
    · change ∃ B, HasTorusAmbientMassBound
        (torusDeRhamIntegralFlatOneCompletionEquiv basis
          ((torusDeRhamIntegralFlatOneCompletionEquiv basis).symm x.val)) B
      simpa using x.property.2⟩
  left_inv x := Subtype.ext
    ((torusDeRhamIntegralFlatOneCompletionEquiv basis).symm_apply_apply x.val)
  right_inv x := Subtype.ext
    ((torusDeRhamIntegralFlatOneCompletionEquiv basis).apply_symm_apply x.val)
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    exact (torusDeRhamIntegralFlatOneCompletionEquiv basis).dist_eq x.val y.val

/-- The finite-mass comparison preserves the entire set of admissible real
mass bounds. -/
theorem torusFiniteMassDeRhamCycleEquiv_massBounds
    (x : TorusFiniteMassDeRhamCycle basis) :
    {B | HasTorusAmbientMassBound (torusFiniteMassDeRhamCycleEquiv basis x).val B} =
      {B | HasTorusDeRhamMassBound x.val B} :=
  rfl

/-- A completed de Rham cycle has mass bound `B` exactly when it is represented
by a closed oriented integer rectifiable current of mass at most `B`. -/
theorem hasTorusDeRhamMassBound_iff_exists_rectifiable_cycle
    (x : TorusDeRhamIntegralFlatOneCompletion basis)
    (hx : torusDeRhamIntegralFlatOneEndpoint basis x = 0) (B : ℝ) :
    HasTorusDeRhamMassBound x B ↔
      ∃ R : TorusIntegerRectifiableOne basis,
        HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
          torusIntegerRectifiableOneToDeRhamCompletion R = x ∧
            R.toVectorMeasure.variation.real univ ≤ B := by
  have hx' : torusAmbientEndpoint basis
      (torusDeRhamIntegralFlatOneCompletionEquiv basis x) = 0 := by
    rw [← torusDeRhamIntegralFlatOneEndpoint_eq_ambient]
    exact hx
  rw [HasTorusDeRhamMassBound,
    hasTorusAmbientMassBound_iff_exists_rectifiable_cycle _ hx' B]
  constructor
  · rintro ⟨R, hClosed, hClass, hMass⟩
    refine ⟨R, hClosed, ?_, hMass⟩
    apply (torusDeRhamIntegralFlatOneCompletionEquiv basis).injective
    rw [torusDeRhamIntegralFlatOneCompletionEquiv_rectifiable]
    exact hClass
  · rintro ⟨R, hClosed, hClass, hMass⟩
    refine ⟨R, hClosed, ?_, hMass⟩
    rw [← torusDeRhamIntegralFlatOneCompletionEquiv_rectifiable, hClass]

end MinMax.FlatTorus
