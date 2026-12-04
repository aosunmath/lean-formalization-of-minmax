import MinMax.FlatTorus.TorusIntegralFlatSeminorm
import MinMax.FlatTorus.TorusRectifiableCycleParityRigidity
import MinMax.FlatTorus.TorusRectifiableRepresentativeEquivalence

/-! # Faithful mod-two reduction for flat presentations with finite endpoints -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- An integer flat presentation with finite signed endpoints and zero
ambient mod-two class is twice an integer flat presentation as a current. -/
theorem exists_half_torusIntegerFlatPresentation_of_finiteEndpoint_reduction_eq_zero
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) (u : torusIntegerAreaDensities basis)
    (hZero : torusIntegerFlatPresentationReduction basis (R.toRectifiableMeasure, u) = 0) :
    ∃ H : TorusIntegerFlatPresentation basis,
      torusIntegerFlatPresentationEval basis ((2 : ℕ) • H) =
        torusIntegerFlatPresentationEval basis (R.toRectifiableMeasure, u) := by
  let f := densityParityFilling u.val u.property
  let z := torusIntegerDensityAmbientBoundary basis u
  change torusIntegerRectifiableOneReduction basis R.toRectifiableMeasure + z = 0 at hZero
  rw [torusIntegerRectifiableOneReduction_of_presentation] at hZero
  have hClass : R.modTwoClass = z := by
    calc
      R.modTwoClass = R.modTwoClass + (z + z) := by rw [torusAmbientFlatChains_add_self, add_zero]
      _ = z := by rw [← add_assoc, hZero, zero_add]
  have hMass := R.hasAmbientMassBound_modTwoClass
  rw [hClass] at hMass
  have hPer := (hasTorusAmbientMassBound_iff_indicatorPerimeter_le
    (IndicatorFilling.project (latticeArea basis) f) measureReal_nonneg).mp hMass
  rw [torusIndicatorClassPerimeter_project] at hPer
  obtain ⟨V, hFin, hV⟩ := (torusAreaDensityPerimeter_ne_top_iff f.val).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPer)
  let _ := hFin
  obtain ⟨hRep, _⟩ := isTorusDensityRepresentative_of_indicatorBoundary f V hV
  obtain ⟨Q, hQ, hClosed, hQClass, _⟩ := (isTorusDensityRepresentative_iff_exists_rectifiable V _ _).mp hRep
  obtain ⟨S, hS, _, hSClass⟩ := R.exists_add Q
  have hSEnd : HasTorusFiniteOrientedBoundary S.toVectorMeasure d := by
    intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    change vectorMeasureOneFormEval S.toVectorMeasure ω = _
    rw [hS, vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm]
    change vectorMeasureOneFormEval R.toVectorMeasure (testDerivative ψ) +
      vectorMeasureOneFormEval Q.toVectorMeasure (testDerivative ψ) = _
    rw [hR ψ hψ, hClosed ψ hψ, map_zero, add_zero]
  have hSZ : S.modTwoClass = 0 := by
    rw [hSClass, hClass, hQClass]
    exact torusAmbientFlatChains_add_self z
  obtain ⟨W, hW⟩ := S.exists_half_of_finiteBoundary_modTwoClass_eq_zero d hSEnd hSZ
  obtain ⟨v, hv, hvEq⟩ := exists_integralDensity_parity_decomposition u.val u.property
  let H : TorusIntegerFlatPresentation basis := (W, ⟨v, hv⟩)
  refine ⟨H, ?_⟩
  funext ω
  have hVec := congrArg (fun X : torusIntegerRectifiableOneMeasures basis => vectorMeasureOneFormEval X.val ω.val) hW
  change vectorMeasureOneFormEval S.toVectorMeasure ω.val =
    vectorMeasureOneFormEval ((2 : ℕ) • W.val) ω.val at hVec
  rw [hS, vectorMeasureOneFormEval_add _ _ ω.val.continuous.measurable ω.val.norm_coe_le_norm, hQ, ← hV ω] at hVec
  change vectorMeasureOneFormEval ((2 : ℕ) • W.val) ω.val +
      areaDensityBoundary ω.val ω.property ((2 : ℕ) • v) =
    vectorMeasureOneFormEval R.toVectorMeasure ω.val + areaDensityBoundary ω.val ω.property u.val
  rw [← hVec, hvEq]
  change _ + _ = _ + areaDensityBoundary ω.val ω.property (f.val + (2 : ℝ) • v)
  have hScale : (2 : ℝ) • v = (2 : ℕ) • v := by
    rw [← Nat.cast_smul_eq_nsmul ℝ 2 v, Nat.cast_ofNat]
  rw [hScale, map_add, add_assoc]

/-- The ambient comparison detects zero in the uncompleted quotient on
presentations whose rectifiable remainder has finite signed endpoints. -/
theorem torusIntegralFlatOne_mk_eq_zero_iff_ambient_of_finiteEndpoint
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) (u : torusIntegerAreaDensities basis) :
    (QuotientAddGroup.mk (R.toRectifiableMeasure, u) : TorusIntegralFlatOneModTwo basis) = 0 ↔
      torusIntegerFlatPresentationReduction basis (R.toRectifiableMeasure, u) = 0 := by
  constructor
  · intro h
    simpa only [torusIntegralFlatOneAmbientComparison_mk, map_zero] using
      congrArg (torusIntegralFlatOneAmbientComparison basis) h
  · intro h
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((mem_torusEvenFlatPresentationRelations _).mpr
      (exists_half_torusIntegerFlatPresentation_of_finiteEndpoint_reduction_eq_zero R d hR u h))

end MinMax.FlatTorus
