import MinMax.FlatTorus.TorusRectifiableCycleWindingParity
import MinMax.FlatTorus.TorusIntegralFlatRectifiableParity

/-! # Parity rigidity for closed rectifiable torus chains -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

private noncomputable def emptyTorusFilling (basis : LatticeBasis) : IndicatorFilling (latticeArea basis) :=
  ⟨0, (Lp.coeFn_zero ℝ 1 (latticeArea basis)).mono fun _ h => Or.inl h⟩

private theorem emptyTorusFilling_ambientBoundary (basis : LatticeBasis) :
    torusIndicatorBoundaryInAmbientCompletion basis
      (IndicatorFilling.project (latticeArea basis) (emptyTorusFilling basis)) = 0 := by
  rw [torusIndicatorBoundaryInAmbientCompletion_of_polyhedralIndicator _ (zero_mem _)]
  change (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis 0) : TorusAmbientFlatChains basis) = 0
  rw [map_zero, map_zero, UniformSpace.Completion.coe_zero]

private theorem torusDensityParity_boundary_eq_zero_of_ambientBoundary_eq_zero
    (u : torusIntegerAreaDensities basis) (hu : torusIntegerDensityAmbientBoundary basis u = 0)
    (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property (densityParity u.val) = 0 := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  let μ := latticeArea basis
  let f : IndicatorFilling μ := densityParityFilling u.val u.property
  let o := emptyTorusFilling basis
  have hProj : IndicatorFilling.project μ f = IndicatorFilling.project μ o :=
    isometry_torusIndicatorBoundaryInAmbientCompletion.injective (hu.trans (emptyTorusFilling_ambientBoundary basis).symm)
  rcases (IndicatorFilling.project_eq_iff μ).mp hProj with he | he
  · change areaDensityBoundary ω.val ω.property f.val = _
    rw [he, show o.val = 0 from rfl, map_zero]
  · change areaDensityBoundary ω.val ω.property f.val = _
    rw [he]
    change areaDensityBoundary ω.val ω.property (Lp.const 1 μ (1 : ℝ) - 0) = _
    rw [sub_zero, areaDensityBoundary_const 1 ω]

/-- A closed rectifiable torus current of zero ambient class modulo two
has an integer rectifiable half. -/
theorem TorusIntegerRectifiableOne.exists_half_of_cycle_modTwoClass_eq_zero
    (R : TorusIntegerRectifiableOne basis) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0)
    (hZero : R.modTwoClass = 0) :
    ∃ W : torusIntegerRectifiableOneMeasures basis, R.toRectifiableMeasure = (2 : ℕ) • W := by
  obtain ⟨w, hw⟩ := (R.modTwoClass_mem_ambientBoundary_iff_even_winding hR).mp
    ⟨_, (emptyTorusFilling_ambientBoundary basis).trans hZero.symm⟩
  obtain ⟨_, u, hu⟩ := R.exists_relativeDensity_of_cycle hR
  let U : torusIntegerAreaDensities basis := ⟨u, hu.1⟩
  have hU : torusIntegerDensityAmbientBoundary basis U = 0 :=
    (R.modTwoClass_eq_boundary_of_even_winding w hw U hu).symm.trans hZero
  obtain ⟨v, hv, hSplit⟩ := exists_integralDensity_parity_decomposition u hu.1
  let P := torusPolyhedralLatticeReference basis w
  let Y := (1 / 2 : ℝ) • R.toVectorMeasure - P.val
  let _ : IsFiniteMeasure (((1 / 2 : ℝ) • R.toVectorMeasure).variation) := by infer_instance
  let _ : IsFiniteMeasure Y.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hTrace (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property v =
      vectorMeasureOneFormEval Y ω.val := by
    have h := hu.2 ω.val ω.property
    have hConst := torusDensityParity_boundary_eq_zero_of_ambientBoundary_eq_zero U hU ω
    change areaDensityBoundary ω.val ω.property (densityParity u) = 0 at hConst
    rw [hSplit, map_add, hConst, zero_add, map_smul, smul_eq_mul, hw,
      latticeReferenceEval_add] at h
    change _ = vectorMeasureOneFormEval ((1 / 2 : ℝ) • R.toVectorMeasure - P.val) ω.val
    rw [vectorMeasureOneFormEval_sub, vectorMeasureOneFormEval_smul, eval_torusPolyhedralLatticeReference]
    linarith only [h]
  obtain ⟨Q, hQ⟩ := exists_integerRectifiableOne_of_areaIntegerDensityBoundary v hv Y hTrace
  let P' : torusIntegerRectifiableOneMeasures basis :=
    ⟨P.val, torusPolyhedralOneChains_le_integerRectifiable P.property⟩
  refine ⟨Q.toRectifiableMeasure + P', Subtype.ext ?_⟩
  change R.toVectorMeasure = (2 : ℕ) • (Q.toVectorMeasure + P.val)
  rw [hQ, show Y = (1 / 2 : ℝ) • R.toVectorMeasure - P.val from rfl, sub_add_cancel,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_smul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]

/-- Equal ambient mod-two classes of rectifiable currents with the same finite signed
boundary imply exact even divisibility of their oriented difference. -/
theorem exists_half_rectifiable_sub_of_modTwoClass_eq_of_same_endpoints
    (R Q : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d)
    (hQ : HasTorusFiniteOrientedBoundary Q.toVectorMeasure d) (hClass : R.modTwoClass = Q.modTwoClass) :
    ∃ W : torusIntegerRectifiableOneMeasures basis, R.toRectifiableMeasure - Q.toRectifiableMeasure = (2 : ℕ) • W := by
  obtain ⟨S, hS⟩ := (R.toRectifiableMeasure - Q.toRectifiableMeasure).property
  have hGroup : R.toRectifiableMeasure - Q.toRectifiableMeasure = S.toRectifiableMeasure := Subtype.ext hS.symm
  have hClosed : HasTorusFiniteOrientedBoundary S.toVectorMeasure 0 := by
    intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    change vectorMeasureOneFormEval S.toVectorMeasure ω = _
    rw [hS]
    change vectorMeasureOneFormEval (R.toVectorMeasure - Q.toVectorMeasure) ω = _
    rw [vectorMeasureOneFormEval_sub]
    change vectorMeasureOneFormEval R.toVectorMeasure (testDerivative ψ) -
      vectorMeasureOneFormEval Q.toVectorMeasure (testDerivative ψ) = _
    rw [hR ψ hψ, hQ ψ hψ, sub_self, map_zero]
  have hZero : S.modTwoClass = 0 := by
    rw [← torusIntegerRectifiableOneReduction_of_presentation, ← hGroup, map_sub,
      torusIntegerRectifiableOneReduction_of_presentation, torusIntegerRectifiableOneReduction_of_presentation,
      hClass, sub_self]
  rw [hGroup]
  exact S.exists_half_of_cycle_modTwoClass_eq_zero hClosed hZero

/-- Equal ambient mod-two classes of rectifiable representatives with the same
finite signed boundary have the same odd carrier up to length zero. -/
theorem oddCarrier_ae_eq_of_modTwoClass_eq_of_same_endpoints
    (R Q : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d)
    (hQ : HasTorusFiniteOrientedBoundary Q.toVectorMeasure d) (hClass : R.modTwoClass = Q.modTwoClass) :
    R.oddCarrier =ᵐ[(μH[1] : Measure (Torus basis))] Q.oddCarrier := by
  obtain ⟨W, hW⟩ := exists_half_rectifiable_sub_of_modTwoClass_eq_of_same_endpoints R Q d hR hQ hClass
  apply oddCarrier_ae_eq_of_integralFlatOne_eq
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply (mem_torusEvenFlatPresentationRelations _).mpr
  refine ⟨(W, 0), congrArg (torusIntegerFlatPresentationEval basis) ?_⟩
  apply Prod.ext
  · exact hW.symm
  · simp

end MinMax.FlatTorus
