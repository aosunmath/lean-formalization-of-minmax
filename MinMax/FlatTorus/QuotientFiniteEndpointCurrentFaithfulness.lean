import MinMax.FlatTorus.AffineRectifiableCurrentPush
import MinMax.FlatTorus.QuotientRectifiableMetricSingleSheet
import MinMax.FlatTorus.QuotientRelativeAmbientProjection
import MinMax.FlatTorus.TorusRectifiableCycleParityRigidity
import MinMax.FlatTorus.QuotientProjectedMetricRegularAction

/-!
# Finite-endpoint reverse comparison for affine torus quotients

This module transports arbitrary finite signed atomic boundaries through affine
rectifiable pushforwards, then halves the invariant orbit sum whenever the
original ambient mod-two class vanishes after relative projection.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set Topology
open MinMax.MetricCurrent

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem finiteVariation_finsetSum {ι : Type*} (s : Finset ι)
    (U : ι → VectorMeasure (Torus basis) Plane)
    (hU : ∀ i ∈ s, IsFiniteMeasure (U i).variation) :
    IsFiniteMeasure (∑ i ∈ s, U i).variation := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, VectorMeasure.variation_zero]
      infer_instance
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      let _ := hU i (Finset.mem_insert_self i s)
      let _ := ih fun j hj => hU j (Finset.mem_insert_of_mem hj)
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le

private theorem vectorMeasureOneFormEval_finsetSum {ι : Type*} (s : Finset ι)
    (U : ι → VectorMeasure (Torus basis) Plane)
    (hU : ∀ i ∈ s, IsFiniteMeasure (U i).variation)
    (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (∑ i ∈ s, U i) ω =
      ∑ i ∈ s, vectorMeasureOneFormEval (U i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, vectorMeasureOneFormEval_zero]
  | insert i s hi ih =>
      let _ := hU i (Finset.mem_insert_self i s)
      have hTail (j : ι) (hj : j ∈ s) : IsFiniteMeasure (U j).variation :=
        hU j (Finset.mem_insert_of_mem hj)
      let _ := finiteVariation_finsetSum s U hTail
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        vectorMeasureOneFormEval_add _ _ ω.continuous.measurable
          ω.norm_coe_le_norm, ih hTail]

/-- Reduction modulo two commutes with the direct rectifiable affine push;
no boundary hypothesis is needed. -/
theorem exists_integerRectifiableOne_push_modTwoClass
    (g : G) (R : TorusIntegerRectifiableOne basis) :
    ∃ Q : TorusIntegerRectifiableOne basis,
      Q.toVectorMeasure = A.pushVectorMeasure g R.toVectorMeasure ∧
      Q.modTwoClass = A.pushAmbientFlatChain g R.modTwoClass := by
  obtain ⟨Q, hQ, hOdd⟩ := A.exists_integerRectifiableOne_push g R
  refine ⟨Q, hQ, ?_⟩
  exact Q.modTwoClass_spec.unique Q.length_oddCarrier_lt_top
    (hOdd.symm ▸ A.hasTorusRectifiableCarrierClass_push g R.modTwoClass_spec)

/-- Affine pushforward transports a finite signed atomic boundary by the
underlying torus homeomorphism. -/
theorem hasTorusFiniteOrientedBoundary_pushVectorMeasure
    (g : G) (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) :
    HasTorusFiniteOrientedBoundary (A.pushVectorMeasure g R.toVectorMeasure)
      (d.mapDomain (A.smulHomeomorph g)) := by
  intro ψ hψ
  let e : C(Torus basis, Torus basis) := A.smulHomeomorph g
  let φ : C(Torus basis, ℝ) := ψ.comp e
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  let L := (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap
  have he (x : Plane) : e (x : Torus basis) = ((L x + t : Plane) : Torus basis) :=
    A.smul_homeomorph_lift g t ht x
  have hφ : φ ∈ differentiableTestAlgebra basis := by
    change ContDiff ℝ 1 (fun x : Plane => ψ (e (x : Torus basis)))
    simp_rw [he]
    have hLift : ContDiff ℝ 1 (fun x : Plane => ψ (x : Torus basis)) := hψ
    exact hLift.comp (L.contDiff.add contDiff_const)
  have hPull :
      A.pullbackOneForm g ⟨testDerivative ψ, continuous_testDerivative hψ⟩ =
        ⟨testDerivative φ, continuous_testDerivative hφ⟩ := by
    ext q v
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    change testDerivative ψ (e (x : Torus basis)) (L v) =
      testDerivative φ (x : Torus basis) v
    rw [testDerivative_coe, he x, testDerivative_coe]
    have hY := L.hasFDerivAt (x := x) |>.add_const t
    have hF := (hasFDerivAt_testDerivative hψ (L x + t)).comp x hY
    simpa only [φ, ContinuousMap.coe_comp, Function.comp_def, he, testDerivative_coe,
      ContinuousLinearMap.comp_apply] using congrArg (fun D : Plane →L[ℝ] ℝ => D v) hF.fderiv.symm
  have hEndpoint : endpointEval ψ (d.mapDomain (A.smulHomeomorph g)) = endpointEval φ d := by
    let P := Finsupp.mapDomain.addMonoidHom (M := ℤ) (A.smulHomeomorph g)
    have h : (endpointEval ψ).comp P = endpointEval φ := by
      apply Finsupp.addHom_ext
      intro x k
      simp only [AddMonoidHom.comp_apply, P, Finsupp.mapDomain.addMonoidHom_apply,
        Finsupp.mapDomain_single, endpointEval_single]
      rfl
    exact DFunLike.congr_fun h d
  let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
  change vectorMeasureOneFormEval (A.pushVectorMeasure g R.toVectorMeasure) ω = _
  rw [A.vectorMeasureOneFormEval_pushVectorMeasure g R.toVectorMeasure ω,
    show A.pullbackOneForm g ⟨testDerivative ψ, continuous_testDerivative hψ⟩ =
      ⟨testDerivative φ, continuous_testDerivative hφ⟩ from hPull]
  change vectorMeasureOneFormEval R.toVectorMeasure (testDerivative φ) = _
  rw [hR φ hφ, ← hEndpoint]

/-- The direct affine push has the transported finite endpoint and transported
ambient mod-two class simultaneously. -/
theorem exists_integerRectifiableOne_push_finiteBoundary
    (g : G) (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) :
    ∃ Q : TorusIntegerRectifiableOne basis,
      Q.toVectorMeasure = A.pushVectorMeasure g R.toVectorMeasure ∧
      HasTorusFiniteOrientedBoundary Q.toVectorMeasure
        (d.mapDomain (A.smulHomeomorph g)) ∧
      Q.modTwoClass = A.pushAmbientFlatChain g R.modTwoClass := by
  obtain ⟨Q, hQ, hClass⟩ := A.exists_integerRectifiableOne_push_modTwoClass g R
  refine ⟨Q, hQ, ?_, hClass⟩
  rw [hQ]
  exact A.hasTorusFiniteOrientedBoundary_pushVectorMeasure g R d hR

variable [Fintype G]

/-- If the relative projection of a finite-endpoint rectifiable current has
zero formal mod-two class, its invariant affine orbit sum is twice an integer
rectifiable current.  Effectiveness is not needed. -/
theorem exists_half_orbitSum_of_projectRelative_modTwoClass_eq_zero
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d)
    (hZero : A.projectRelativePolyhedralOneCompletion R.modTwoClass = 0) :
    ∃ S W : TorusIntegerRectifiableOne basis,
      S.toVectorMeasure = ∑ g : G, A.pushVectorMeasure g R.toVectorMeasure ∧
      (∀ h : G, A.pushVectorMeasure h S.toVectorMeasure = S.toVectorMeasure) ∧
      HasTorusFiniteOrientedBoundary S.toVectorMeasure
        (∑ g : G, d.mapDomain (A.smulHomeomorph g)) ∧
      S.modTwoClass = 0 ∧
      S.toVectorMeasure = (2 : ℕ) • W.toVectorMeasure := by
  classical
  choose Q hQ hQEnd hQClass using
    fun g : G => A.exists_integerRectifiableOne_push_finiteBoundary g R d hR
  let U : torusIntegerRectifiableOneMeasures basis :=
    ∑ g : G, (Q g).toRectifiableMeasure
  obtain ⟨S, hS⟩ := U.property
  have hSQ : S.toVectorMeasure = ∑ g : G, (Q g).toVectorMeasure := by
    exact hS.trans (map_sum (torusIntegerRectifiableOneMeasures basis).subtype _ _)
  have hMeasure : S.toVectorMeasure =
      ∑ g : G, A.pushVectorMeasure g R.toVectorMeasure := by
    rw [hSQ]
    exact Finset.sum_congr rfl fun g _ => hQ g
  have hInvariant (h : G) :
      A.pushVectorMeasure h S.toVectorMeasure = S.toVectorMeasure := by
    rw [hMeasure, map_sum]
    calc
      ∑ g : G, A.pushVectorMeasure h (A.pushVectorMeasure g R.toVectorMeasure) =
          ∑ g : G, A.pushVectorMeasure (h * g) R.toVectorMeasure := by
            apply Finset.sum_congr rfl
            intro g _
            exact (A.pushVectorMeasure_mul h g R.toVectorMeasure).symm
      _ = ∑ g : G, A.pushVectorMeasure g R.toVectorMeasure :=
        Equiv.sum_comp (Equiv.mulLeft h) fun g : G =>
          A.pushVectorMeasure g R.toVectorMeasure
  have hBoundary : HasTorusFiniteOrientedBoundary S.toVectorMeasure
      (∑ g : G, d.mapDomain (A.smulHomeomorph g)) := by
    intro ψ hψ
    rw [hSQ]
    calc
      vectorMeasureOneFormEval (∑ g : G, (Q g).toVectorMeasure) (testDerivative ψ) =
          ∑ g : G, vectorMeasureOneFormEval (Q g).toVectorMeasure (testDerivative ψ) :=
        vectorMeasureOneFormEval_finsetSum Finset.univ
          (fun g : G => (Q g).toVectorMeasure) (fun _ _ => inferInstance)
          ⟨testDerivative ψ, continuous_testDerivative hψ⟩
      _ = ∑ g : G, endpointEval ψ (d.mapDomain (A.smulHomeomorph g)) := by
        apply Finset.sum_congr rfl
        intro g _
        exact hQEnd g ψ hψ
      _ = endpointEval ψ (∑ g : G, d.mapDomain (A.smulHomeomorph g)) :=
        (map_sum (endpointEval ψ) _ _).symm
  have hGroup : S.toRectifiableMeasure = U := Subtype.ext hS
  have hClass : S.modTwoClass = A.orbitAmbientTransfer R.modTwoClass := by
    rw [← torusIntegerRectifiableOneReduction_of_presentation, hGroup]
    change torusIntegerRectifiableOneReduction basis
      (∑ g : G, (Q g).toRectifiableMeasure) = _
    rw [map_sum, A.orbitAmbientTransfer_apply]
    apply Finset.sum_congr rfl
    intro g _
    rw [torusIntegerRectifiableOneReduction_of_presentation, hQClass g]
  have hOrbitZero : A.orbitAmbientTransfer R.modTwoClass = 0 := by
    rw [← A.relativePolyhedralTransferOneCompletion_project, hZero, map_zero]
  have hClassZero : S.modTwoClass = 0 := hClass.trans hOrbitZero
  obtain ⟨V, hV⟩ := S.exists_half_of_finiteBoundary_modTwoClass_eq_zero
    (∑ g : G, d.mapDomain (A.smulHomeomorph g)) hBoundary hClassZero
  obtain ⟨W, hW⟩ := V.property
  have hDouble : S.toVectorMeasure = (2 : ℕ) • W.toVectorMeasure := by
    have h := congrArg Subtype.val hV
    change S.toVectorMeasure = (2 : ℕ) • V.val at h
    rw [← hW] at h
    exact h
  exact ⟨S, W, hMeasure, hInvariant, hBoundary, hClassZero, hDouble⟩

/-- The signed relative metric class of a projected rectifiable current with
finite signed torus endpoint is detected by its formal relative flat class. -/
theorem relativeProjectedRectifiableMetricClass_eq_zero_iff_of_finiteBoundary
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativeProjectedRectifiableMetricClass R = 0 ↔
      A.projectRelativePolyhedralOneCompletion R.modTwoClass = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  constructor
  · intro h
    rw [← A.relativeProjectedRectifiableMetricToCompletion_class hEffective R, h, map_zero]
  · intro hZero
    obtain ⟨S, W, hS, _, _, _, hDouble⟩ :=
      A.exists_half_orbitSum_of_projectRelative_modTwoClass_eq_zero R d hR hZero
    obtain ⟨F, hF, hInj, hImage, _, _, _, _⟩ := A.exists_borel_regularOrbit_sheet_partition
    obtain ⟨Q, _, hQ, _, hTests⟩ :=
      A.exists_quotientRectifiableMetricOneCurrent_on_sheet hEffective R F hF hInj hImage
    let V := W.restrict F hF
    have hBody : Q.toVectorMeasure = (2 : ℕ) • V.toVectorMeasure := by
      rw [hQ, ← hS, hDouble]
      change ((2 : ℕ) • W.toVectorMeasure).restrict F = (2 : ℕ) • (W.restrict F hF).toVectorMeasure
      rw [TorusIntegerRectifiableOne.toVectorMeasure_restrict, two_nsmul, VectorMeasure.restrict_add,
        two_nsmul]
    have hBody' : Q.toRectifiableMeasure = (2 : ℕ) • V.toRectifiableMeasure := Subtype.ext hBody
    have hAct := congrArg A.quotientRectifiableToMetricAction hBody'
    simp only [map_nsmul, A.quotientRectifiableToMetricAction_of_presentation] at hAct
    apply A.relativeProjectedRectifiableMetricClass_eq_zero_of_two_relativeTests R V
    intro f π hf
    rw [← hTests f π hf, hAct, two_nsmul, Pi.add_apply, Pi.add_apply, two_mul]

/-- Formal and metric equality agree between any two projected rectifiable
currents with finite signed torus endpoints. -/
theorem relativeProjectedRectifiableMetricClass_eq_iff_of_finiteBoundary
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R S : TorusIntegerRectifiableOne basis) (d e : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d)
    (hS : HasTorusFiniteOrientedBoundary S.toVectorMeasure e) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativeProjectedRectifiableMetricClass R = A.relativeProjectedRectifiableMetricClass S ↔
      A.projectRelativePolyhedralOneCompletion R.modTwoClass =
        A.projectRelativePolyhedralOneCompletion S.modTwoClass := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨D, hD⟩ := (R.toRectifiableMeasure - S.toRectifiableMeasure).property
  have hDMeasure : D.toVectorMeasure = R.toVectorMeasure - S.toVectorMeasure := hD
  have hDBoundary : HasTorusFiniteOrientedBoundary D.toVectorMeasure (d - e) := by
    intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    change vectorMeasureOneFormEval D.toVectorMeasure ω = _
    rw [hDMeasure, vectorMeasureOneFormEval_sub, map_sub]
    exact congrArg₂ (· - ·) (hR ψ hψ) (hS ψ hψ)
  have hDClass : A.relativeProjectedRectifiableMetricClass D =
      A.relativeProjectedRectifiableMetricClass R - A.relativeProjectedRectifiableMetricClass S := by
    have h : D.toRectifiableMeasure = R.toRectifiableMeasure - S.toRectifiableMeasure := Subtype.ext hD
    simpa only [map_sub, A.torusRectifiableToRelativeProjectedMetric_of_presentation] using
      congrArg A.torusRectifiableToRelativeProjectedMetric h
  have hFormal : A.projectRelativePolyhedralOneCompletion D.modTwoClass =
      A.projectRelativePolyhedralOneCompletion R.modTwoClass -
        A.projectRelativePolyhedralOneCompletion S.modTwoClass := by
    rw [← A.relativeProjectedRectifiableMetricToCompletion_class hEffective D,
      hDClass, map_sub, A.relativeProjectedRectifiableMetricToCompletion_class,
      A.relativeProjectedRectifiableMetricToCompletion_class]
  have h := A.relativeProjectedRectifiableMetricClass_eq_zero_iff_of_finiteBoundary
    hEffective D (d - e) hDBoundary
  rwa [hDClass, hFormal, sub_eq_zero, sub_eq_zero] at h

end MinMax.FlatTorus.AffineTorusAction
