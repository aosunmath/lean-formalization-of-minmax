import MinMax.FlatTorus.QuotientFiniteEndpointCurrentFaithfulness
import MinMax.FlatTorus.QuotientMetricAreaSingleSheet
import MinMax.FlatTorus.QuotientInvariantPolyhedralFlatCost

/-! # Orbit transfer of rectifiable remainders and integer area fillings -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set UniformSpace
open MinMax.MetricCurrent

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private noncomputable def signedAffineIntegerAreaDensity (g : G) :
    torusIntegerAreaDensities basis →+ torusIntegerAreaDensities basis where
  toFun u := ⟨A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u.val,
    A.ae_integer_transportDensity_det g u.val u.property⟩
  map_zero' := Subtype.ext (by simp [transportDensity])
  map_add' u v := Subtype.ext (by
    change A.transportDensity g _ (u.val + v.val) = A.transportDensity g _ u.val + A.transportDensity g _ v.val
    simp only [transportDensity, map_add, smul_add])

private theorem signedAffineIntegerAreaDensity_mul (g h : G) (u : torusIntegerAreaDensities basis) :
    A.signedAffineIntegerAreaDensity (g * h) u =
      A.signedAffineIntegerAreaDensity g (A.signedAffineIntegerAreaDensity h u) := by
  let _ := A.torusMulAction
  apply Subtype.ext
  apply Lp.ext
  let δ (k : G) := LinearMap.det (A.linear k).toLinearMap
  let v := A.transportDensity h (δ h) u.val
  have hδ : δ (g * h) = δ g * δ h := by
    change determinantHom (A.linear (g * h)) = determinantHom (A.linear g) * determinantHom (A.linear h)
    rw [map_mul, map_mul]
  have hmp := A.measurePreserving_flatArea_torusMulAction g⁻¹
  filter_upwards [A.ae_transportDensity (g * h) (δ (g * h)) u.val, A.ae_transportDensity g (δ g) v,
    hmp.quasiMeasurePreserving.ae (A.ae_transportDensity h (δ h) u.val)] with x h₁ h₂ h₃
  change A.transportDensity (g * h) (δ (g * h)) u.val x = A.transportDensity g (δ g) v x
  change v (A.smulHomeomorph g⁻¹ x) = δ h * u.val (A.smulHomeomorph h⁻¹ (A.smulHomeomorph g⁻¹ x)) at h₃
  have hx : A.smulHomeomorph (g * h)⁻¹ x = A.smulHomeomorph h⁻¹ (A.smulHomeomorph g⁻¹ x) := by
    change (g * h)⁻¹ • x = h⁻¹ • (g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]
  rw [h₁, h₂, h₃, hx, hδ, mul_assoc]

private theorem densityParity_signedAffineIntegerAreaDensity
    (g : G) (u : torusIntegerAreaDensities basis) :
    densityParity (A.signedAffineIntegerAreaDensity g u).val =
      A.transportDensity g 1 (densityParity u.val) := by
  let v := A.signedAffineIntegerAreaDensity g u
  let w := A.transportDensity g 1 u.val
  rw [A.transportDensity_one_densityParity]
  rcases det_isometry_eq_one_or_neg_one (A.linear g) with hDet | hDet
  · change densityParity (A.transportDensity g _ u.val) = _
    rw [hDet]
  · have hV : v.val = -w := by
      change A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u.val = -A.transportDensity g 1 u.val
      rw [hDet]
      simp only [transportDensity, neg_one_smul, one_smul]
    have hInt : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, w x = k := by
      have h := ae_integerDensity_neg v.property
      simpa only [hV, neg_neg] using h
    rw [hV, densityParity_neg _ hInt]

/-- The parity filling of an invariant signed top density is invariant
under the ordinary, unsigned affine action on indicators. -/
theorem transportIndicatorFilling_densityParity_of_signedInvariant
    (g : G) (u : torusIntegerAreaDensities basis)
    (hInv : A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u.val = u.val) :
    A.transportIndicatorFilling g (densityParityFilling u.val u.property) =
      densityParityFilling u.val u.property := by
  have h : A.signedAffineIntegerAreaDensity g u = u := Subtype.ext hInv
  apply Subtype.ext
  change A.transportDensity g 1 (densityParity u.val) = densityParity u.val
  rw [← A.densityParity_signedAffineIntegerAreaDensity, h]

/-- The mod-two boundary of a signed affine top-density push is the affine
push of the original mod-two boundary, without any boundary mass assumption. -/
private theorem ambientBoundary_signedAffineIntegerAreaDensity
    (g : G) (u : torusIntegerAreaDensities basis) :
    torusIntegerDensityAmbientBoundary basis (A.signedAffineIntegerAreaDensity g u) =
      A.pushAmbientFlatChain g (torusIntegerDensityAmbientBoundary basis u) := by
  let v := A.signedAffineIntegerAreaDensity g u
  change torusIndicatorBoundaryInAmbientCompletion basis
    (IndicatorFilling.project _ (densityParityFilling v.val v.property)) =
    A.pushAmbientFlatChain g (torusIndicatorBoundaryInAmbientCompletion basis
      (IndicatorFilling.project _ (densityParityFilling u.val u.property)))
  rw [A.pushAmbientFlatChain_indicatorBoundary, A.transportIndicatorComplementClass_project]
  exact congrArg (torusIndicatorBoundaryInAmbientCompletion basis)
    (congrArg (IndicatorFilling.project (latticeArea basis))
      (Subtype.ext (A.densityParity_signedAffineIntegerAreaDensity g u)))

variable [Fintype G]

/-- Transfer of a projected density boundary is the parity boundary of the
signed affine orbit sum of that density. -/
theorem relativeTransfer_projectedDensityBoundary_eq_of_signedOrbitSum
    (u v : torusIntegerAreaDensities basis)
    (hV : v.val = ∑ g : G, A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u.val) :
    A.relativePolyhedralTransferOneCompletion
      (A.projectRelativePolyhedralOneCompletion (torusIntegerDensityAmbientBoundary basis u)) =
        torusIntegerDensityAmbientBoundary basis v := by
  classical
  have hv : v = ∑ g : G, A.signedAffineIntegerAreaDensity g u := by
    apply Subtype.ext
    have hSum : (∑ g : G, A.signedAffineIntegerAreaDensity g u).val =
        ∑ g : G, A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u.val :=
      map_sum (torusIntegerAreaDensities basis).subtype _ _
    exact hV.trans hSum.symm
  rw [A.relativePolyhedralTransferOneCompletion_project, hv]
  simp only [map_sum, A.ambientBoundary_signedAffineIntegerAreaDensity, A.orbitAmbientTransfer_apply]

/-- The affine orbit sum of an integer rectifiable torus measure has an
integer rectifiable presentation whose parity class is the orbit transfer. -/
theorem exists_rectifiable_orbitSum_with_ambientClass (R : TorusIntegerRectifiableOne basis) :
    ∃ S : TorusIntegerRectifiableOne basis,
      S.toVectorMeasure = ∑ g : G, A.pushVectorMeasure g R.toVectorMeasure ∧
      S.modTwoClass = A.orbitAmbientTransfer R.modTwoClass := by
  classical
  choose Q hQ hClass using fun g : G => A.exists_integerRectifiableOne_push_modTwoClass g R
  let V := ∑ g : G, (Q g).toRectifiableMeasure
  obtain ⟨S, hS⟩ := V.property
  have hSum : S.toVectorMeasure = ∑ g : G, (Q g).toVectorMeasure :=
    hS.trans (map_sum (torusIntegerRectifiableOneMeasures basis).subtype _ _)
  refine ⟨S, by rw [hSum]; exact Finset.sum_congr rfl fun g _ => hQ g, ?_⟩
  have hV : S.toRectifiableMeasure = V := Subtype.ext hS
  rw [← torusIntegerRectifiableOneReduction_of_presentation, hV]
  change torusIntegerRectifiableOneReduction basis (∑ g : G, (Q g).toRectifiableMeasure) = _
  simp only [map_sum, torusIntegerRectifiableOneReduction_of_presentation, hClass, A.orbitAmbientTransfer_apply]

/-- Orbit transfer of any projected integral-flat torus presentation is
obtained by summing remainders with affine push and top densities with the
determinant sign. -/
theorem exists_integralFlatOrbitSum_presentation
    (R : TorusIntegerRectifiableOne basis) (u : torusIntegerAreaDensities basis) :
    ∃ (S : TorusIntegerRectifiableOne basis) (v : torusIntegerAreaDensities basis),
      S.toVectorMeasure = ∑ g : G, A.pushVectorMeasure g R.toVectorMeasure ∧
      v.val = ∑ g : G, A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u.val ∧
      (∀ g : G, A.pushVectorMeasure g S.toVectorMeasure = S.toVectorMeasure) ∧
      (∀ g : G, A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) v.val = v.val) ∧
      S.modTwoClass + torusIntegerDensityAmbientBoundary basis v =
        A.relativePolyhedralTransferOneCompletion
          (A.projectRelativePolyhedralOneCompletion (R.modTwoClass + torusIntegerDensityAmbientBoundary basis u)) := by
  classical
  obtain ⟨S, hS, hSClass⟩ := A.exists_rectifiable_orbitSum_with_ambientClass R
  let v := ∑ g : G, A.signedAffineIntegerAreaDensity g u
  have hV : v.val = ∑ g : G, A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u.val :=
    map_sum (torusIntegerAreaDensities basis).subtype _ _
  refine ⟨S, v, hS, hV, ?_, ?_, ?_⟩
  · intro g
    rw [hS, map_sum]
    simp_rw [← A.pushVectorMeasure_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h : G => A.pushVectorMeasure h R.toVectorMeasure)
  · intro g
    change (A.signedAffineIntegerAreaDensity g v).val = v.val
    apply congrArg Subtype.val
    dsimp only [v]
    rw [map_sum]
    simp_rw [← A.signedAffineIntegerAreaDensity_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h : G => A.signedAffineIntegerAreaDensity h u)
  · rw [A.relativePolyhedralTransferOneCompletion_project, map_add, hSClass]
    congr 1
    change torusIntegerDensityAmbientBoundary basis (∑ g : G, A.signedAffineIntegerAreaDensity g u) = _
    simp only [map_sum, A.ambientBoundary_signedAffineIntegerAreaDensity, A.orbitAmbientTransfer_apply]

set_option maxHeartbeats 650000 in
/-- The rectifiable orbit sum evaluates on an intrinsic quotient pair as
one copy of the original action for each affine lift. -/
private theorem quotientRectifiableMetricOneCurrent_action_orbitSum
    (R S : TorusIntegerRectifiableOne basis)
    (hS : S.toVectorMeasure = ∑ g : G, A.pushVectorMeasure g R.toVectorMeasure) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (A.quotientRectifiableMetricOneCurrent S).action =
      ∑ _ : G, (A.quotientRectifiableMetricOneCurrent R).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  choose Q hQ _ using fun g : G => A.exists_integerRectifiableOne_push g R
  have hSum : S.toRectifiableMeasure = ∑ g : G, (Q g).toRectifiableMeasure := by
    apply Subtype.ext
    change S.toVectorMeasure = (torusIntegerRectifiableOneMeasures basis).subtype
      (∑ g : G, (Q g).toRectifiableMeasure)
    rw [map_sum, hS]
    exact Finset.sum_congr rfl fun g _ => (hQ g).symm
  let M := A.quotientRectifiableToMetricAction
  have hAct : M S.toRectifiableMeasure = ∑ g : G, M (Q g).toRectifiableMeasure :=
    (congrArg M hSum).trans (map_sum M _ _)
  calc
    _ = M S.toRectifiableMeasure := (A.quotientRectifiableToMetricAction_of_presentation S).symm
    _ = ∑ g : G, M (Q g).toRectifiableMeasure := hAct
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      have hPush : (Q g).toVectorMeasure = A.pushVectorMeasure g⁻¹⁻¹ R.toVectorMeasure := by
        rw [inv_inv, hQ]
      exact (A.quotientRectifiableToMetricAction_of_presentation (Q g)).trans
        (A.quotientMetricOneCurrent_action_eq_of_inverse_push g⁻¹ R (Q g) hPush)

/-- Signed affine orbit transfer preserves the vanishing of all relative
Lipschitz-pair tests for a mixed projected flat presentation. -/
theorem relativeMetricTests_vanish_of_integralFlatOrbitSum
    (R S : TorusIntegerRectifiableOne basis) (u v : torusIntegerAreaDensities basis)
    (hS : S.toVectorMeasure = ∑ g : G, A.pushVectorMeasure g R.toVectorMeasure)
    (hV : v.val = ∑ g : G, A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u.val) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ f π, A.IsRelativeCoefficientTest f →
      (A.quotientRectifiableMetricOneCurrent R).action f π +
        A.quotientMetricAreaAction u.val (LipschitzTest.const 1) f π = 0) →
    ∀ f π, A.IsRelativeCoefficientTest f →
      (A.quotientRectifiableMetricOneCurrent S).action f π +
        A.quotientMetricAreaAction v.val (LipschitzTest.const 1) f π = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro h f π hf
  have hArea : A.quotientMetricAreaAction v.val (LipschitzTest.const 1) f π =
      ∑ _ : G, A.quotientMetricAreaAction u.val (LipschitzTest.const 1) f π := by
    rw [hV]
    unfold quotientMetricAreaAction
    rw [torusDensityCurrentAction_finset_sum]
    exact Finset.sum_congr rfl fun g _ =>
      congrFun (congrFun (congrFun (A.quotientMetricAreaAction_transportDensity g u.val) _) f) π
  rw [A.quotientRectifiableMetricOneCurrent_action_orbitSum R S hS, hArea]
  simp only [Finset.sum_apply, ← Finset.sum_add_distrib, h f π hf, Finset.sum_const_zero]

end MinMax.FlatTorus.AffineTorusAction
