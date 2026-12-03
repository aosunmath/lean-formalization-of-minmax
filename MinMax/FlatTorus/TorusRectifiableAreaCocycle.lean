import MinMax.FlatTorus.TorusExtremeAreaContinuity
import MinMax.FlatTorus.TorusRectifiableCycleParityRigidity
import MinMax.FlatTorus.TorusRectifiableInessentialFilling
import MinMax.FlatTorus.TorusRectifiablePolygonStrata

/-! # Canonical signed area of rectifiable half-differences -/

namespace MinMax.FlatTorus

open MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- On a common inessential carrier, rectifiable half-differences of equal
mod-two classes give the real cocycle of their canonical signed areas. -/
theorem exists_rectifiable_halfDifference_areaCocycle {I : Type*}
    (U : I → TorusIntegerRectifiableOne basis)
    (hU : ∀ i, HasTorusFiniteOrientedBoundary (U i).toVectorMeasure 0)
    (hClass : ∀ i j, (U i).modTwoClass = (U j).modTwoClass)
    {H : Set (Torus basis)} (hH : MeasurableSet H)
    (hHL : (μH[1] : Measure (Torus basis)) H < ∞) (hHI : MeasuredArcInessential H)
    (hAC : ∀ i j, (((1 / 2 : ℝ) • ((U i).toVectorMeasure - (U j).toVectorMeasure))).variation ≪
      (μH[1] : Measure (Torus basis)).restrict H) :
    ∃ D : I → I → torusRectifiableCyclesOn basis H,
      (∀ i j, (D i j).val = (1 / 2 : ℝ) • ((U i).toVectorMeasure - (U j).toVectorMeasure)) ∧
      ∀ i j k, torusRectifiableInessentialArea hH hHL hHI (D i j) +
        torusRectifiableInessentialArea hH hHL hHI (D j k) = torusRectifiableInessentialArea hH hHL hHI (D i k) := by
  have hExists (i j : I) : ∃ V : torusRectifiableCyclesOn basis H,
      V.val = (1 / 2 : ℝ) • ((U i).toVectorMeasure - (U j).toVectorMeasure) := by
    obtain ⟨Q, hQ⟩ := exists_half_rectifiable_sub_of_modTwoClass_eq_of_same_endpoints (U i) (U j) 0
      (hU i) (hU j) (hClass i j)
    let V := (1 / 2 : ℝ) • ((U i).toVectorMeasure - (U j).toVectorMeasure)
    have hEq : V = Q.val := by
      have h := congrArg Subtype.val hQ
      change (U i).toVectorMeasure - (U j).toVectorMeasure = (2 : ℕ) • Q.val at h
      change (1 / 2 : ℝ) • ((U i).toVectorMeasure - (U j).toVectorMeasure) = Q.val
      rw [h, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
        one_smul]
    have hClosed : HasTorusFiniteOrientedBoundary V 0 := by
      intro ψ hψ
      let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
      change vectorMeasureOneFormEval ((1 / 2 : ℝ) • ((U i).toVectorMeasure - (U j).toVectorMeasure)) ω = _
      rw [vectorMeasureOneFormEval_smul, vectorMeasureOneFormEval_sub]
      change (1 / 2 : ℝ) * (vectorMeasureOneFormEval (U i).toVectorMeasure (testDerivative ψ) -
        vectorMeasureOneFormEval (U j).toVectorMeasure (testDerivative ψ)) = _
      rw [hU i ψ hψ, hU j ψ hψ, sub_self, mul_zero, map_zero]
    exact ⟨⟨V, hEq.symm ▸ Q.property, hClosed, hAC i j⟩, rfl⟩
  choose D hD using hExists
  refine ⟨D, hD, fun i j k => ?_⟩
  have hAdd : D i j + D j k = D i k := by
    apply Subtype.ext
    change (D i j).val + (D j k).val = (D i k).val
    rw [hD, hD, hD]
    exact (smul_add (1 / 2 : ℝ) _ _).symm.trans
      (congrArg (fun Z : VectorMeasure (Torus basis) Plane => (1 / 2 : ℝ) • Z) (sub_add_sub_cancel _ _ _))
  rw [← map_add, hAdd]

/-- Mass-attaining rectifiable representatives of a common extreme half-label
have a canonical real area cocycle on a finite-length inessential carrier. -/
theorem exists_rectifiable_areaCocycle_of_common_extreme_label
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ U : TorusIntegerRectifiableOne basis,
      HasTorusFiniteOrientedBoundary U.toVectorMeasure 0 ∧
      U.modTwoClass = torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f) ∧
      U.toVectorMeasure.variation.real univ = W.variation.real univ ∧ U.toVectorMeasure univ = (2 : ℝ) • (z : Plane))
    (z : lattice basis) (hz : (z : Plane) ∈ P.carrier.extremePoints ℝ)
    {m : ℕ} (hm : 0 < m) (U : Fin m → TorusIntegerRectifiableOne basis)
    (hU : ∀ j, HasTorusFiniteOrientedBoundary (U j).toVectorMeasure 0)
    (hClass : ∀ j, (U j).modTwoClass =
      torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f))
    (hMass : ∀ j, (U j).toVectorMeasure.variation.real univ = W.variation.real univ)
    (hLabel : ∀ j, (U j).toVectorMeasure univ = (2 : ℝ) • (z : Plane)) :
    ∃ (H : Set (Torus basis)) (hH : MeasurableSet H)
      (hHL : (μH[1] : Measure (Torus basis)) H < ∞) (hHI : MeasuredArcInessential H)
      (D : Fin m → Fin m → torusRectifiableCyclesOn basis H),
      (∀ i j, (D i j).val = (1 / 2 : ℝ) • ((U i).toVectorMeasure - (U j).toVectorMeasure)) ∧
      ∀ i j k, torusRectifiableInessentialArea hH hHL hHI (D i j) +
        torusRectifiableInessentialArea hH hHL hHI (D j k) = torusRectifiableInessentialArea hH hHL hHI (D i k) := by
  obtain ⟨S, hS, _, hCarrier, _⟩ := exists_rectifiableCarrierClass_of_areaIndicatorBoundary f W hW
  have hRep (j : Fin m) : IsTorusDensityRepresentative (U j).toVectorMeasure
      (IndicatorFilling.project (latticeArea basis) f) (W.variation.real univ) :=
    ((U j).isTorusDensityRepresentative_iff_ambientBoundary (hU j) _ _).mpr ⟨hClass j, hMass j⟩
  obtain ⟨H, hH, hHL, hHI, hFam⟩ := exists_common_inessentialCarrier_of_extreme_halfDifferences
    f W hW hS hCarrier P (fun w => (hP w).trans (density_halfLabel_iff_rectifiable_halfLabel _ _ w).symm)
    z hz hm (fun j => (U j).toVectorMeasure) hRep hLabel
  have hAC (i j : Fin m) : (((1 / 2 : ℝ) • ((U i).toVectorMeasure - (U j).toVectorMeasure))).variation ≪
      (μH[1] : Measure (Torus basis)).restrict H := by
    let _ : IsFiniteMeasure (((1 / 2 : ℝ) • ((U i).toVectorMeasure - (U j).toVectorMeasure))).variation := by
      rw [VectorMeasure.variation_smul]
      have : IsFiniteMeasure ((U i).toVectorMeasure - (U j).toVectorMeasure).variation :=
        isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
      infer_instance
    obtain ⟨F, hF, hFL⟩ := hFam i j
    have hSub : (⋃ l, range (F.loop l)) ⊆ H := iUnion_subset F.supported
    exact (F.variation_carrier_data hF hFL).2.2.2.trans
      (Measure.restrict_mono hSub le_rfl).absolutelyContinuous
  obtain ⟨D, hD, hAdd⟩ := exists_rectifiable_halfDifference_areaCocycle U hU
    (fun i j => (hClass i).trans (hClass j).symm) hH hHL hHI hAC
  exact ⟨H, hH, hHL, hHI, D, hD, hAdd⟩

/-- The continuous area on an extreme label equals the normalized area of the
canonical additive filling of every admissible rectifiable half-difference. -/
theorem exists_continuous_rectifiableHalfDifferenceArea_of_extreme_label
    {X : Type*} [TopologicalSpace X] [SequentialSpace X]
    (f : X → IndicatorFilling (latticeArea basis))
    (W : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (W x).variation]
    (hW : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (W x) ω.val)
    (hm : Continuous fun x => (W x).variation.real univ)
    (S : X → Set (Torus basis)) (hS : ∀ x, MeasurableSet (S x))
    (hCarrier : ∀ x, (W x).variation = (μH[1] : Measure (Torus basis)).restrict (S x))
    (P : X → LatticePolygon basis)
    (hP : ∀ x w, w ∈ (P x).generators ↔ ∃ R : TorusIntegerRectifiableOne basis,
      HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
      R.modTwoClass = torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) (f x)) ∧
      R.toVectorMeasure.variation.real univ = (W x).variation.real univ ∧ R.toVectorMeasure univ = (2 : ℝ) • (w : Plane))
    (z : lattice basis) (hz : ∀ x, (z : Plane) ∈ (P x).carrier.extremePoints ℝ)
    (U V : X → TorusIntegerRectifiableOne basis)
    (hU : ∀ x, HasTorusFiniteOrientedBoundary (U x).toVectorMeasure 0 ∧
      (U x).modTwoClass = torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) (f x)) ∧
      (U x).toVectorMeasure.variation.real univ = (W x).variation.real univ)
    (hV : ∀ x, HasTorusFiniteOrientedBoundary (V x).toVectorMeasure 0 ∧
      (V x).modTwoClass = torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) (f x)) ∧
      (V x).toVectorMeasure.variation.real univ = (W x).variation.real univ)
    (hUL : ∀ x, (U x).toVectorMeasure univ = (2 : ℝ) • (z : Plane))
    (hVL : ∀ x, (V x).toVectorMeasure univ = (2 : ℝ) • (z : Plane))
    (hUC : ∀ ω : SmoothTorusOneForm basis, Continuous fun x => vectorMeasureOneFormEval (U x).toVectorMeasure ω.val)
    (hVC : ∀ ω : SmoothTorusOneForm basis, Continuous fun x => vectorMeasureOneFormEval (V x).toVectorMeasure ω.val) :
    ∃ a : C(X, ℝ), ∀ (x : X) {H : Set (Torus basis)} (hH : MeasurableSet H)
      (hHL : (μH[1] : Measure (Torus basis)) H < ∞) (hHI : MeasuredArcInessential H)
      (Q : torusRectifiableCyclesOn basis H)
      (_ : Q.val = (1 / 2 : ℝ) • ((U x).toVectorMeasure - (V x).toVectorMeasure)),
      a x = torusRectifiableInessentialArea hH hHL hHI Q := by
  obtain ⟨a, ha⟩ := exists_continuous_canonicalHalfDifferenceArea_of_extreme_label f W hW hm S hS hCarrier P
    (fun x w => (hP x w).trans (density_halfLabel_iff_rectifiable_halfLabel _ _ w).symm) z hz
    (fun x => (U x).toVectorMeasure) (fun x => (V x).toVectorMeasure)
    (fun x => ((U x).isTorusDensityRepresentative_iff_ambientBoundary (hU x).1 _ _).mpr (hU x).2)
    (fun x => ((V x).isTorusDensityRepresentative_iff_ambientBoundary (hV x).1 _ _).mpr (hV x).2)
    hUL hVL hUC hVC
  refine ⟨a, fun x H hH hHL hHI Q hQ => ?_⟩
  obtain ⟨R, hR⟩ := Q.property.1
  obtain ⟨K, hK, _, _, hKL, hKI, D, hD, _⟩ := R.exists_inessential_loopFilling_of_cycle
    (hR ▸ Q.property.2.1) hH hHL hHI (hR ▸ Q.property.2.2)
  have hD' : D.Represents Q.val := hR ▸ hD
  have hRep : D.Represents ((1 / 2 : ℝ) • ((U x).toVectorMeasure - (V x).toVectorMeasure)) := hQ ▸ hD'
  rw [ha x hK hKL hKI ⟨D, hRep⟩]
  unfold canonicalLoopFamilyArea torusRectifiableInessentialArea
  change (∫ q, canonicalLoopFamilyFilling hKL hKI.arcInessential ⟨D, hRep⟩ q ∂latticeArea basis) /
    |signedLatticeArea basis| = (∫ q, (torusRectifiableInessentialFilling hH hHL hHI Q).val q ∂latticeArea basis) /
      |signedLatticeArea basis|
  rw [canonicalLoopFamilyFilling_eq hKL hKI.arcInessential ⟨D, hRep⟩ hRep,
    torusRectifiableInessentialFilling_eq_family hH hHL hHI Q hK hKL hKI hD']

end MinMax.FlatTorus
