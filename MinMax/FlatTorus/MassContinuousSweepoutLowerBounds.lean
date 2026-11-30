import MinMax.FlatTorus.IndicatorWidthLowerBounds
import MinMax.FlatTorus.QuotientMassMetric

/-!
# Polygon lower bounds in the mass metric

Mass-continuous families are flat-continuous and have continuous scalar
perimeter, so the polygon lower bounds apply directly to them.
-/

namespace MinMax.FlatTorus

open MeasureTheory ProjectiveSignSimplices Set TopologicalSpace
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Forget the mass topology on finite-perimeter torus indicator classes. -/
noncomputable def torusMassClassToFlat :
    letI := torusIndicatorMassMetric (basis := basis)
    C(FinitePerimeterIndicatorClass basis, IndicatorFilling.ComplementQuotient (latticeArea basis)) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := torusIndicatorFlatMetric (basis := basis)
  exact ⟨FinitePerimeterIndicatorClass.val, lipschitzWith_flatClass_of_torusMass.continuous⟩

/-- Real perimeter is 1-Lipschitz for the symmetric-difference mass metric. -/
theorem lipschitzWith_torusFinitePerimeterClassPerimeter :
    letI := torusIndicatorMassMetric (basis := basis)
    LipschitzWith 1 (torusFinitePerimeterClassPerimeter (basis := basis)) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  change |torusFinitePerimeterClassPerimeter a - torusFinitePerimeterClassPerimeter b| ≤
    torusIndicatorMassDist a b
  exact abs_classPerimeter_sub_le_massDist a b

/-- A compact detecting mass-continuous torus family reaches the polygon width. -/
theorem exists_polygonWidth_le_of_massContinuous_detection
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    (n : ℕ) (hμ : latticeArea basis univ ≠ 0) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∀ (b : C(X, FinitePerimeterIndicatorClass basis)),
      DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project (latticeArea basis) hμ)
        n (torusMassClassToFlat.comp b) →
      ∃ x, polygonWidth basis (n + 1) ≤ torusIndicatorClassPerimeter (b x).val := by
  let _ := torusIndicatorMassMetric (basis := basis)
  intro b hDetect
  let μ := latticeArea basis
  have hChoice (x : X) : ∃ f, IndicatorFilling.project μ f = (b x).val :=
    Quotient.mk''_surjective (b x).val
  choose f hf using hChoice
  have hClass : Continuous (fun x => IndicatorFilling.project μ (f x)) := by
    rw [show (fun x => IndicatorFilling.project μ (f x)) = fun x => (b x).val from funext hf]
    exact (torusMassClassToFlat.comp b).continuous
  have hMap : (⟨_, hClass⟩ : C(X, IndicatorFilling.ComplementQuotient μ)) =
      torusMassClassToFlat.comp b := ContinuousMap.ext hf
  have hPerim (x : X) : torusAreaDensityPerimeter (f x).val = torusIndicatorClassPerimeter (b x).val := by
    rw [← hf x, torusIndicatorClassPerimeter_project]
  have hFin (x : X) : torusAreaDensityPerimeter (f x).val ≠ ∞ :=
    (hPerim x).trans_ne (b x).property
  have hMass : Continuous (fun x => (torusAreaDensityPerimeter (f x).val).toReal) := by
    simp_rw [hPerim]
    exact lipschitzWith_torusFinitePerimeterClassPerimeter.continuous.comp b.continuous
  obtain ⟨x, hx⟩ := exists_polygonWidth_le_perimeter_of_complement_detection n f hClass hFin hMass
    (hMap.symm ▸ hDetect)
  exact ⟨x, (hPerim x) ▸ hx⟩

variable {G : Type*} [Group G] [Finite G]

/-- Forget the mass topology on finite-perimeter quotient indicator classes. -/
noncomputable def quotientMassClassToFlat [MulAction G (Torus basis)] :
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    C(FinitePerimeterQuotientIndicatorClass G basis,
      IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)) := by
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  have hL : LipschitzWith ⟨max 0 (torusFillingPoincareConstant basis), le_max_left _ _⟩
      (FinitePerimeterQuotientIndicatorClass.val (G := G) (basis := basis)) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change quotientLiftedIndicatorFlatDist a.val b.val ≤
      max 0 (torusFillingPoincareConstant basis) * quotientIndicatorMassDist a b
    exact (quotientLiftedIndicatorFlatDist_le_massDist a b).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (show 0 ≤ dist a b from dist_nonneg))
  exact ⟨FinitePerimeterQuotientIndicatorClass.val, hL.continuous⟩

namespace AffineTorusAction

/-- A compact detecting mass-continuous quotient family reaches the quotient polygon width. -/
theorem exists_quotientPolygonWidth_le_of_massContinuous_detection
    (A : AffineTorusAction G basis)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    (n : ℕ) :
    letI := A.torusMulAction
    letI := A.frequencyMulAction
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∀ (hμ : torusOrbitArea G basis univ ≠ 0) (b : C(X, FinitePerimeterQuotientIndicatorClass G basis)),
      DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project (torusOrbitArea G basis) hμ)
        n (quotientMassClassToFlat.comp b) →
      ∃ x, quotientPolygonWidth A.frequencyPhase (n + 1) ≤
        torusIndicatorClassPerimeter (liftTorusOrbitFillingClass (b x).val) / (Nat.card G : ℝ≥0∞) := by
  let _ := A.torusMulAction
  let _ := A.frequencyMulAction
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := torusIndicatorMassMetric (basis := basis)
  intro hμ b hDetect
  let μ := torusOrbitArea G basis
  have hChoice (x : X) : ∃ f, IndicatorFilling.project μ f = (b x).val :=
    Quotient.mk''_surjective (b x).val
  choose f hf using hChoice
  have hClass : Continuous (fun x => IndicatorFilling.project μ (f x)) := by
    rw [show (fun x => IndicatorFilling.project μ (f x)) = fun x => (b x).val from funext hf]
    exact (quotientMassClassToFlat.comp b).continuous
  have hMap : (⟨_, hClass⟩ : C(X, IndicatorFilling.ComplementQuotient μ)) =
      quotientMassClassToFlat.comp b := ContinuousMap.ext hf
  have hPerim (x : X) : torusAreaDensityPerimeter (liftTorusOrbitFilling (f x)).val =
      torusIndicatorClassPerimeter (liftTorusOrbitFillingClass (b x).val) := by
    rw [← hf x, liftTorusOrbitFillingClass_project, torusIndicatorClassPerimeter_project]
  have hFin (x : X) : torusAreaDensityPerimeter (liftTorusOrbitFilling (f x)).val ≠ ∞ :=
    (hPerim x).trans_ne (b x).property
  have hMass : Continuous (fun x => (torusAreaDensityPerimeter (liftTorusOrbitFilling (f x)).val).toReal) := by
    simp_rw [hPerim]
    exact lipschitzWith_torusFinitePerimeterClassPerimeter.continuous.comp
      (lipschitzWith_liftQuotientMassClass.continuous.comp b.continuous)
  obtain ⟨x, hx⟩ := A.exists_quotientPolygonWidth_le_perimeter_of_complement_detection n f hClass
    (hMap.symm ▸ hDetect) hFin hMass
  exact ⟨x, (hPerim x) ▸ hx⟩

end AffineTorusAction

end MinMax.FlatTorus
