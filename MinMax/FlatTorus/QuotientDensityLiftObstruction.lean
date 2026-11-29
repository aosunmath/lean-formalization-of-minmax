import MinMax.FlatTorus.QuotientBoundaryMeasure
import MinMax.FlatTorus.QuotientDensityObstruction

/-!
# Applying the density obstruction to lifted quotient fillings

A quotient family and its complement cover pull back to the invariant
family used in the lower bound. Total boundary mass and its continuity
can both be expressed in the quotient normalization.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A quotient filling family with finite multiplicity-one boundaries after
pullback reaches the quotient polygon width when its cover detects degree `n + 1`. -/
theorem exists_quotientPolygonWidth_le_quotientBoundaryMeasure_of_detection
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [AddAction (ZMod 2) Z]
    (π : C(Z, X)) (hπ : IsAddQuotientCoveringMap π (ZMod 2)) (n : ℕ)
    (hDetect : ProjectiveSignSimplices.DetectsCoverPower hπ n (ContinuousMap.id X)) :
    letI := A.torusMulAction
    let ν := torusOrbitArea G basis
    ∀ (f : X → IndicatorFilling ν)
      (_ : Continuous fun x => IndicatorFilling.project ν (f x))
      (E : C(Z, IndicatorFilling ν))
      (_ : ∀ z, IndicatorFilling.project ν (E z) = IndicatorFilling.project ν (f (π z)))
      (_ : ∀ z, E ((1 : ZMod 2) +ᵥ z) = IndicatorFilling.complement ν (E z))
      (W : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (W x).variation]
      (_ : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property
        (liftTorusOrbitFilling (f x)).val = vectorMeasureOneFormEval (W x) ω.val)
      (_ : Continuous fun x => (A.quotientBoundaryMeasure (W x)).real univ)
      (S : X → Set (Torus basis)) (_ : ∀ x, MeasurableSet (S x))
      (_ : ∀ x, (W x).variation = (μH[1] : Measure (Torus basis)).restrict (S x)),
    letI := A.frequencyMulAction
    ∃ x, quotientPolygonWidth A.frequencyPhase (n + 1) ≤ A.quotientBoundaryMeasure (W x) univ := by
  let := A.torusMulAction
  intro ν f hClass E hE hComp W hFinite hW hm S hS hCarrier
  let := A.frequencyMulAction
  let μ := latticeArea basis
  let lift := liftTorusOrbitFilling (G := G) (basis := basis)
  let F : C(Z, IndicatorFilling μ) := ⟨lift ∘ E, continuous_liftTorusOrbitFilling.comp E.continuous⟩
  have hClass' : Continuous fun x => IndicatorFilling.project μ (lift (f x)) := by
    change Continuous ((liftTorusOrbitFillingClass (G := G) (basis := basis)) ∘
      fun x => IndicatorFilling.project ν (f x))
    exact (liftTorusOrbitFillingClass (G := G) (basis := basis)).continuous.comp hClass
  have hF (z : Z) : IndicatorFilling.project μ (F z) = IndicatorFilling.project μ (lift (f (π z))) := by
    change IndicatorFilling.project μ (lift (E z)) = _
    rw [← liftTorusOrbitFillingClass_project, ← liftTorusOrbitFillingClass_project, hE]
  have hFComp (z : Z) : F ((1 : ZMod 2) +ᵥ z) = IndicatorFilling.complement μ (F z) := by
    change lift (E ((1 : ZMod 2) +ᵥ z)) = IndicatorFilling.complement μ (lift (E z))
    rw [hComp]
    exact liftTorusOrbitFilling_complement (E z)
  have hMass (x : X) : A.quotientBoundaryMeasure (W x) univ =
      (W x).variation univ / (Nat.card G : ℝ≥0∞) := by
    rw [A.quotientBoundaryMeasure_apply (W x) _ MeasurableSet.univ, preimage_univ]
  have hMassReal (x : X) : (W x).variation.real univ =
      (Nat.card G : ℝ) * (A.quotientBoundaryMeasure (W x)).real univ := by
    rw [Measure.real_def, Measure.real_def, hMass, ENNReal.toReal_div, ENNReal.toReal_natCast,
      mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  have hm' : Continuous fun x => (W x).variation.real univ := by
    simp_rw [hMassReal]
    exact hm.const_mul (Nat.card G : ℝ)
  obtain ⟨x, hx⟩ := A.exists_quotientPolygonWidth_le_scaled_mass_of_invariantDensity_detection
    π hπ n hDetect (fun x => lift (f x)) (fun x g => A.ae_affineInvariant_liftTorusOrbitFilling g (f x))
    hClass' F hF hFComp W hW hm' S hS hCarrier
  exact ⟨x, (hMass x).symm ▸ hx⟩

end MinMax.FlatTorus.AffineTorusAction
