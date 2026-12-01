import MinMax.FlatTorus.AffineOrbitMassPath
import MinMax.FlatTorus.QuotientBoundaryMeasure
import MinMax.FlatTorus.TorusLocalBoundaryLift

/-! # Boundary variation of an unoriented quotient filling class -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Every finite-perimeter quotient class has an oriented representative
with finite lifted perimeter. -/
theorem quotientMassClass_surjective :
    letI := A.torusMulAction
    Surjective A.quotientMassClass := by
  let _ := A.torusMulAction
  intro c
  obtain ⟨f, hf⟩ := Quotient.mk''_surjective c.val
  have hFin : torusAreaDensityPerimeter (liftTorusOrbitFilling f).val ≠ ∞ := by
    have h := c.property
    rw [← hf] at h
    change torusIndicatorClassPerimeter (liftTorusOrbitFillingClass
      (IndicatorFilling.project (torusOrbitArea G basis) f)) ≠ ∞ at h
    rwa [liftTorusOrbitFillingClass_project, torusIndicatorClassPerimeter_project] at h
  exact ⟨⟨f, hFin⟩, FinitePerimeterQuotientIndicatorClass.ext hf⟩

private theorem vectorMeasure_eq_of_smooth_evaluation
    {U V : VectorMeasure (Torus basis) Plane}
    (h : ∀ ω : SmoothTorusOneForm basis, vectorMeasureOneFormEval U ω.val = vectorMeasureOneFormEval V ω.val) :
    U = V := by
  simpa only [VectorMeasure.restrict_univ] using
    torusVectorMeasure_restrict_eq_of_local_smooth_tests (V := univ) isOpen_univ
      (fun ω _ => h ω)

/-- Complementing a representative may change the sign of its boundary.
The normalized quotient variation depends only on the unoriented class. -/
theorem quotientBoundaryMeasure_eq_of_quotientMassClass_eq
    (f g : A.QuotientFinitePerimeterFilling) (U V : VectorMeasure (Torus basis) Plane) :
    letI := A.torusMulAction
    A.quotientMassClass f = A.quotientMassClass g →
    (∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling f.val).val = vectorMeasureOneFormEval U ω.val) →
    (∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling g.val).val = vectorMeasureOneFormEval V ω.val) →
    A.quotientBoundaryMeasure U = A.quotientBoundaryMeasure V := by
  let _ := A.torusMulAction
  intro h hU hV
  have hp : IndicatorFilling.project (torusOrbitArea G basis) g.val =
      IndicatorFilling.project (torusOrbitArea G basis) f.val :=
    congrArg FinitePerimeterQuotientIndicatorClass.val h.symm
  rcases (IndicatorFilling.project_eq_iff (torusOrbitArea G basis)).mp hp with hg | hg
  · have hEq : U = V := vectorMeasure_eq_of_smooth_evaluation fun ω => by
      rw [← hU ω, ← hV ω, hg]
    rw [hEq]
  · have hEq : V = -U := vectorMeasure_eq_of_smooth_evaluation fun ω => by
      rw [← hV ω, hg, liftTorusOrbitFilling_complement, areaDensityBoundary_complement,
        vectorMeasureOneFormEval_neg, hU ω]
    rw [hEq, quotientBoundaryMeasure, quotientBoundaryMeasure, VectorMeasure.variation_neg]

/-- A finite-perimeter quotient class determines a unique normalized
boundary measure admitting a lifted distributional description. -/
theorem existsUnique_quotientClassBoundaryMeasure :
    letI := A.torusMulAction
    ∀ c : FinitePerimeterQuotientIndicatorClass G basis,
      ∃! μ : Measure (TorusOrbit G basis), ∃ f : A.QuotientFinitePerimeterFilling,
        A.quotientMassClass f = c ∧ ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
          (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling f.val).val =
            vectorMeasureOneFormEval U ω.val) ∧ A.quotientBoundaryMeasure U = μ := by
  let _ := A.torusMulAction
  intro c
  obtain ⟨f, hf⟩ := A.quotientMassClass_surjective c
  obtain ⟨U, hFin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff _).mp f.property
  refine ⟨A.quotientBoundaryMeasure U, ⟨f, hf, U, hFin, hU, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, V, _, hV, rfl⟩
  exact A.quotientBoundaryMeasure_eq_of_quotientMassClass_eq g f V U (hg.trans hf.symm) hV hU

/-- The normalized boundary measure of a finite-perimeter quotient class. -/
noncomputable def quotientClassBoundaryMeasure :
    letI := A.torusMulAction
    FinitePerimeterQuotientIndicatorClass G basis → Measure (TorusOrbit G basis) := by
  let _ := A.torusMulAction
  exact fun c => (A.existsUnique_quotientClassBoundaryMeasure c).exists.choose

theorem quotientClassBoundaryMeasure_quotientMassClass (f : A.QuotientFinitePerimeterFilling)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] :
    letI := A.torusMulAction
    (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling f.val).val =
      vectorMeasureOneFormEval U ω.val) →
    A.quotientClassBoundaryMeasure (A.quotientMassClass f) = A.quotientBoundaryMeasure U := by
  let _ := A.torusMulAction
  intro hU
  have h := A.existsUnique_quotientClassBoundaryMeasure (A.quotientMassClass f)
  exact h.unique h.exists.choose_spec ⟨f, rfl, U, inferInstance, hU, rfl⟩

/-- The mass of the class's boundary measure is the normalized perimeter. -/
theorem quotientClassBoundaryMeasure_univ :
    letI := A.torusMulAction
    ∀ c : FinitePerimeterQuotientIndicatorClass G basis,
      A.quotientClassBoundaryMeasure c univ =
        torusIndicatorClassPerimeter (liftTorusOrbitFillingClass c.val) / (Nat.card G : ℝ≥0∞) := by
  let _ := A.torusMulAction
  intro c
  obtain ⟨f, rfl⟩ := A.quotientMassClass_surjective c
  obtain ⟨U, hFin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff _).mp f.property
  rw [A.quotientClassBoundaryMeasure_quotientMassClass f U hU,
    A.quotientBoundaryMeasure_apply U univ MeasurableSet.univ, preimage_univ]
  change _ = torusIndicatorClassPerimeter (liftTorusOrbitFillingClass
    (IndicatorFilling.project (torusOrbitArea G basis) f.val)) / _
  rw [liftTorusOrbitFillingClass_project, torusIndicatorClassPerimeter_project,
    torusAreaDensityPerimeter_eq_variation_univ _ U hU]

end MinMax.FlatTorus.AffineTorusAction
