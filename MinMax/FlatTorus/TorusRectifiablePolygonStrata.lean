import MinMax.FlatTorus.TorusDensityInessentiality
import MinMax.FlatTorus.TorusDensityStrata
import MinMax.FlatTorus.TorusRectifiableRepresentativeEquivalence

/-! # Rectifiable half-label strata and inessentiality on the torus -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

theorem density_halfLabel_iff_rectifiable_halfLabel
    (f : IndicatorFilling.ComplementQuotient (latticeArea basis)) (m : ℝ) (z : lattice basis) :
    (∃ U : VectorMeasure (Torus basis) Plane, IsTorusDensityRepresentative U f m ∧
      U univ = (2 : ℝ) • (z : Plane)) ↔
    (∃ U : TorusIntegerRectifiableOne basis, HasTorusFiniteOrientedBoundary U.toVectorMeasure 0 ∧
      U.modTwoClass = torusIndicatorBoundaryInAmbientCompletion basis f ∧
      U.toVectorMeasure.variation.real univ = m ∧ U.toVectorMeasure univ = (2 : ℝ) • (z : Plane)) := by
  constructor
  · rintro ⟨U, hU, hLabel⟩
    obtain ⟨R, hR, hClosed, hClass, hMass⟩ := (isTorusDensityRepresentative_iff_exists_rectifiable U f m).mp hU
    exact ⟨R, hClosed, hClass, hMass, hR.symm ▸ hLabel⟩
  · rintro ⟨R, hR, hClass, hMass, hLabel⟩
    exact ⟨R.toVectorMeasure, (R.isTorusDensityRepresentative_iff_ambientBoundary hR f m).mpr ⟨hClass, hMass⟩,
      hLabel⟩

/-- The nonzero half-labels of closed rectifiable representatives satisfy the
closedness and cardinality-layer assertions for mass-continuous indicator families. -/
theorem exists_torusRectifiable_homologyStrata {X : Type*} [TopologicalSpace X] [SequentialSpace X]
    (f : X → IndicatorFilling (latticeArea basis)) (W : X → VectorMeasure (Torus basis) Plane)
    [∀ x, IsFiniteMeasure (W x).variation]
    (hW : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (W x) ω.val)
    (hClass : Continuous (fun x => IndicatorFilling.project (latticeArea basis) (f x)))
    (hMass : Continuous (fun x => (W x).variation.real univ))
    {B : ℝ} (hB : ∀ x, (W x).variation.real univ ≤ B) :
    ∃ (classes : X → Finset (lattice basis)) (all : Finset (lattice basis)),
      (∀ x, classes x ⊆ all) ∧ (∀ x, 0 ∉ classes x) ∧
      (∀ x z, z ∈ classes x → -z ∈ classes x) ∧
      (∀ x z, z ∈ classes x ↔ z ≠ 0 ∧ ∃ U : TorusIntegerRectifiableOne basis,
        HasTorusFiniteOrientedBoundary U.toVectorMeasure 0 ∧
        U.modTwoClass = torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) (f x)) ∧
        U.toVectorMeasure.variation.real univ = (W x).variation.real univ ∧
        U.toVectorMeasure univ = (2 : ℝ) • (z : Plane)) ∧
      (∀ z, IsClosed {x | z ∈ classes x}) ∧
      (∀ S, IsClosed {x | S ⊆ classes x}) ∧
      (∀ k, IsClosed {x | ∃ j ≥ k, (classes x).card = 2 * j}) ∧
      ∀ S k, S.card = 2 * k →
        IsClosed {x : {x : X // (classes x).card = 2 * k} | classes x.val = S} := by
  obtain ⟨classes, all, hSub, hz, hn, hMem, hClosed, hAll, hGe, hExact⟩ :=
    exists_torusDensity_homologyStrata f W hW hClass hMass hB
  refine ⟨classes, all, hSub, hz, hn, fun x z => (hMem x z).trans ?_, hClosed, hAll, hGe, hExact⟩
  exact and_congr_right fun _ => density_halfLabel_iff_rectifiable_halfLabel _ _ _

/-- If the rectifiable representative polygon is zero, every closed rectifiable
cycle dominated by a multiple of the reference boundary measure has zero winding. -/
theorem totalVector_eq_zero_of_dominated_rectifiable_inessential
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ U : TorusIntegerRectifiableOne basis,
      HasTorusFiniteOrientedBoundary U.toVectorMeasure 0 ∧
      U.modTwoClass = torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f) ∧
      U.toVectorMeasure.variation.real univ = W.variation.real univ ∧ U.toVectorMeasure univ = (2 : ℝ) • (z : Plane))
    (hZero : P.carrier = {0})
    (T : TorusIntegerRectifiableOne basis) (hT : HasTorusFiniteOrientedBoundary T.toVectorMeasure 0)
    {n : ℕ} (hn : 0 < n) (hDom : T.toVectorMeasure.variation ≤ (n : ℝ≥0∞) • W.variation) :
    T.toVectorMeasure univ = 0 := by
  have h := scaledHomology_mem_rectifiable_associatedPolygon f W hW P hP T hT hn hDom
  rw [hZero, mem_singleton_iff] at h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact (smul_eq_zero.mp h).resolve_left (by positivity)

/-- Mass-attaining rectifiable representatives of a common extreme half-label
have an inessential orientation-disagreement set. -/
theorem exists_measuredArcInessential_rectifiable_orientationDisagreementSet
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hCarrier : W.variation = (μH[1] : Measure (Torus basis)).restrict S)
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
    ∃ (g : Torus basis → Plane) (s : Fin m → Torus basis → ℝ),
      Measurable g ∧ (∀ q, ‖g q‖ = 1) ∧ (∀ j, Measurable (s j)) ∧
      (∀ j q, s j q = 1 ∨ s j q = -1) ∧
      (∀ j, W.variation.withDensityᵥ (fun q => s j q • g q) = (U j).toVectorMeasure) ∧
      MeasuredArcInessential (orientationDisagreementSet s ∩ S) :=
  exists_measuredArcInessential_orientationDisagreementSet f W hW hS hCarrier P
    (fun w => (hP w).trans (density_halfLabel_iff_rectifiable_halfLabel _ _ w).symm)
    z hz hm (fun j => (U j).toVectorMeasure)
    (fun j => ((U j).isTorusDensityRepresentative_iff_ambientBoundary (hU j) _ _).mpr ⟨hClass j, hMass j⟩)
    hLabel

end MinMax.FlatTorus
