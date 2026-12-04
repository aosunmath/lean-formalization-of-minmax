import MinMax.FlatTorus.QuotientDensityObstruction
import MinMax.FlatTorus.TorusRectifiablePolygonStrata
import MinMax.FlatTorus.TorusVarifoldObstruction

/-! # The affine obstruction for families continuous in flat and varifold topology -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory ProjectiveSignSimplices Set SingularCoverCocycle TopologicalSpace Topology
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup torusIndicatorFlatMetric

/-- If every associated rectifiable polygon of an invariant torus family has at most
`n + 1` compatible frequency orbits, the degree-`n + 1` class of its filling cover vanishes. -/
theorem coverPower_vanishes_of_invariant_flatVarifold_orbit_count
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    (n : ℕ) (f : X → IndicatorFilling (latticeArea basis))
    (hFinite : ∀ x, torusAreaDensityPerimeter (f x).val ≠ ∞)
    (hF : Continuous fun x => ((torusFiniteMassCycleOfIndicator (f x) (hFinite x)).val,
      (torusFiniteMassCycleOfIndicator (f x) (hFinite x)).varifold))
    (hfInv : ∀ x (g : G), ∀ᵐ q ∂latticeArea basis, (f x).val (A.smulHomeomorph g⁻¹ q) = (f x).val q)
    (P : X → LatticePolygon basis)
    (hP : ∀ x z, z ∈ (P x).generators ↔ ∃ R : TorusIntegerRectifiableOne basis,
      HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
      R.modTwoClass = (torusFiniteMassCycleOfIndicator (f x) (hFinite x)).val ∧
      R.toVectorMeasure.variation.real univ = (torusAreaDensityPerimeter (f x).val).toReal ∧
      R.toVectorMeasure univ = (2 : ℝ) • (z : Plane))
    (hCount : letI := A.frequencyMulAction; ∀ x (Q : InvariantPolygon G basis),
      Q.polygon = P x → Q.orbitCount A.frequencyPhase ≤ n + 1) :
    let μ := latticeArea basis
    let hμ : μ univ ≠ 0 := by
      rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
      exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
    let hClass : Continuous (fun x => IndicatorFilling.project μ (f x)) := by
      apply (isometry_torusIndicatorBoundaryInAmbientCompletion (basis := basis)).isEmbedding.isInducing.continuous_iff.mpr
      exact continuous_fst.comp hF
    let σ : C(X, IndicatorFilling.ComplementQuotient μ) := ⟨_, hClass⟩
    let q := IndicatorFilling.isAddQuotientCoveringMap_project μ hμ
    let π := CoverPullback.project σ q
    let hp := CoverPullback.isAddQuotientCoveringMap_project σ q
    (¬ DetectsCoverPower q n σ) ∧
      ∀ (g : X → CoverPullback.Pullback q σ) (hg : ∀ x, π (g x) = x),
        ∃ φ : Cochain X n, ∀ s, edgePower hp g hg s = coboundary φ s := by
  intro μ hμ hClass σ q π hp
  let _ := A.frequencyMulAction
  let Z := CoverPullback.Pullback q σ
  let _ := CoverPullback.compactSpace σ q
  let τ := fun z : Z => (1 : ZMod 2) +ᵥ z
  let E := CoverPullback.lift σ q
  have hτ : Involutive τ := by
    intro z
    change (1 : ZMod 2) +ᵥ ((1 : ZMod 2) +ᵥ z) = z
    rw [← add_vadd, show (1 : ZMod 2) + 1 = 0 from by decide, zero_vadd]
  have hComp (z : Z) : E (τ z) = IndicatorFilling.complement μ (E z) :=
    (CoverPullback.lift_vadd σ q 1 z).trans (IndicatorFilling.vadd_eq_complement_of_ne_zero μ (by decide) _)
  choose W hWf hW using fun x => (torusAreaDensityPerimeter_ne_top_iff (f x).val).mp (hFinite x)
  let _ : ∀ x, IsFiniteMeasure (W x).variation := hWf
  have hMass (x : X) : (W x).variation.real univ = (torusAreaDensityPerimeter (f x).val).toReal := by
    rw [torusAreaDensityPerimeter_eq_variation_univ _ _ (hW x)]
    rfl
  have hVar : Continuous fun x => (torusFiniteMassCycleOfIndicator (f x) (hFinite x)).varifold :=
    continuous_snd.comp hF
  have hContinuity : Continuous fun x => ((torusFiniteMassCycleOfIndicator (f x) (hFinite x)).varifold.mass : ℝ) :=
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp hVar)
  have hM : Continuous fun x => (W x).variation.real univ := by
    simpa only [hMass, real_mass_varifold_torusFiniteMassCycleOfIndicator] using hContinuity
  choose S hS _ hCarrier _ using fun x => exists_rectifiableCarrierClass_of_areaIndicatorBoundary (f x) (W x) (hW x)
  have hPD (x : X) (z : lattice basis) : z ∈ (P x).generators ↔ ∃ V : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative V (IndicatorFilling.project μ (f x)) ((W x).variation.real univ) ∧
        V univ = (2 : ℝ) • (z : Plane) := by
    rw [hMass x, hP x]
    exact (density_halfLabel_iff_rectifiable_halfLabel _ _ _).symm
  obtain ⟨F, hUnit, hOdd⟩ := A.exists_odd_unit_map_of_invariantDensity_orbit_count
    π τ (hp.continuous_const_vadd 1) hτ (CoverPullback.project_vadd σ q 1) f hfInv hClass E
    (CoverPullback.lift_spec σ q) hComp W hW hM S hS hCarrier P hPD
    (fun x => hCount x (A.invariantPolygon_of_density (f x) (hfInv x) _ (P x) (hPD x)) rfl)
  refine ⟨fun hDetect => (EquivariantSphere.not_detectsCoverPower_of_odd_unit_map hp n F.continuous hUnit hOdd _)
    (CoverPullback.detectsCoverPower_project σ q hDetect), ?_⟩
  exact fun g hg => EquivariantSphere.coverPower_eq_coboundary_of_odd_unit_map hp n g hg F.continuous hUnit hOdd

end MinMax.FlatTorus.AffineTorusAction
