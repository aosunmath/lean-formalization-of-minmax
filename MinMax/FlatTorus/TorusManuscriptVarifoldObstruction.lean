import MinMax.FlatTorus.TorusVarifoldObstruction
import MinMax.FlatTorus.TorusRectifiablePolygonStrata

/-! # The lattice-count obstruction for flat and varifold continuous sweepouts -/

namespace MinMax.FlatTorus

open MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- If each representative polygon of a compact flat-and-varifold family
has at most `n + 1` lattice points, the filling-cover power of degree
`n + 1` vanishes. The polygon is specified by the half-windings of all
mass-attaining closed rectifiable representatives. -/
theorem not_detectsCoverPower_of_flatVarifold_polygon_count
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    (n : ℕ) (f : X → IndicatorFilling (latticeArea basis))
    (hFinite : ∀ x, torusAreaDensityPerimeter (f x).val ≠ ∞)
    (hFlatVarifold : Continuous fun x =>
      ((torusFiniteMassCycleOfIndicator (f x) (hFinite x)).val,
        (torusFiniteMassCycleOfIndicator (f x) (hFinite x)).varifold))
    (P : X → LatticePolygon basis)
    (hP : ∀ x z, z ∈ (P x).generators ↔ ∃ U : TorusIntegerRectifiableOne basis,
      HasTorusFiniteOrientedBoundary U.toVectorMeasure 0 ∧
      U.modTwoClass = (torusFiniteMassCycleOfIndicator (f x) (hFinite x)).val ∧
      U.toVectorMeasure.variation.real univ = (torusAreaDensityPerimeter (f x).val).toReal ∧
      U.toVectorMeasure univ = (2 : ℝ) • (z : Plane))
    (hCount : ∀ x, (P x).latticePointCount ≤ n + 1) :
    let μ := latticeArea basis
    let hμ : μ univ ≠ 0 := by
      rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
      exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
    let hClass : Continuous (fun x => IndicatorFilling.project μ (f x)) := by
      let _ := torusIndicatorFlatMetric (basis := basis)
      apply (isometry_torusIndicatorBoundaryInAmbientCompletion (basis := basis)).isEmbedding.isInducing.continuous_iff.mpr
      exact continuous_fst.comp hFlatVarifold
    ¬ProjectiveSignSimplices.DetectsCoverPower
      (IndicatorFilling.isAddQuotientCoveringMap_project μ hμ) n ⟨_, hClass⟩ := by
  intro μ hμ hClass hDetect
  let b : C(X, IndicatorFilling.ComplementQuotient μ) := ⟨_, hClass⟩
  let q := IndicatorFilling.isAddQuotientCoveringMap_project μ hμ
  let _ := CoverPullback.compactSpace b q
  let π := CoverPullback.project b q
  let hπ := CoverPullback.isAddQuotientCoveringMap_project b q
  let τ (z : CoverPullback.Pullback q b) := (1 : ZMod 2) +ᵥ z
  have hτ : Continuous τ := hπ.continuous_const_vadd 1
  have hInv : Function.Involutive τ := fun z => by
    simp only [τ, ← add_vadd, show (1 : ZMod 2) + 1 = 0 by decide, zero_vadd]
  choose W hWFinite hW using fun x => (torusAreaDensityPerimeter_ne_top_iff (f x).val).mp (hFinite x)
  let _ := hWFinite
  have hMass (x : X) : (W x).variation.real univ = (torusAreaDensityPerimeter (f x).val).toReal := by
    rw [torusAreaDensityPerimeter_eq_variation_univ (f x).val (W x) (hW x), measureReal_def]
  have hCont : Continuous fun x => (W x).variation.real univ := by
    have hVar : Continuous fun x => ((torusFiniteMassCycleOfIndicator (f x) (hFinite x)).varifold.mass : ℝ) :=
      NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp (continuous_snd.comp hFlatVarifold))
    simpa only [real_mass_varifold_torusFiniteMassCycleOfIndicator, ← hMass] using hVar
  have hDensity (x : X) (z : lattice basis) : z ∈ (P x).generators ↔
      ∃ V : VectorMeasure (Torus basis) Plane,
        IsTorusDensityRepresentative V (IndicatorFilling.project μ (f x)) ((W x).variation.real univ) ∧
        V univ = (2 : ℝ) • (z : Plane) := by
    rw [hP x z, hMass x]
    exact (density_halfLabel_iff_rectifiable_halfLabel _ _ _).symm
  choose S hS _ hCarrier using fun x =>
    exists_multiplicityOne_carrier_of_areaIndicatorBoundary (f x) (W x) (hW x)
  obtain ⟨F, hF, hOdd⟩ := exists_odd_unit_map_of_torusDensity_polygon_count π τ hτ hInv
    (fun _ => hπ.map_vadd (1 : ZMod 2)) f hClass (CoverPullback.lift b q)
    (CoverPullback.lift_spec b q) (fun z =>
      (CoverPullback.lift_vadd b q 1 z).trans
        (IndicatorFilling.vadd_eq_complement_of_ne_zero μ (by decide) _)) W hW hCont S hS hCarrier P hDensity hCount
  exact (EquivariantSphere.not_detectsCoverPower_of_odd_unit_map hπ n F.continuous hF hOdd _)
    (CoverPullback.detectsCoverPower_project b q hDetect)

end MinMax.FlatTorus
