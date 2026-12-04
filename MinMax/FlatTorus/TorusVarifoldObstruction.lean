import MinMax.FlatTorus.IndicatorWidthLowerBounds
import MinMax.FlatTorus.QuotientRectifiableBoundaryMeasure
import MinMax.FlatTorus.TorusAmbientCycleVarifold
import MinMax.FlatTorus.TorusAmbientZeroComponent

/-! # The torus lattice obstruction for flat and varifold families -/

namespace MinMax.FlatTorus

open MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A finite-perimeter torus filling gives a finite-mass completed cycle. -/
noncomputable def torusFiniteMassCycleOfIndicator (f : IndicatorFilling (latticeArea basis))
    (hf : torusAreaDensityPerimeter f.val ≠ ∞) : TorusFiniteMassAmbientCycle basis := by
  let c := IndicatorFilling.project (latticeArea basis) f
  let x := torusIndicatorBoundaryInAmbientCompletion basis c
  have hMem : x ∈ range (torusIndicatorBoundaryInAmbientCompletion basis) := mem_range_self c
  rw [← connectedComponentIn_torusAmbientCycles_zero] at hMem
  have hEnd : torusAmbientEndpoint basis x = 0 :=
    connectedComponentIn_subset {x : TorusAmbientFlatChains basis | torusAmbientEndpoint basis x = 0} 0 hMem
  refine ⟨x, hEnd, (torusAreaDensityPerimeter f.val).toReal, ?_⟩
  apply (hasTorusAmbientMassBound_iff_indicatorPerimeter_le c ENNReal.toReal_nonneg).mpr
  simp only [c, torusIndicatorClassPerimeter_project, ENNReal.ofReal_toReal hf, le_rfl]

/-- The canonical varifold of a finite-perimeter filling has its perimeter
as total mass. -/
theorem real_mass_varifold_torusFiniteMassCycleOfIndicator (f : IndicatorFilling (latticeArea basis))
    (hf : torusAreaDensityPerimeter f.val ≠ ∞) :
    ((torusFiniteMassCycleOfIndicator f hf).varifold.mass : ℝ) = (torusAreaDensityPerimeter f.val).toReal := by
  obtain ⟨U, hFin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff f.val).mp hf
  let _ := hFin
  rw [TorusFiniteMassAmbientCycle.real_mass_varifold]
  change sInf {b | HasTorusAmbientMassBound
    (torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f)) b} = _
  rw [sInf_torusAmbientMassBounds_indicatorBoundary f U hU, torusAreaDensityPerimeter_eq_variation_univ f.val U hU]
  rfl

/-- A detecting finite-perimeter torus family continuous in the flat and
varifold topology satisfies the polygon lower bound. -/
theorem exists_polygonWidth_le_perimeter_of_flatVarifold_detection
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    (n : ℕ) (f : X → IndicatorFilling (latticeArea basis))
    (hFinite : ∀ x, torusAreaDensityPerimeter (f x).val ≠ ∞)
    (hFlatVarifold : Continuous fun x =>
      ((torusFiniteMassCycleOfIndicator (f x) (hFinite x)).val,
        (torusFiniteMassCycleOfIndicator (f x) (hFinite x)).varifold)) :
    let μ := latticeArea basis
    let hμ : μ univ ≠ 0 := by
      rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
      exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
    let hClass : Continuous (fun x => IndicatorFilling.project μ (f x)) := by
      let _ := torusIndicatorFlatMetric (basis := basis)
      apply (isometry_torusIndicatorBoundaryInAmbientCompletion (basis := basis)).isEmbedding.isInducing.continuous_iff.mpr
      exact continuous_fst.comp hFlatVarifold
    ProjectiveSignSimplices.DetectsCoverPower
      (IndicatorFilling.isAddQuotientCoveringMap_project μ hμ) n ⟨_, hClass⟩ →
      ∃ x, polygonWidth basis (n + 1) ≤ torusAreaDensityPerimeter (f x).val := by
  intro μ hμ hClass hDetect
  have hVar : Continuous fun x => (torusFiniteMassCycleOfIndicator (f x) (hFinite x)).varifold :=
    continuous_snd.comp hFlatVarifold
  have hn : Continuous fun x => ((torusFiniteMassCycleOfIndicator (f x) (hFinite x)).varifold.mass : ℝ) :=
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp hVar)
  have hm : Continuous fun x => (torusAreaDensityPerimeter (f x).val).toReal := by
    simpa only [real_mass_varifold_torusFiniteMassCycleOfIndicator] using hn
  exact exists_polygonWidth_le_perimeter_of_complement_detection n f hClass hFinite hm hDetect

end MinMax.FlatTorus
