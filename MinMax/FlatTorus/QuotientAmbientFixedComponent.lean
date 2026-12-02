import MinMax.FlatTorus.AffineAmbientIndicatorEquivariance
import MinMax.FlatTorus.QuotientAmbientPolyhedralLift
import MinMax.FlatTorus.QuotientFinitePerimeterPaths
import MinMax.FlatTorus.TorusAmbientZeroComponent

/-! # The quotient filling range as the zero component of fixed ambient cycles -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set Topology UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem torusIndicatorBoundaryInAmbientCompletion_empty :
    letI := torusAmbientPolyhedralFlatGroup basis
    torusIndicatorBoundaryInAmbientCompletion basis
      (IndicatorFilling.project (latticeArea basis) (emptyFinitePerimeterFilling basis).val) = 0 := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  have hP : torusPolyhedralParity (0 : torusPolyhedralDensities basis) =
      IndicatorFilling.project (latticeArea basis) (emptyFinitePerimeterFilling basis).val := by
    unfold torusPolyhedralParity
    congr 1
    apply Subtype.ext
    exact densityParity_zero
  rw [← hP, ← torusParityOfPolyhedralBoundary_boundaryModTwo (0 : torusPolyhedralDensities basis), map_zero,
    torusIndicatorBoundaryInAmbientCompletion_polyhedral]
  change (torusPolyhedralBoundaryInclusion basis 0 : TorusAmbientFlatChains basis) = 0
  rw [map_zero, Completion.coe_zero]

private theorem isConnected_range_quotientAmbientBoundary :
    letI := A.torusMulAction
    letI := torusAmbientPolyhedralFlatGroup basis
    IsConnected (range A.quotientAmbientBoundary) := by
  let _ := A.torusMulAction
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  let ν := torusOrbitArea G basis
  let S : Set (IndicatorFilling.ComplementQuotient ν) := {c |
    ∃ f : A.QuotientFinitePerimeterFilling, IndicatorFilling.project ν f.val = c}
  have hS : IsConnected S := A.isPathConnected_quotientFinitePerimeterFillingClasses.isConnected
  have hD : Dense A.quotientPolyhedralClasses := dense_iff_closure_eq.mpr (by
    simpa only [le_top, and_true, ofPred_mem_eq, ofPred_true] using
      A.closure_quotientPolyhedralClasses_liftedPerimeter_le ∞)
  have hSub : A.quotientPolyhedralClasses ⊆ S := by
    rintro _ ⟨f, hf, rfl⟩
    let u : torusPolyhedralDensities basis := ⟨(liftTorusOrbitFilling f).val, hf⟩
    have hFinite : torusAreaDensityPerimeter (liftTorusOrbitFilling f).val ≠ ∞ := by
      change torusAreaDensityPerimeter u.val ≠ ∞
      rw [torusAreaDensityPerimeter_eq_variation_univ _ _ (torusPolyhedralBoundary_apply u)]
      exact measure_ne_top _ _
    exact ⟨⟨f, hFinite⟩, rfl⟩
  let F := A.quotientAmbientBoundary
  have hF := A.isClosedEmbedding_quotientAmbientBoundary
  have hRange : closure (F '' S) = range F := by
    rw [hF.closure_image_eq, (hD.mono hSub).closure_eq, image_univ]
  rw [← hRange]
  exact (hS.image F hF.continuous.continuousOn).closure

/-- The affine-fixed ambient cycles with vanishing completed endpoint. -/
def ambientFixedCycleSet : letI := torusAmbientPolyhedralFlatGroup basis; Set (TorusAmbientFlatChains basis) :=
  letI := torusAmbientPolyhedralFlatGroup basis
  {x | torusAmbientEndpoint basis x = 0 ∧ ∀ g : G, A.pushAmbientFlatChain g x = x}

/-- The quotient filling range is the connected component of zero among
the affine-fixed cycles in the ambient torus flat completion. -/
theorem connectedComponentIn_ambientFixedCycleSet_zero :
    letI := A.torusMulAction
    letI := torusAmbientPolyhedralFlatGroup basis
    connectedComponentIn A.ambientFixedCycleSet 0 = range A.quotientAmbientBoundary := by
  let _ := A.torusMulAction
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusIndicatorFlatMetric (basis := basis)
  let Q := A.quotientAmbientBoundary
  let J := torusIndicatorBoundaryInAmbientCompletion basis
  let c₀ := IndicatorFilling.project (latticeArea basis) (emptyFinitePerimeterFilling basis).val
  have hc₀ : J c₀ = 0 := torusIndicatorBoundaryInAmbientCompletion_empty
  have hLift0 : c₀ ∈ range (liftTorusOrbitFillingClass (G := G) (basis := basis)) := by
    rw [A.range_liftTorusOrbitFillingClass_eq_iInter_liftLevel_zero]
    exact mem_iInter.mpr fun g => A.project_empty_mem_indicatorLiftLevel_zero g
  have hQ0 : (0 : TorusAmbientFlatChains basis) ∈ range Q := by
    obtain ⟨q, hq⟩ := hLift0
    exact ⟨q, (congrArg J hq).trans hc₀⟩
  have hRange : range Q ⊆ A.ambientFixedCycleSet := by
    rintro _ ⟨q, rfl⟩
    refine ⟨?_, fun g => A.pushAmbientFlatChain_quotientAmbientBoundary g q⟩
    have hq : Q q ∈ range J := mem_range_self (liftTorusOrbitFillingClass q)
    rw [← pathComponentIn_torusAmbientCycles_zero] at hq
    exact (show Q q ∈ {x : TorusAmbientFlatChains basis | torusAmbientEndpoint basis x = 0} from
      pathComponentIn_subset hq)
  have hQconn : IsConnected (range Q) := A.isConnected_range_quotientAmbientBoundary
  refine Subset.antisymm ?_ (hQconn.isPreconnected.subset_connectedComponentIn hQ0 hRange)
  let T := connectedComponentIn A.ambientFixedCycleSet (0 : TorusAmbientFlatChains basis)
  have hT0 : (0 : TorusAmbientFlatChains basis) ∈ T := mem_connectedComponentIn (hRange hQ0)
  have hT : IsPreconnected T := isPreconnected_connectedComponentIn
  have hTS : T ⊆ {x : TorusAmbientFlatChains basis | torusAmbientEndpoint basis x = 0} :=
    fun x hx => ((connectedComponentIn_subset _ _ hx) : x ∈ A.ambientFixedCycleSet).1
  have hTJ : T ⊆ range J := by
    rw [← connectedComponentIn_torusAmbientCycles_zero]
    exact hT.subset_connectedComponentIn hT0 hTS
  let E : IndicatorFilling.ComplementQuotient (latticeArea basis) ≃ₜ range J :=
    (isometry_torusIndicatorBoundaryInAmbientCompletion (basis := basis)).isEmbedding.toHomeomorph
  let S : Set (range J) := Subtype.val ⁻¹' T
  let C := E.symm '' S
  have hS : IsPreconnected S := by
    refine IsInducing.subtypeVal.isPreconnected_image.mp ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hTJ]
    exact hT
  have hC : IsPreconnected C := hS.image _ E.symm.continuous.continuousOn
  have hC0 : c₀ ∈ C := by
    refine ⟨E c₀, ?_, E.symm_apply_apply c₀⟩
    change J c₀ ∈ T
    rwa [hc₀]
  have hCFix (g : G) : C ⊆ {c | A.transportIndicatorComplementClass g c = c} := by
    rintro _ ⟨y, hy, rfl⟩
    have hEq : J (E.symm y) = y.val := congrArg Subtype.val (E.apply_symm_apply y)
    have hyT : y.val ∈ T := hy
    have hg := ((connectedComponentIn_subset _ _ hyT) : y.val ∈ A.ambientFixedCycleSet).2 g
    apply isometry_torusIndicatorBoundaryInAmbientCompletion.injective
    change J (A.transportIndicatorComplementClass g (E.symm y)) = J (E.symm y)
    have hp : A.pushAmbientFlatChain g (J (E.symm y)) = J (A.transportIndicatorComplementClass g (E.symm y)) :=
      A.pushAmbientFlatChain_indicatorBoundary g (E.symm y)
    rw [← hp, hEq, hg]
  have hCsub := A.subset_iInter_liftLevel_zero_of_preconnected C hC hC0 hCFix
  rw [← A.range_liftTorusOrbitFillingClass_eq_iInter_liftLevel_zero] at hCsub
  intro x hx
  let y : range J := ⟨x, hTJ hx⟩
  have hyC : E.symm y ∈ C := mem_image_of_mem E.symm (show y ∈ S from hx)
  obtain ⟨q, hq⟩ := hCsub hyC
  refine ⟨q, ?_⟩
  change J (liftTorusOrbitFillingClass q) = x
  rw [hq]
  exact congrArg Subtype.val (E.apply_symm_apply y)

end MinMax.FlatTorus.AffineTorusAction
