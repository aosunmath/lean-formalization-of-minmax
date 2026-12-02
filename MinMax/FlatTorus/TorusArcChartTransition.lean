import MinMax.FlatTorus.TorusMeasurableArcRestrictionAlgebra
import Mathlib.Topology.Order.IntermediateValue

/-! # Transitions between embedded parametrizations of torus arcs -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A restriction to a finite interval step set agrees with the ambient
class of its exact arc-generated vector measure. -/
theorem hasTorusMeasurableArcRestriction_of_stepSet
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {S : Set I} (hS : MeasurableSet S) (hStep : IsIntervalStepSet S)
    (W : torusArcGeneratedOneChains basis)
    (hW : W.val = (torusPathVectorMeasure x γ hx).restrict (γ '' S)) :
    HasTorusMeasurableArcRestriction x γ hx S (torusArcGeneratedInAmbientCompletion basis W) := by
  refine ⟨fun _ => S, fun _ => W, fun _ => ⟨hS, hStep⟩, fun _ => hW, ?_, tendsto_const_nhds⟩
  simp

/-- The transition to a second embedded arc is continuous on the set of
parameters whose values belong to its trace. -/
theorem continuousOn_invFun_comp_torusArc {a b c d : Torus basis} (γ : Path a b) (η : Path c d)
    (hη : Injective η) {S : Set I} (hS : MapsTo γ S (range η)) :
    ContinuousOn (invFun (η : I → Torus basis) ∘ γ) S := by
  let e := (η.continuous.isClosedEmbedding hη).isEmbedding.toHomeomorph
  have hInv : ContinuousOn (invFun (η : I → Torus basis)) (range η) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply e.symm.continuous.congr
    intro z
    apply hη
    have he : (e (e.symm z)).val = z.val := congrArg Subtype.val (e.apply_symm_apply z)
    exact he.trans (invFun_eq z.property).symm
  exact hInv.comp γ.continuous.continuousOn hS

/-- Two embedded paths with the same trace have a globally monotone or
antitone change of parameter. No Lipschitz assumption on the transition is needed. -/
theorem strictMono_or_strictAnti_invFun_comp_torusArc_of_range_eq
    {a b c d : Torus basis} (γ : Path a b) (η : Path c d)
    (hγ : Injective γ) (hη : Injective η) (hRange : range γ = range η) :
    StrictMono (invFun (η : I → Torus basis) ∘ γ) ∨
      StrictAnti (invFun (η : I → Torus basis) ∘ γ) := by
  have hMaps : MapsTo γ univ (range η) := fun u _ => hRange ▸ mem_range_self u
  have hCont := continuousOn_univ.mp (continuousOn_invFun_comp_torusArc γ η hη hMaps)
  apply hCont.strictMono_of_inj_boundedOrder'
  intro u v he
  apply hγ
  have h := congrArg η he
  change η (invFun (η : I → Torus basis) (γ u)) = η (invFun (η : I → Torus basis) (γ v)) at h
  rwa [invFun_eq (hMaps (mem_univ u)), invFun_eq (hMaps (mem_univ v))] at h

/-- For a subset of the trace, the measure of the parameter preimage is
its intrinsic Hausdorff length. -/
theorem torusArcParameterVariation_preimage_eq_hausdorff
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    {S : Set (Torus basis)} (hS : MeasurableSet S) (hSub : S ⊆ range γ) :
    torusArcParameterVariation x γ hx (γ ⁻¹' S) = (μH[1] : Measure (Torus basis)) S := by
  rw [torusArcParameterVariation_apply x γ hx hInj, image_preimage_eq_of_subset hSub,
    variation_torusPathVectorMeasure_eq_hausdorffMeasure x γ hx hγ hInj.injOn,
    Measure.restrict_apply hS, inter_eq_left.mpr hSub]

end MinMax.FlatTorus
