import MinMax.FlatTorus.AffineRectifiableCarrierEquivariance
import MinMax.FlatTorus.QuotientRelativeAmbientProjection
import MinMax.FlatTorus.TorusRectifiableCarrierMass
import MinMax.FlatTorus.TorusRectifiableSegmentCompatibility

/-! # Relative flat classes of measurable portions of regular quotient arcs -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set unitInterval
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Changing the lift of a measurable portion of a regular quotient arc
does not change its relative flat class. -/
theorem projectRelativeMeasurableArc_eq_of_regularOrbitArcLifts
    (Γ H : EmbeddedTorusArc basis) {S : Set I} (hS : MeasurableSet S) {u v : TorusAmbientFlatChains basis}
    (hu : HasTorusMeasurableArcRestriction Γ.initialLift Γ.path Γ.projects S u)
    (hv : HasTorusMeasurableArcRestriction H.initialLift H.path H.projects S v) :
    letI := A.torusMulAction
    (∀ t, torusOrbitProjection G basis (Γ.path t) = torusOrbitProjection G basis (H.path t)) →
    (∀ t ∈ Ioo (0 : I) 1, torusOrbitProjection G basis (H.path t) ∈ A.regularOrbitLocus) →
    A.projectRelativePolyhedralOneCompletion u = A.projectRelativePolyhedralOneCompletion v := by
  let _ := A.torusMulAction
  intro hOrbit hRegular
  have hFree (t : I) (ht : t ∈ Ioo (0 : I) 1) (g : G) (hg : A.smulHomeomorph g (H.path t) = H.path t) : g = 1 := by
    have hStab := A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus (H.path t) (hRegular t ht)
    have hm : g ∈ MulAction.stabilizer G (H.path t) := hg
    rwa [hStab, Subgroup.mem_bot] at hm
  obtain ⟨g, hg, _⟩ := A.existsUnique_affine_smul_of_arc_lifts
    (γ := Γ.path.toContinuousMap) (η := H.path.toContinuousMap) hFree hOrbit
  have hImage : Γ.path '' S = A.smulHomeomorph g '' (H.path '' S) := by
    rw [image_image]
    exact congrArg (fun f : I → Torus basis => f '' S) (funext hg)
  have hCarrier (γ : EmbeddedTorusArc basis) {z : TorusAmbientFlatChains basis}
      (hz : HasTorusMeasurableArcRestriction γ.initialLift γ.path γ.projects S z) :
      HasTorusRectifiableCarrierClass (γ.path '' S) z := by
    have hMeas := (γ.path.continuous.isClosedEmbedding γ.injective).measurableEmbedding.measurableSet_image.mpr hS
    exact HasTorusRectifiableCarrierClass.of_arc_restriction γ hMeas (image_subset_range _ _) (by
      simpa only [γ.injective.preimage_image] using hz)
  have hLength : (μH[1] : Measure (Torus basis)) (Γ.path '' S) < ∞ := by
    let _ := isFiniteMeasure_variation_torusPathVectorMeasure Γ.initialLift Γ.path Γ.projects Γ.lipschitz
    apply (measure_mono (image_subset_range Γ.path S)).trans_lt
    rw [← Measure.restrict_apply_univ, ← variation_torusPathVectorMeasure_eq_hausdorffMeasure
      Γ.initialLift Γ.path Γ.projects Γ.lipschitz Γ.injective.injOn]
    exact measure_lt_top _ _
  have hPush : HasTorusRectifiableCarrierClass (Γ.path '' S) (A.pushAmbientFlatChain g v) := by
    rw [hImage]
    exact A.hasTorusRectifiableCarrierClass_push g (hCarrier H hv)
  rw [(hCarrier Γ hu).unique hLength hPush, A.projectRelativePolyhedralOneCompletion_push]

omit [Fintype G] in
/-- A measurable carrier's relative projection has norm at most its length. -/
theorem norm_projectRelativeCarrier_le_length {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hLength : (μH[1] : Measure (Torus basis)) S < ∞) {z : TorusAmbientFlatChains basis}
    (hz : HasTorusRectifiableCarrierClass S z) :
    ‖A.projectRelativePolyhedralOneCompletion z‖ ≤ (μH[1] : Measure (Torus basis)).real S :=
  (A.norm_projectRelativePolyhedralOneCompletion_le z).trans
    (norm_le_of_hasTorusAmbientMassBound z (hz.hasAmbientMassBound hS hLength))

end MinMax.FlatTorus.AffineTorusAction
