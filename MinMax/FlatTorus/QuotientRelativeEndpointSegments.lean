import MinMax.FlatTorus.QuotientGeodesicSegments
import MinMax.FlatTorus.QuotientRelativeEndpointMass
import MinMax.FlatTorus.TorusAmbientArcMass

/-! # Shortest segments with prescribed relative endpoints -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Any two quotient points can be joined by a polyhedral lift of mass at
most their quotient distance. Its relative endpoint discards the mirror ends. -/
theorem exists_relativePolyhedralLift_between :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ q r : TorusOrbit G basis,
      ∃ U : torusPolyhedralOneChains basis, U.val.variation.real univ ≤ dist q r ∧
        ∀ y : A.QuotientInteriorOrbit,
          A.quotientRelativeEndpointOfPolyhedralLift (torusPolyhedralOneChainModTwo basis U) y =
            (Finsupp.single r (1 : ZMod 2) - Finsupp.single q (1 : ZMod 2)) y.val := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro q r
  obtain ⟨a, b, ha, hb, hd, _, _⟩ := A.exists_affineQuotientSegment_dist_eq q r
  rw [A.affineQuotientSegment_zero] at ha
  rw [A.affineQuotientSegment_one] at hb
  refine ⟨torusPolyhedralSegment basis a b, ?_, fun y => ?_⟩
  · change (torusSegmentVectorMeasure basis a b).variation.real univ ≤ _
    rw [measureReal_def, variation_torusSegmentVectorMeasure_univ,
      ENNReal.toReal_ofReal (norm_nonneg _), hd]
  · rw [A.quotientRelativeEndpointOfPolyhedralLift_segment_apply]
    change torusOrbitProjection G basis (a : Torus basis) = q at ha
    change torusOrbitProjection G basis (b : Torus basis) = r at hb
    rw [ha, hb]

/-- If a prescribed finite endpoint boundary has the endpoints of a pair,
its endpoint flat norm is at most the intrinsic distance of that pair. -/
theorem norm_relativePolyhedralEndpoint_le_dist_of_pair :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (q r : TorusOrbit G basis) (u : A.RelativePolyhedralOneChains),
      (∀ y : A.QuotientInteriorOrbit, A.relativePolyhedralBoundaryOne u y =
        (Finsupp.single r (1 : ZMod 2) - Finsupp.single q (1 : ZMod 2)) y.val) →
      ‖A.relativePolyhedralEndpointNormed u‖ ≤ dist q r := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro q r u hU
  obtain ⟨V, hMass, hEnds⟩ := A.exists_relativePolyhedralLift_between q r
  let z := A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis V)
  have hz : A.relativePolyhedralEndpointNormed z = A.relativePolyhedralEndpointNormed u := by
    apply (A.relativePolyhedralEndpointNormed_eq_iff z u).mpr
    ext y
    rw [A.relativePolyhedralBoundaryOne_project, hU, hEnds]
  rw [← hz]
  have hNorm : ‖z‖ ≤ V.val.variation.real univ := by
    apply A.norm_relativePolyhedralOne_le_flatCost
    exact ⟨V, 0, by simp [z], by simp⟩
  exact QuotientAddGroup.norm_mk_le_norm.trans (hNorm.trans hMass)

end MinMax.FlatTorus.AffineTorusAction
