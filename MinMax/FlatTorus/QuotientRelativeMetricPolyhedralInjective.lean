import MinMax.FlatTorus.QuotientRelativeMetricPolyhedralDescent
import MinMax.FlatTorus.RelativeMetricRegularSegmentDetection

/-!
# Detecting coefficients in separated relative segment families

For a finite signed family of quotient segments, suppose one chosen carrier is
separated by a positive intrinsic gap from a set containing every other
carrier.  The separated-carrier bump kills all the other summands, while the
distance coordinate evaluates the chosen summand by its endpoint distance.
Consequently an action invisible to every relative coefficient test has zero
coefficient on the chosen carrier, provided the excluded set contains the
quotient mirror locus and the chosen quotient endpoints are distinct.

This is the local coefficient-extraction step needed by an injectivity proof.
It does not construct the affine-closed common refinement needed to apply the
step simultaneously to an arbitrary relative polyhedral class.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open AffineMap Metric Set
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
variable (A : AffineTorusAction G basis)

/-- A separated-carrier bump is a relative coefficient test whenever its
excluded set contains the quotient mirror locus. -/
theorem isRelativeCoefficientTest_separatedCarrierBump
    (E : letI := A.torusMulAction; Set (TorusOrbit G basis)) (δ : ℝ)
    (hMirror : letI := A.torusMulAction; A.quotientMirrorLocus ⊆ E) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.IsRelativeCoefficientTest (separatedCarrierBump E δ) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro q hq
  exact separatedCarrierBump_eq_zero_of_mem E δ (hMirror hq)

/-- On a supplied separated finite family, the bump and distance-coordinate
tests extract exactly the integer coefficient of the chosen segment times its
quotient endpoint distance. -/
theorem quotientSegmentSumCurrentAction_separatedCarrierBump
    (S : OrientedSegmentSum) (a b : Plane)
    (E : letI := A.torusMulAction; Set (TorusOrbit G basis)) {δ : ℝ}
    (hδ : 0 < δ)
    (hSeparated : letI := A.torusMulAction
      letI := A.orbitMetric
      ∀ t ∈ Icc (0 : ℝ) 1,
        δ ≤ infDist (A.quotientCurrentLine a b t) E)
    (hExcluded : letI := A.torusMulAction
      ∀ cd ∈ S.support, cd ≠ (a, b) →
        ∀ t ∈ Icc (0 : ℝ) 1,
          A.quotientCurrentLine cd.1 cd.2 t ∈ E) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.quotientSegmentSumCurrentAction
        (separatedCarrierBump E δ)
        (distanceCoordinate (torusOrbitProjection G basis (a : Torus basis))) S =
      S (a, b) • dist (torusOrbitProjection G basis (a : Torus basis))
        (torusOrbitProjection G basis (b : Torus basis)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  change (∑ cd ∈ S.support, S cd •
      A.quotientSegmentCurrentAction cd.1 cd.2
        (separatedCarrierBump E δ)
        (distanceCoordinate (torusOrbitProjection G basis (a : Torus basis)))) = _
  calc
    _ = S (a, b) • A.quotientSegmentCurrentAction a b
        (separatedCarrierBump E δ)
        (distanceCoordinate (torusOrbitProjection G basis (a : Torus basis))) := by
      apply Finset.sum_eq_single (a, b)
      · intro cd hcd hne
        rw [A.quotientSegmentCurrentAction_separatedCarrierBump_eq_zero
          cd.1 cd.2 E δ (hExcluded cd hcd hne), smul_zero]
      · intro hab
        rw [Finsupp.notMem_support_iff.mp hab, zero_zsmul]
    _ = _ := by
      rw [A.quotientSegmentCurrentAction_separatedCarrierBump a b E hδ hSeparated]

/-- A signed finite segment action invisible to every relative coefficient
test has zero coefficient on any carrier separated from all the other carriers
and from the mirror-containing excluded set. -/
theorem coefficient_eq_zero_of_relativeVanishing_of_separated
    (S : OrientedSegmentSum) (a b : Plane)
    (E : letI := A.torusMulAction; Set (TorusOrbit G basis)) {δ : ℝ}
    (hδ : 0 < δ)
    (hMirror : letI := A.torusMulAction; A.quotientMirrorLocus ⊆ E)
    (hSeparated : letI := A.torusMulAction
      letI := A.orbitMetric
      ∀ t ∈ Icc (0 : ℝ) 1,
        δ ≤ infDist (A.quotientCurrentLine a b t) E)
    (hExcluded : letI := A.torusMulAction
      ∀ cd ∈ S.support, cd ≠ (a, b) →
        ∀ t ∈ Icc (0 : ℝ) 1,
          A.quotientCurrentLine cd.1 cd.2 t ∈ E)
    (hEndpoints : letI := A.torusMulAction
      torusOrbitProjection G basis (a : Torus basis) ≠
        torusOrbitProjection G basis (b : Torus basis))
    (hVanish : letI := A.torusMulAction
      letI := A.orbitMetric
      ∀ f, A.IsRelativeCoefficientTest f → ∀ π,
        A.quotientSegmentSumCurrentAction f π S = 0) :
    S (a, b) = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let f := separatedCarrierBump E δ
  let π := distanceCoordinate (torusOrbitProjection G basis (a : Torus basis))
  have hZero := hVanish f
    (A.isRelativeCoefficientTest_separatedCarrierBump E δ hMirror) π
  rw [A.quotientSegmentSumCurrentAction_separatedCarrierBump
    S a b E hδ hSeparated hExcluded] at hZero
  have hDist : dist (torusOrbitProjection G basis (a : Torus basis))
      (torusOrbitProjection G basis (b : Torus basis)) ≠ 0 :=
    dist_ne_zero.mpr hEndpoints
  have hCast : (S (a, b) : ℝ) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hDist
    simpa only [zsmul_eq_mul] using hZero
  exact_mod_cast hCast

end MinMax.FlatTorus.AffineTorusAction
