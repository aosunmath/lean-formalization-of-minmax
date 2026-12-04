import MinMax.FlatTorus.QuotientRelativeMetricPolyhedralInjective
import MinMax.FlatTorus.TorusPolyhedralMetricAction

/-!
# Faithfulness on separated relative polyhedral families

The local detector for one separated carrier extends to an arbitrary finite
signed family once every nonzero atom comes with such a separation.  This is
the exact reverse implication for signed families already in separated
refined form.  A second statement records the precise compatible-refinement
interface still needed to deduce global injectivity from this result.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Metric Set
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
variable (A : AffineTorusAction G basis)

/-- The two presentation maps agree on every signed segment family. -/
theorem relativePolyhedralToMetricCurrent_orientedSegmentSum
    (S : OrientedSegmentSum) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativePolyhedralToMetricCurrent
        (A.orientedSegmentSumToRelativePolyhedral S) =
      A.orientedSegmentSumToRelativeMetricClass S := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  induction S using Finsupp.induction_linear with
  | zero =>
      calc
        A.relativePolyhedralToMetricCurrent
            (A.orientedSegmentSumToRelativePolyhedral 0) = 0 := by
          rw [map_zero, map_zero]
        _ = A.orientedSegmentSumToRelativeMetricClass 0 :=
          (map_zero A.orientedSegmentSumToRelativeMetricClass).symm
  | add U V hU hV =>
      calc
        A.relativePolyhedralToMetricCurrent
            (A.orientedSegmentSumToRelativePolyhedral (U + V)) =
            A.relativePolyhedralToMetricCurrent
                (A.orientedSegmentSumToRelativePolyhedral U) +
              A.relativePolyhedralToMetricCurrent
                (A.orientedSegmentSumToRelativePolyhedral V) := by
          rw [map_add, map_add]
        _ = A.orientedSegmentSumToRelativeMetricClass U +
            A.orientedSegmentSumToRelativeMetricClass V := by rw [hU, hV]
        _ = A.orientedSegmentSumToRelativeMetricClass (U + V) :=
          (map_add A.orientedSegmentSumToRelativeMetricClass U V).symm
  | single ab n =>
      have hsingle : Finsupp.single ab n =
          n • singleOrientedSegment ab.1 ab.2 := by
        ext cd
        by_cases hcd : cd = ab
        · subst cd
          simp [singleOrientedSegment]
        · simp [singleOrientedSegment, hcd]
      rw [hsingle]
      calc
        A.relativePolyhedralToMetricCurrent
            (A.orientedSegmentSumToRelativePolyhedral
              (n • singleOrientedSegment ab.1 ab.2)) =
            n • A.relativePolyhedralToMetricCurrent
              (A.orientedSegmentSumToRelativePolyhedral
                (singleOrientedSegment ab.1 ab.2)) := by
          rw [map_zsmul, map_zsmul]
        _ = n • A.orientedSegmentSumToRelativeMetricClass
            (singleOrientedSegment ab.1 ab.2) := by
          congr 1
          rw [A.orientedSegmentSumToRelativePolyhedral_single]
          exact A.relativePolyhedralToMetricCurrent_segment ab.1 ab.2
        _ = A.orientedSegmentSumToRelativeMetricClass
            (n • singleOrientedSegment ab.1 ab.2) :=
          (map_zsmul A.orientedSegmentSumToRelativeMetricClass
            n (singleOrientedSegment ab.1 ab.2)).symm

/-- A zero relative metric class has a signed presentation whose difference
from one doubled family is genuinely invisible to every relative test.  This
is the algebraic part of the parity argument; no carrier refinement is used. -/
theorem exists_even_subtraction_relativeVanishing_of_metric_zero
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains)
    (hx : letI := A.torusMulAction
      letI := A.orbitMetric
      A.relativePolyhedralToMetricCurrent x = 0) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ S R : OrientedSegmentSum,
      A.orientedSegmentSumToRelativePolyhedral S = x ∧
      ∀ f, A.IsRelativeCoefficientTest f → ∀ π,
        A.quotientSegmentSumCurrentAction f π (S - (2 : ℕ) • R) = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨S, hS⟩ :=
    A.surjective_orientedSegmentSumToRelativePolyhedral hEffective x
  have hClass : A.orientedSegmentSumToRelativeMetricClass S = 0 := by
    rw [← A.relativePolyhedralToMetricCurrent_orientedSegmentSum, hS, hx]
  have hMk : (QuotientAddGroup.mk
      (A.orientedSegmentSumToSignedMetricAction S) :
        A.RelativeSegmentMetricCurrentClasses) = 0 := hClass
  obtain ⟨U, V, hUV, hV⟩ :=
    (A.relativeSegmentMetricCurrentClass_mk_eq_zero_iff
      (A.orientedSegmentSumToSignedMetricAction S)).mp hMk
  obtain ⟨R, hR⟩ := U.property
  have hRU : A.orientedSegmentSumToSignedMetricAction R = U :=
    Subtype.ext hR
  refine ⟨S, R, hS, ?_⟩
  intro f hf π
  have hDifference :
      A.orientedSegmentSumToSignedMetricAction (S - (2 : ℕ) • R) = V := by
    rw [map_sub, map_nsmul, hRU, hUV]
    abel
  change (A.orientedSegmentSumToSignedMetricAction
    (S - (2 : ℕ) • R)).val f π = 0
  rw [hDifference]
  exact hV f hf π

/-- A finite signed segment action which vanishes on all relative tests is
zero, provided every atom in its support is separated from the mirror locus
and from all the other atoms. -/
theorem orientedSegmentSum_eq_zero_of_relativeVanishing_of_separated
    (S : OrientedSegmentSum)
    (hSeparated : letI := A.torusMulAction
      letI := A.orbitMetric
      ∀ ab ∈ S.support, ∃ E : Set (TorusOrbit G basis), ∃ δ : ℝ,
        0 < δ ∧
        A.quotientMirrorLocus ⊆ E ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          δ ≤ infDist (A.quotientCurrentLine ab.1 ab.2 t) E) ∧
        (∀ cd ∈ S.support, cd ≠ ab →
          ∀ t ∈ Icc (0 : ℝ) 1,
            A.quotientCurrentLine cd.1 cd.2 t ∈ E) ∧
        torusOrbitProjection G basis (ab.1 : Torus basis) ≠
          torusOrbitProjection G basis (ab.2 : Torus basis))
    (hVanish : letI := A.torusMulAction
      letI := A.orbitMetric
      ∀ f, A.IsRelativeCoefficientTest f → ∀ π,
        A.quotientSegmentSumCurrentAction f π S = 0) :
    S = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  ext ab
  by_cases hab : ab ∈ S.support
  · obtain ⟨E, δ, hδ, hMirror, hGap, hExcluded, hEndpoints⟩ :=
      hSeparated ab hab
    exact A.coefficient_eq_zero_of_relativeVanishing_of_separated
      S ab.1 ab.2 E hδ hMirror hGap hExcluded hEndpoints hVanish
  · exact Finsupp.notMem_support_iff.mp hab

/-- If subtracting a doubled signed family produces a separated action which
vanishes on every relative test, then the original family represents zero in
the relative mod-two polyhedral quotient. -/
theorem orientedSegmentSumToRelativePolyhedral_eq_zero_of_separated_difference
    (S R : OrientedSegmentSum)
    (hSeparated : letI := A.torusMulAction
      letI := A.orbitMetric
      ∀ ab ∈ (S - (2 : ℕ) • R).support,
        ∃ E : Set (TorusOrbit G basis), ∃ δ : ℝ,
          0 < δ ∧
          A.quotientMirrorLocus ⊆ E ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            δ ≤ infDist (A.quotientCurrentLine ab.1 ab.2 t) E) ∧
          (∀ cd ∈ (S - (2 : ℕ) • R).support, cd ≠ ab →
            ∀ t ∈ Icc (0 : ℝ) 1,
              A.quotientCurrentLine cd.1 cd.2 t ∈ E) ∧
          torusOrbitProjection G basis (ab.1 : Torus basis) ≠
            torusOrbitProjection G basis (ab.2 : Torus basis))
    (hVanish : letI := A.torusMulAction
      letI := A.orbitMetric
      ∀ f, A.IsRelativeCoefficientTest f → ∀ π,
        A.quotientSegmentSumCurrentAction f π (S - (2 : ℕ) • R) = 0) :
    A.orientedSegmentSumToRelativePolyhedral S = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  have hDifference : S - (2 : ℕ) • R = 0 :=
    A.orientedSegmentSum_eq_zero_of_relativeVanishing_of_separated
      (S - (2 : ℕ) • R) hSeparated hVanish
  have hS : S = (2 : ℕ) • R := sub_eq_zero.mp hDifference
  rw [hS, map_nsmul, two_nsmul, A.add_self_relativePolyhedralOneChains]

/-- Conditional global faithfulness, with only the geometric producer left as
a hypothesis.  It asks that every relative-vanishing signed family can be
replaced, without changing its relative polyhedral class, by a separated
relative-vanishing family.  The preceding algebraic lemma supplies the doubled
subtraction automatically from a zero metric class. -/
theorem relativePolyhedralToMetricCurrent_injective_of_compatibleSeparatedRefinement
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hRefine : letI := A.torusMulAction
      letI := A.orbitMetric
      ∀ W : OrientedSegmentSum,
        (∀ f, A.IsRelativeCoefficientTest f → ∀ π,
          A.quotientSegmentSumCurrentAction f π W = 0) →
        ∃ T : OrientedSegmentSum,
          A.orientedSegmentSumToRelativePolyhedral T =
              A.orientedSegmentSumToRelativePolyhedral W ∧
          (∀ ab ∈ T.support,
            ∃ E : Set (TorusOrbit G basis), ∃ δ : ℝ,
              0 < δ ∧
              A.quotientMirrorLocus ⊆ E ∧
              (∀ t ∈ Icc (0 : ℝ) 1,
                δ ≤ infDist (A.quotientCurrentLine ab.1 ab.2 t) E) ∧
              (∀ cd ∈ T.support, cd ≠ ab →
                ∀ t ∈ Icc (0 : ℝ) 1,
                  A.quotientCurrentLine cd.1 cd.2 t ∈ E) ∧
              torusOrbitProjection G basis (ab.1 : Torus basis) ≠
                torusOrbitProjection G basis (ab.2 : Torus basis)) ∧
          (∀ f, A.IsRelativeCoefficientTest f → ∀ π,
            A.quotientSegmentSumCurrentAction f π T = 0)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Function.Injective A.relativePolyhedralToMetricCurrent := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨S, R, hS, hVanish⟩ :=
    A.exists_even_subtraction_relativeVanishing_of_metric_zero hEffective x hx
  obtain ⟨T, hTclass, hSeparated, hTVanish⟩ :=
    hRefine (S - (2 : ℕ) • R) hVanish
  have hT : T = 0 :=
    A.orientedSegmentSum_eq_zero_of_relativeVanishing_of_separated
      T hSeparated hTVanish
  have hDifference :
      A.orientedSegmentSumToRelativePolyhedral (S - (2 : ℕ) • R) = 0 := by
    rw [← hTclass, hT, map_zero]
  have hDecomp : S = (2 : ℕ) • R + (S - (2 : ℕ) • R) := by abel
  rw [← hS, hDecomp, map_add, map_nsmul, two_nsmul,
    A.add_self_relativePolyhedralOneChains, hDifference]
  exact zero_add (0 : A.RelativePolyhedralOneChains)

end MinMax.FlatTorus.AffineTorusAction
