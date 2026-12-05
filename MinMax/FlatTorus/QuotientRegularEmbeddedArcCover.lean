import MinMax.FlatTorus.BoundedSubsetPlanePathCover
import MinMax.FlatTorus.QuotientGeodesicSegments
import MinMax.FlatTorus.QuotientRegularIsometricCover

/-!
# Embedded arc covers in regular quotient balls

An embedded torus-arc cover whose arcs lie in one regular isometric ball
projects to an embedded Lipschitz-arc cover in the corresponding quotient
ball.  The omitted Hausdorff-null set remains null because the orbit
projection is globally one-Lipschitz.

This is a purely geometric transport statement; it does not use current
actions or any pre-existing notion of quotient rectifiable current.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set unitInterval
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

/-- Embedded torus arcs contained in an isometric regular ball project to
injective Lipschitz quotient paths in the matching quotient ball, and their
Hausdorff-null cover remainder remains null. -/
theorem exists_quotient_embeddedArc_cover_of_torus_arcs_in_ball
    {ι : Type*} [Countable ι]
    (x : Torus basis) {r : ℝ} (hr : 0 < r)
    (hIso : letI := A.torusMulAction
      letI := A.orbitMetric
      Isometry (fun z : ball x r => torusOrbitProjection G basis z.val))
    (S : Set (Torus basis)) (_hS : S ⊆ ball x r)
    (α : ι → EmbeddedTorusArc basis)
    (hα : ∀ i, range (α i).path ⊆ ball x r)
    (hNull : (μH[1] : Measure (Torus basis))
      (S \ ⋃ n, range (α n).path) = 0) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ γ : ι → C(I, TorusOrbit G basis),
      (∀ i, LipschitzWith (α i).lipConstant (γ i)) ∧
      (∀ i, Injective (γ i)) ∧
      (∀ i, range (γ i) ⊆ ball (torusOrbitProjection G basis x) r) ∧
      (μH[1] : Measure (TorusOrbit G basis))
        (torusOrbitProjection G basis '' S \ ⋃ n, range (γ n)) = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  have hqLip : LipschitzWith 1 q := by
    change LipschitzWith 1 (orbitQuotientProjection G (Torus basis))
    exact A.lipschitzWith_orbitProjection
  let γ (i : ι) : C(I, TorusOrbit G basis) :=
    ⟨fun t => q ((α i).path t),
      hqLip.continuous.comp (α i).path.continuous⟩
  have hγLip (i : ι) : LipschitzWith (α i).lipConstant (γ i) := by
    change LipschitzWith (α i).lipConstant (q ∘ (α i).path)
    simpa only [one_mul] using hqLip.comp (α i).lipschitz
  have hγInj (i : ι) : Injective (γ i) := by
    intro u v huv
    let u' : ball x r := ⟨(α i).path u, hα i (mem_range_self u)⟩
    let v' : ball x r := ⟨(α i).path v, hα i (mem_range_self v)⟩
    have huv' : (fun z : ball x r => q z.val) u' =
        (fun z : ball x r => q z.val) v' := huv
    exact (α i).injective (congrArg Subtype.val (hIso.injective huv'))
  have hγBall (i : ι) : range (γ i) ⊆ ball (q x) r := by
    rintro _ ⟨t, rfl⟩
    let u : ball x r := ⟨(α i).path t, hα i (mem_range_self t)⟩
    let v : ball x r := ⟨x, mem_ball_self hr⟩
    change dist (q ((α i).path t)) (q x) < r
    rw [show dist (q ((α i).path t)) (q x) = dist u v from hIso.dist_eq u v]
    exact u.property
  let D := S \ ⋃ n, range (α n).path
  have hqD : (μH[1] : Measure (TorusOrbit G basis)) (q '' D) = 0 := by
    have h := hqLip.hausdorffMeasure_image_le (d := 1) zero_le_one D
    change (μH[1] : Measure (TorusOrbit G basis)) (q '' D) ≤ _ at h
    rw [hNull, mul_zero] at h
    exact le_antisymm h bot_le
  refine ⟨γ, hγLip, hγInj, hγBall, measure_mono_null ?_ hqD⟩
  rintro y ⟨⟨z, hzS, rfl⟩, hzNot⟩
  refine ⟨z, ⟨hzS, ?_⟩, rfl⟩
  intro hzArc
  obtain ⟨n, t, ht⟩ := mem_iUnion.mp hzArc
  apply hzNot
  exact mem_iUnion.mpr ⟨n, t, congrArg q ht⟩

end MinMax.FlatTorus.AffineTorusAction
