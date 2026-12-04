import MinMax.FlatTorus.EuclideanPointGroupQuotient
import MinMax.FlatTorus.QuotientGeodesicSegments

/-! # Equality of the plane and torus orbit distances -/

namespace MinMax.FlatTorus

open Metric Set

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}

/-- A torus presentation of the plane orbit relation preserves its minimum distance. -/
theorem isLeast_planeOrbitDistances_of_affineProjection
    (Γ : Subgroup EuclideanPlaneIsometry) (A : AffineTorusAction G basis)
    (hOrbit : letI := euclideanPlaneMulAction Γ
      letI := A.torusMulAction
      ∀ x y : Plane, MulAction.orbitRel Γ Plane x y ↔
        MulAction.orbitRel G (Torus basis) (x : Torus basis) (y : Torus basis)) (x y : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    IsLeast (range fun g : Γ => dist (g.val x) y)
      (dist (torusOrbitProjection G basis (x : Torus basis)) (torusOrbitProjection G basis (y : Torus basis))) := by
  let _ := euclideanPlaneMulAction Γ
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let p : Plane → TorusOrbit G basis := fun v => torusOrbitProjection G basis (v : Torus basis)
  have hLipschitz : LipschitzWith 1 p := by
    change LipschitzWith 1 (orbitQuotientProjection G (Torus basis) ∘ (fun v : Plane => (v : Torus basis)))
    have h := A.lipschitzWith_orbitProjection.comp (lipschitzWith_torusProjection basis)
    simpa only [one_mul] using h
  have hProject (u v : Plane) : p u = p v ↔ MulAction.orbitRel Γ Plane u v :=
    ⟨fun h => (hOrbit u v).mpr (Quotient.exact h), fun h => Quotient.sound ((hOrbit u v).mp h)⟩
  change IsLeast (range fun g : Γ => dist (g.val x) y) (dist (p x) (p y))
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, hDist⟩ := A.exists_affineQuotientPlaneLift_dist_eq y (p x)
    have hz' : p z = p x := hz
    obtain ⟨g, hg⟩ := (hProject z x).mp hz'
    exact ⟨g, (congrArg (fun u : Plane => dist u y) hg).trans hDist⟩
  · rintro _ ⟨g, rfl⟩
    have h := hLipschitz.dist_le_mul (g.val x) y
    have hg : p (g.val x) = p x := (hProject (g.val x) x).mpr ⟨g, rfl⟩
    simpa only [hg, NNReal.coe_one, one_mul] using h

/-- The flat metric on the translation torus modulo its point group is the
minimum Euclidean distance between the original plane orbits. -/
theorem isLeast_euclideanPointGroupTorusOrbitDistance
    (Γ : Subgroup EuclideanPlaneIsometry) [Finite (euclideanLinearRepresentation Γ).range]
    (hb : (lattice basis).toAddSubgroup = euclideanTranslationVectors Γ) (x y : Plane) :
    let A := euclideanPointGroupTorusAction Γ hb
    letI := A.torusMulAction
    letI := A.orbitMetric
    IsLeast (range fun g : Γ => dist (g.val x) y)
      (dist (torusOrbitProjection (euclideanLinearRepresentation Γ).range basis (x : Torus basis))
        (torusOrbitProjection (euclideanLinearRepresentation Γ).range basis (y : Torus basis))) :=
  isLeast_planeOrbitDistances_of_affineProjection Γ (euclideanPointGroupTorusAction Γ hb)
    (euclideanPointGroupTorusAction_orbitRel_iff Γ hb) x y

end MinMax.FlatTorus
