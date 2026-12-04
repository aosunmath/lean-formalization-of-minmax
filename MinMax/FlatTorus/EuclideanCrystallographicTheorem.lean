import MinMax.FlatTorus.EuclideanCocompactTranslation
import MinMax.FlatTorus.EuclideanPlaneDiscreteness
import MinMax.FlatTorus.EuclideanPointGroupQuotient

/-! # Crystallographic reduction of discrete cocompact plane groups -/

namespace MinMax.FlatTorus

open Function Metric Set Topology

/-- Compactness of the plane orbit space makes the orbit of the origin
coarsely dense. -/
theorem exists_bounded_distance_to_euclideanOrbit_of_compact_quotient
    (Γ : Subgroup EuclideanPlaneIsometry)
    (hCompact : letI := euclideanPlaneMulAction Γ
      CompactSpace (MulAction.orbitRel.Quotient Γ Plane)) :
    ∃ R : ℝ, ∀ x : Plane, ∃ g : Γ, dist (g.val 0) x ≤ R := by
  classical
  let _ := euclideanPlaneMulAction Γ
  let _ := hCompact
  let _ : ContinuousConstSMul Γ Plane := ⟨fun g => g.val.isometry.continuous⟩
  let Q := MulAction.orbitRel.Quotient Γ Plane
  let p : Plane → Q := Quotient.mk''
  let U (r : ℝ) : Set Q := p '' ball 0 r
  have hOpen (r : ℝ) : IsOpen (U r) :=
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ isOpen_ball
  have hCover : (univ : Set Q) ⊆ ⋃ r : ℝ, U r := by
    intro y _
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    exact mem_iUnion.mpr ⟨dist x 0 + 1, x, mem_ball.mpr (by linarith), rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hOpen hCover
  obtain ⟨R, hR⟩ := s.finite_toSet.bddAbove
  refine ⟨R, fun x => ?_⟩
  obtain ⟨r, hr⟩ := mem_iUnion.mp (hs (mem_univ (p x)))
  obtain ⟨hrs, y, hy, hxy⟩ := mem_iUnion.mp hr
  obtain ⟨g, hg⟩ := (Quotient.exact hxy.symm : MulAction.orbitRel Γ Plane x y)
  change g.val y = x at hg
  refine ⟨g, ?_⟩
  rw [← hg, g.val.isometry.dist_eq, dist_comm]
  exact (mem_ball.mp hy).le.trans (hR hrs)

/-- A discrete cocompact plane group has a finite-index full translation lattice,
and its plane orbit space is the finite affine quotient of the translation torus. -/
theorem euclidean_crystallographic_reduction
    (Γ : Subgroup EuclideanPlaneIsometry)
    (hDiscrete : IsDiscrete (range fun g : Γ => euclideanPlaneFrameImages g.val))
    (hCompact : letI := euclideanPlaneMulAction Γ
      CompactSpace (MulAction.orbitRel.Quotient Γ Plane)) :
    (euclideanTranslationSubgroup Γ).FiniteIndex ∧ Finite (euclideanLinearRepresentation Γ).range ∧
      ∃ (b : LatticeBasis) (hb : (lattice b).toAddSubgroup = euclideanTranslationVectors Γ),
        letI := euclideanPlaneMulAction Γ
        letI := (euclideanPointGroupTorusAction Γ hb).torusMulAction
        Nonempty (MulAction.orbitRel.Quotient Γ Plane ≃ₜ TorusOrbit (euclideanLinearRepresentation Γ).range b) := by
  have hProper := finite_euclideanPlaneDisplacement_of_discreteFrameImages Γ hDiscrete
  have hCoarse := exists_bounded_distance_to_euclideanOrbit_of_compact_quotient Γ hCompact
  have hTranslation := isDiscrete_euclideanTranslationVectors_of_discreteFrameImages Γ hDiscrete
  let _ : Finite (euclideanLinearRepresentation Γ).range :=
    finite_euclideanLinearRepresentation_range_of_proper_cocompact Γ hProper hCoarse hTranslation
  obtain ⟨b, hb⟩ := exists_lattice_eq_euclideanTranslationVectors Γ hTranslation hCoarse
  exact ⟨Subgroup.finiteIndex_ker (euclideanLinearRepresentation Γ), inferInstance,
    b, hb, ⟨euclideanPlaneOrbitHomeomorphPointGroupTorusOrbit Γ hb⟩⟩

end MinMax.FlatTorus
