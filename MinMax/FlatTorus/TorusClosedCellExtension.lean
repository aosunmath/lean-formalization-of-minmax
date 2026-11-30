import MinMax.FlatTorus.TorusMassLocalExtension
import MinMax.VolumeSpectrum.ClosedBallCellExtension

/-!
# Attaching a closed parameter cell in the torus mass topology

An existing family and a mass-controlled extension over a ball agree on
the attaching sphere, and therefore paste on the enlarged parameter space.
-/

namespace MinMax.FlatTorus

open Metric Set

variable {basis : LatticeBasis}

/-- A finite layer of closed cells can be attached to a mass-continuous
family when the map on each attaching sphere is sufficiently close to
that cell's anchor. -/
theorem exists_torusMass_paste_finite_closed_cells
    {J V X : Type*} [Finite J] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [Nonempty (sphere (0 : V) 1)] [TopologicalSpace X]
    {ε : ℝ} (hε : 0 < ε) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ δ > 0, ∀ {A : Set X} {B : J → Set X}, IsClosed A → (∀ j, IsClosed (B j)) →
      (∀ j k : J, j ≠ k → B j ∩ B k ⊆ A) →
      ∀ (e : ∀ j, closedBall (0 : V) 1 ≃ₜ B j)
        (hBoundary : ∀ j (s : sphere (0 : V) 1), (e j ⟨s.val, sphere_subset_closedBall s.property⟩).val ∈ A)
        (_ : ∀ j (x : X), x ∈ A → x ∈ B j →
          ∃ s : sphere (0 : V) 1, (e j ⟨s.val, sphere_subset_closedBall s.property⟩).val = x)
        (a : J → FinitePerimeterIndicatorClass basis) (f : C(A, FinitePerimeterIndicatorClass basis)),
        (∀ j (s : sphere (0 : V) 1),
          dist (a j) (f ⟨(e j ⟨s.val, sphere_subset_closedBall s.property⟩).val, hBoundary j s⟩) ≤ δ) →
        ∃ F : C((A ∪ ⋃ j, B j : Set X), FinitePerimeterIndicatorClass basis),
          (∀ x : A, F ⟨x.val, Or.inl x.property⟩ = f x) ∧
          ∀ j (x : B j), dist (a j) (F ⟨x.val, Or.inr (mem_iUnion.mpr ⟨j, x.property⟩)⟩) ≤ ε ∧
            torusFinitePerimeterClassPerimeter (F ⟨x.val, Or.inr (mem_iUnion.mpr ⟨j, x.property⟩)⟩) ≤
              torusFinitePerimeterClassPerimeter (a j) + ε := by
  let _ := torusIndicatorMassMetric (basis := basis)
  exact exists_paste_finite_closed_ball_cells_of_extension torusFinitePerimeterClassPerimeter ε
    (exists_torusMass_ball_extension_near_anchor (basis := basis) (V := V) hε)

end MinMax.FlatTorus
