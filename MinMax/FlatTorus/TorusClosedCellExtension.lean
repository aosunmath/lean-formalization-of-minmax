import MinMax.FlatTorus.TorusMassLocalExtension
import MinMax.VolumeSpectrum.ClosedCellGluing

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
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  obtain ⟨δ, hδ, hExtend⟩ := exists_torusMass_ball_extension_near_anchor (basis := basis) (V := V) hε
  refine ⟨δ, hδ, ?_⟩
  intro A B hA hB hSep e hBoundary hOverlap a f hNear
  let i (s : sphere (0 : V) 1) : closedBall (0 : V) 1 := ⟨s.val, sphere_subset_closedBall s.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hCell (j : J) : ∃ g : C(B j, FinitePerimeterIndicatorClass basis),
      (∀ x (hxA : x ∈ A) (hxB : x ∈ B j), f ⟨x, hxA⟩ = g ⟨x, hxB⟩) ∧
      ∀ x, dist (a j) (g x) ≤ ε ∧ torusFinitePerimeterClassPerimeter (g x) ≤
        torusFinitePerimeterClassPerimeter (a j) + ε := by
    let boundary : C(sphere (0 : V) 1, A) := ⟨fun s => ⟨(e j (i s)).val, hBoundary j s⟩,
      (continuous_subtype_val.comp ((e j).continuous.comp hi)).subtype_mk _⟩
    obtain ⟨p, _, hpBoundary, hp⟩ := hExtend (a j) (f.comp boundary) (hNear j)
    let g : C(B j, FinitePerimeterIndicatorClass basis) := p.comp ⟨(e j).symm, (e j).symm.continuous⟩
    refine ⟨g, fun x hxA hxB => ?_, fun x => hp ((e j).symm x)⟩
    obtain ⟨s, hs⟩ := hOverlap j x hxA hxB
    have hE : e j (i s) = ⟨x, hxB⟩ := Subtype.ext hs
    change f ⟨x, hxA⟩ = p ((e j).symm ⟨x, hxB⟩)
    rw [← hE, (e j).symm_apply_apply, hpBoundary s]
    exact congrArg f (Subtype.ext hs.symm)
  choose g hgOld hgBound using hCell
  let S : Option J → Set X := fun j => j.elim A B
  let F : ∀ j, C(S j, FinitePerimeterIndicatorClass basis)
    | none => f
    | some j => g j
  have hClosed : ∀ j, IsClosed (S j)
    | none => hA
    | some j => hB j
  have hAgree : ∀ j k x (hj : x ∈ S j) (hk : x ∈ S k), F j ⟨x, hj⟩ = F k ⟨x, hk⟩ := by
    intro j k x hj hk
    cases j with
    | none =>
        cases k with
        | none => rfl
        | some k => exact hgOld k x hj hk
    | some j =>
        cases k with
        | none => exact (hgOld j x hk hj).symm
        | some k =>
          by_cases he : j = k
          · subst k
            rfl
          · have hx := hSep j k he ⟨hj, hk⟩
            exact (hgOld j x hx hj).symm.trans (hgOld k x hx hk)
  obtain ⟨G, hG, _⟩ := exists_continuous_glue_finite_closed_cover S hClosed F hAgree
  let K := (A ∪ ⋃ j, B j : Set X)
  have hCover : K ⊆ ⋃ j, S j := by
    rintro x (hx | hx)
    · exact mem_iUnion.mpr ⟨none, hx⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨some j, hj⟩
  let p : C(K, FinitePerimeterIndicatorClass basis) := G.comp
    ⟨fun x => ⟨x.val, hCover x.property⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨p, fun x => hG none x, fun j x => ?_⟩
  have he : p ⟨x.val, Or.inr (mem_iUnion.mpr ⟨j, x.property⟩)⟩ = g j x := hG (some j) x
  rw [he]
  exact hgBound j x

end MinMax.FlatTorus
