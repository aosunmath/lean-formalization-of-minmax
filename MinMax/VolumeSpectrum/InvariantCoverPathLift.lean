import Mathlib.Topology.Homotopy.Lifting

/-!
# Fixed points under a path lift

A symmetry of a covering sends a lift to another lift of the same base
path. If it fixes the starting point, uniqueness gives a fixed lift.
-/

namespace MinMax

open Topology
open scoped unitInterval

/-- A path in the common fixed locus of base symmetries lifts to the common
fixed locus upstairs if its initial lift is fixed. -/
theorem exists_coverPath_lift_in_fixed_locus
    {J E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {π : E → B} (hπ : IsCoveringMap π) {x y : B} (γ : Path x y)
    (e : E) (he : x = π e) (T : J → C(E, E))
    (hProject : ∀ j t u, π u = γ t → π (T j u) = γ t)
    (hSource : ∀ j, T j e = e) :
    ∃ F : C(I, E), F 0 = e ∧ (∀ t, π (F t) = γ t) ∧ ∀ j t, T j (F t) = F t := by
  let F := hπ.liftPath γ e (γ.source.trans he)
  have h₀ : F 0 = e := hπ.liftPath_zero γ e _
  have hF (t : I) : π (F t) = γ t := congrFun (hπ.liftPath_lifts γ e _) t
  refine ⟨F, h₀, hF, fun j t => ?_⟩
  have h : (T j).comp F = F := by
    apply (hπ.eq_liftPath_iff' (γ := γ) (e := e) (γ.source.trans he)).mpr
    refine ⟨funext fun s => ?_, ?_⟩
    · change π (T j (F s)) = γ s
      exact hProject j s (F s) (hF s)
    · change T j (F 0) = e
      rw [h₀, hSource]
  exact congrArg (fun g : C(I, E) => g t) h

end MinMax
