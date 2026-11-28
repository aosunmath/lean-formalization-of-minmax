import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Piecewise

/-!
# The sign map from a continuous choice of filling

A continuous section of a double cover gives two disjoint sheets.
Assigning signs to them gives an odd unit map into the real line.
-/

namespace MinMax.EquivariantSphere

open Set Function Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  [CompactSpace X] [T2Space Z]
  {π : C(Z, X)} {τ : Z → Z}

theorem exists_odd_sign_map_of_section (s : C(X, Z)) (hs : RightInverse s π)
    (hτ : Continuous τ) (hinv : Involutive τ) (hfree : ∀ z, τ z ≠ z)
    (hproj : ∀ z, π (τ z) = π z) (hfiber : ∀ {z w}, π z = π w → z = w ∨ z = τ w) :
    ∃ f : C(Z, ℝ), (∀ z, ‖f z‖ = 1) ∧ ∀ z, f (τ z) = -f z := by
  classical
  let A : Set Z := range s
  let B : Set Z := range (τ ∘ s)
  have hA : IsClosed A := (isCompact_range s.continuous).isClosed
  have hB : IsClosed B := (isCompact_range (hτ.comp s.continuous)).isClosed
  have hdisj : Disjoint A B := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have hxy : y = x := by
      have h := congrArg π hy
      change π (τ (s y)) = π (s x) at h
      rw [hproj] at h
      exact (hs y).symm.trans (h.trans (hs x))
    exact hfree (s x) (by simpa only [comp_apply, hxy] using hy)
  have hcover (z : Z) : z ∈ A ∨ z ∈ B := by
    rcases hfiber (hs (π z)).symm with hz | hz
    · exact Or.inl ⟨π z, hz.symm⟩
    · exact Or.inr ⟨π z, hz.symm⟩
  have hcompl : Aᶜ = B := by
    ext z
    exact ⟨fun hz => (hcover z).resolve_left hz, fun hz hA' => disjoint_left.mp hdisj hA' hz⟩
  have hAopen : IsOpen A := isClosed_compl_iff.mp (hcompl.symm ▸ hB)
  have hfront : frontier A = ∅ := by rw [frontier, hA.closure_eq, hAopen.interior_eq, sdiff_self]
  let f : C(Z, ℝ) :=
    ⟨A.piecewise (fun _ => 1) (fun _ => -1), continuous_piecewise
      (fun z hz => (show z ∈ (∅ : Set Z) from hfront ▸ hz).elim)
      continuous_const.continuousOn continuous_const.continuousOn⟩
  have hneg (z : Z) : τ z ∈ A ↔ z ∉ A := by
    constructor
    · intro ht hz
      obtain ⟨x, hx⟩ := hz
      exact disjoint_left.mp hdisj ht ⟨x, congrArg τ hx⟩
    · intro hz
      obtain ⟨x, hx⟩ := (hcover z).resolve_left hz
      exact ⟨x, (hinv (s x)).symm.trans (congrArg τ hx)⟩
  refine ⟨f, fun z => ?_, fun z => ?_⟩
  · by_cases hz : z ∈ A <;> simp [f, piecewise, hz]
  · by_cases hz : z ∈ A
    · have ht : τ z ∉ A := fun ht => (hneg z).mp ht hz
      simp [f, piecewise, hz, ht]
    · have ht : τ z ∈ A := (hneg z).mpr hz
      simp [f, piecewise, hz, ht]

variable [T2Space X] [TopologicalSpace Y] [CompactSpace Y]

/-- A continuous representative-dependent choice that agrees on each fiber
descends to a section and gives the odd sign map. -/
theorem exists_odd_sign_map_of_representative_choice (p : C(Y, X)) (hsurj : Surjective p)
    (chooseFilling : C(Y, Z)) (hfilling : ∀ y, π (chooseFilling y) = p y)
    (hwellDefined : FactorsThrough chooseFilling p)
    (hτ : Continuous τ) (hinv : Involutive τ) (hfree : ∀ z, τ z ≠ z)
    (hproj : ∀ z, π (τ z) = π z) (hfiber : ∀ {z w}, π z = π w → z = w ∨ z = τ w) :
    ∃ f : C(Z, ℝ), (∀ z, ‖f z‖ = 1) ∧ ∀ z, f (τ z) = -f z := by
  have hp : IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap p.continuous hsurj
  let s := hp.lift chooseFilling hwellDefined
  have hs (x : X) : π (s x) = x := by
    obtain ⟨y, rfl⟩ := hsurj x
    have heq : s (p y) = chooseFilling y :=
      congrArg (fun f : C(Y, Z) => f y) (hp.lift_comp chooseFilling hwellDefined)
    rw [heq, hfilling]
  exact exists_odd_sign_map_of_section s hs hτ hinv hfree hproj hfiber

end MinMax.EquivariantSphere
