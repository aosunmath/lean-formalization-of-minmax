import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset

/-! # Countability of isolated points of a set -/

namespace MinMax

open Set

/-- The isolated points of a subset of a second-countable space form a countable set. -/
theorem countable_isolated_points {α : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    (S : Set α) : {x ∈ S | x ∉ closure (S \ {x})}.Countable := by
  let E := {x ∈ S | x ∉ closure (S \ {x})}
  have hDiscrete : IsDiscrete E := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    refine ⟨(closure (S \ {x}))ᶜ, isClosed_closure.isOpen_compl, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyE⟩
      apply mem_singleton_iff.mpr
      by_contra hn
      exact hy (subset_closure ⟨hyE.1, hn⟩)
    · rintro rfl
      exact ⟨hx.2, hx⟩
  exact IsLindelof.of_coe.countable_of_isDiscrete hDiscrete

end MinMax
