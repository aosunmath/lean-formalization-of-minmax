import MinMax.FlatTorus.HomologyStrata
import MinMax.FlatTorus.LatticePolygon
import MinMax.VolumeSpectrum.StratifiedObstruction

/-!
# The equivariant sphere map in the torus lower bound

The realized nonzero half-homology classes index the strata. Even cardinality
gives room for a two-coordinate block for every nonempty class set.
-/

namespace MinMax.FlatTorus.HomologyStrata

open Set Function

/-- Closed loci of realized homology classes and the local odd maps give the
global sphere map used in the torus lower bound. -/
theorem exists_odd_unit_map_of_homology_strata {X Y : Type*} {basis : LatticeBasis}
    [TopologicalSpace X] [NormalSpace X] [TopologicalSpace Y] [NormalSpace Y]
    {π : Y → X} {τ : Y → Y} {p : ℕ}
    (hπ : Continuous π) (hπclosed : IsClosedMap π)
    (hτ : Continuous τ) (hinv : Involutive τ) (hproj : ∀ y, π (τ y) = π y)
    (classes : X → Finset (lattice basis)) (all : Finset (lattice basis))
    (hbound : ∀ x, classes x ⊆ all)
    (hclosed : ∀ a, IsClosed {x | a ∈ classes x})
    (hzero : ∀ x, 0 ∉ classes x) (hneg : ∀ x z, z ∈ classes x → -z ∈ classes x)
    (associated : X → LatticePolygon basis)
    (hmem : ∀ x z, z ∈ classes x → z ∈ (associated x).latticePoints)
    (hcount : ∀ x, (associated x).latticePointCount ≤ p)
    (hlocal : ∀ S : Finset (lattice basis), ∀ K : Set X,
      IsClosed K → (∀ x ∈ K, classes x = S) →
      ∃ f : C(π ⁻¹' K, EuclideanSpace ℝ (Fin (if S.Nonempty then 2 else 1))),
        (∀ y, ‖f y‖ = 1) ∧ ∀ y : π ⁻¹' K, f ⟨τ y.val, by
          change π (τ y.val) ∈ K
          rw [hproj]
          exact y.property⟩ = -f y) :
    ∃ F : Y → EuclideanSpace ℝ (Fin p), Continuous F ∧
      (∀ y, ‖F y‖ = 1) ∧ ∀ y, F (τ y) = -F y := by
  classical
  have hfinite : (range classes).Finite := all.powerset.finite_toSet.subset (by
    rintro _ ⟨x, rfl⟩
    exact Finset.mem_powerset.mpr (hbound x))
  let : Fintype (range classes) := hfinite.fintype
  let label (x : X) : range classes := ⟨classes x, mem_range_self x⟩
  let rank (S : range classes) := S.val.card + 1
  let dim (S : range classes) := if S.val.Nonempty then 2 else 1
  have heven (x : X) := LatticePolygon.card_eq_two_mul_of_neg_mem (classes x) (hzero x) (hneg x)
  apply EquivariantSphere.exists_odd_unit_map_of_strata hπ hπclosed hτ hinv hproj label
    (fun S => isClosed_realizes_all classes hclosed S.val) rank dim
  · intro S
    change (if S.val.Nonempty then 2 else 1) ≤ S.val.card + 1
    split_ifs with hS
    · have := hS.card_pos
      omega
    · omega
  · intro S
    obtain ⟨x, hx⟩ := S.property
    change S.val.card + 1 ≤ p
    rw [← hx]
    exact ((associated x).card_add_one_le_latticePointCount (classes x) (hzero x) (hmem x)).trans
      (hcount x)
  · intro S T hST
    have hcard : S.val.card < T.val.card := Finset.card_lt_card hST
    obtain ⟨x, hx⟩ := S.property
    obtain ⟨y, hy⟩ := T.property
    obtain ⟨j, hj⟩ := heven x
    obtain ⟨k, hk⟩ := heven y
    rw [hx] at hj
    rw [hy] at hk
    change S.val.card + 1 + (if T.val.Nonempty then 2 else 1) ≤ T.val.card + 1
    split_ifs <;> omega
  · intro S K hK hKl
    exact hlocal S.val K hK (fun x hx => congrArg Subtype.val (hKl x hx))

end MinMax.FlatTorus.HomologyStrata
