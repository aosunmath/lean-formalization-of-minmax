import MinMax.FlatTorus.AffineFourier
import MinMax.FlatTorus.HomologyStrata
import MinMax.FlatTorus.QuotientSpectrum
import MinMax.VolumeSpectrum.StratifiedObstruction

/-!
# The equivariant sphere map in the quotient lower bound

In an affine quotient, the compatible orbit count supplies the rank and the
antipodal orbit criterion supplies the block dimension. The remaining inputs
are the geometric assignment of polygons and the local maps on the filling
cover.
-/

namespace MinMax.FlatTorus

open Set Function

/-- Containing a fixed polygon is closed when the assigned polygons are the
convex hulls of the realized class sets and the origin. -/
theorem isClosed_polygon_containment_of_realized_classes {Slice : Type*} [TopologicalSpace Slice]
    {basis : LatticeBasis} (classes : Slice → Finset (lattice basis))
    (all : Finset (lattice basis)) (hbound : ∀ x, classes x ⊆ all)
    (hclosed : ∀ a, IsClosed {x | a ∈ classes x})
    (associated : Slice → LatticePolygon basis)
    (hgen : ∀ x, ((associated x).generators : Set (lattice basis)) =
      insert 0 (classes x : Set (lattice basis)))
    (P : LatticePolygon basis) :
    IsClosed {x | P.carrier ⊆ (associated x).carrier} := by
  let test (S : Finset (lattice basis)) : Prop :=
    P.carrier ⊆ convexHull ℝ (Subtype.val '' insert (0 : lattice basis) (S : Set (lattice basis)))
  have htest : Monotone test := by
    intro s t hst hs
    exact hs.trans (convexHull_mono (image_mono (insert_subset_insert hst)))
  have heq : {x | P.carrier ⊆ (associated x).carrier} = {x | test (classes x)} := by
    ext x
    change (P.carrier ⊆ convexHull ℝ (Subtype.val ''
      ((associated x).generators : Set (lattice basis)))) ↔ test (classes x)
    rw [hgen x]
  rw [heq]
  exact HomologyStrata.isClosed_of_monotone classes hclosed all hbound test htest

/-- The quotient obstruction produces an odd map into the unit sphere in p
coordinates from local odd maps in the dimensions determined by the polygons. -/
theorem AffineTorusAction.exists_odd_unit_map_of_polygon_strata
    {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
    {X Y I : Type*} [TopologicalSpace X] [NormalSpace X] [TopologicalSpace Y] [NormalSpace Y]
    [Fintype I] [PartialOrder I] {π : Y → X} {τ : Y → Y} {p : ℕ}
    (hπ : Continuous π) (hπclosed : IsClosedMap π)
    (hτ : Continuous τ) (hinv : Involutive τ) (hproj : ∀ y, π (τ y) = π y)
    (P : I → @InvariantPolygon G basis _ A.frequencyMulAction)
    (hproper : letI := A.frequencyMulAction
      ∀ i j, i < j → (P i).polygon.carrier ⊂ (P j).polygon.carrier)
    (label : X → I) (hclosed : ∀ i, IsClosed {x | i ≤ label x})
    (hcompat : letI := A.frequencyMulAction
      ∀ i (z : lattice basis), (z : Plane) ∈ (P i).polygon.carrier.extremePoints ℝ →
        A.frequencyPhase.Compatible z)
    (hcount : letI := A.frequencyMulAction; ∀ i, (P i).orbitCount A.frequencyPhase ≤ p)
    (hlocal : letI := A.frequencyMulAction
      ∀ i (K : Set X), IsClosed K → (∀ x ∈ K, label x = i) →
        ∃ f : C(π ⁻¹' K, EuclideanSpace ℝ (Fin (P i).obstructionBlockSize)),
          (∀ y, ‖f y‖ = 1) ∧ ∀ y : π ⁻¹' K, f ⟨τ y.val, by
            change π (τ y.val) ∈ K
            rw [hproj]
            exact y.property⟩ = -f y) :
    ∃ F : Y → EuclideanSpace ℝ (Fin p), Continuous F ∧
      (∀ y, ‖F y‖ = 1) ∧ ∀ y, F (τ y) = -F y := by
  let := A.frequencyMulAction
  exact EquivariantSphere.exists_odd_unit_map_of_strata hπ hπclosed hτ hinv hproj
    label hclosed (fun i => (P i).orbitCount A.frequencyPhase) (fun i => (P i).obstructionBlockSize)
    (fun i => (P i).obstructionBlockSize_le_orbitCount A.frequencyPhase A.compatible_zero
      A.frequency_smul_zero (hcompat i) A.frequency_smul_neg A.frequencyPhase_neg)
    hcount (fun i j hij => InvariantPolygon.orbitCount_add_block_le_of_ssubset A.frequencyPhase
      (hproper i j hij) (hcompat j) A.frequency_smul_neg A.frequencyPhase_neg) hlocal

end MinMax.FlatTorus
