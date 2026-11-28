import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Centrally symmetric lattice polygons

The lattice is the integer span of a real basis of the Euclidean plane. A
polygon is the convex hull of a nonempty finite set of lattice generators.
Segments and the singleton at the origin are allowed.
-/

namespace MinMax.FlatTorus

open Set
open scoped Pointwise

/-- The Euclidean plane used for the lattice and its convex hulls. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A basis presentation of a full-rank lattice in the plane. -/
abbrev LatticeBasis := Module.Basis (Fin 2) ℝ Plane

/-- The integer span of a planar lattice basis. -/
def lattice (basis : LatticeBasis) : Submodule ℤ Plane :=
  Submodule.span ℤ (Set.range basis)

/-- A bounded subset of the plane contains only finitely many lattice points. -/
theorem finite_lattice_inter (basis : LatticeBasis) {s : Set Plane}
    (hs : Bornology.IsBounded s) : {z : lattice basis | (z : Plane) ∈ s}.Finite := by
  have h := ZSpan.setFinite_inter basis hs
  exact (h.preimage Subtype.val_injective.injOn).subset
    (fun z hz => ⟨hz, z.property⟩)

/-- A nonempty, centrally symmetric convex lattice polygon centered at zero.
The chosen generators may include redundant points. -/
structure LatticePolygon (basis : LatticeBasis) where
  generators : Finset (lattice basis)
  nonempty_generators : generators.Nonempty
  neg_mem_generators {z} : z ∈ generators → -z ∈ generators

namespace LatticePolygon

variable {basis : LatticeBasis} (P : LatticePolygon basis)

/-- The degenerate polygon with endpoints at the lattice points `z` and `-z`. -/
noncomputable def ofSegment (z : lattice basis) : LatticePolygon basis := by
  classical
  exact
    { generators := {z, -z}
      nonempty_generators := ⟨z, by simp⟩
      neg_mem_generators := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg _) }

/-- The convex hull of the generators in the Euclidean plane. -/
def carrier : Set Plane :=
  convexHull ℝ (Subtype.val '' (P.generators : Set (lattice basis)))

theorem convex_carrier : Convex ℝ P.carrier :=
  convex_convexHull ℝ _

theorem isCompact_carrier : IsCompact P.carrier :=
  ((Finset.finite_toSet P.generators).image Subtype.val).isCompact_convexHull ℝ

/-- Each vertex is a lattice generator, even when the generating set is redundant. -/
theorem exists_generator_of_mem_extremePoints {x : Plane} (hx : x ∈ P.carrier.extremePoints ℝ) :
    ∃ z ∈ P.generators, (z : Plane) = x := by
  change x ∈ Subtype.val '' (P.generators : Set (lattice basis))
  exact extremePoints_convexHull_subset hx

theorem convexHull_extremePoints_carrier : convexHull ℝ (P.carrier.extremePoints ℝ) = P.carrier := by
  have hfinite : (P.carrier.extremePoints ℝ).Finite :=
    ((Finset.finite_toSet P.generators).image Subtype.val).subset extremePoints_convexHull_subset
  simpa only [(hfinite.isCompact_convexHull ℝ).isClosed.closure_eq] using
    closure_convexHull_extremePoints P.isCompact_carrier P.convex_carrier

/-- Strict containment of centered lattice polygons omits a vertex of the larger polygon. -/
theorem exists_vertex_outside (Q : LatticePolygon basis) (h : Q.carrier ⊂ P.carrier) :
    ∃ z : lattice basis, (z : Plane) ∈ P.carrier.extremePoints ℝ ∧ (z : Plane) ∉ Q.carrier := by
  classical
  by_contra! hno
  apply h.not_ge
  rw [← P.convexHull_extremePoints_carrier]
  apply convexHull_min ?_ Q.convex_carrier
  intro x hx
  obtain ⟨z, _, rfl⟩ := P.exists_generator_of_mem_extremePoints hx
  exact hno z hx

theorem mem_carrier_of_mem_generators {z : lattice basis} (hz : z ∈ P.generators) :
    (z : Plane) ∈ P.carrier :=
  subset_convexHull ℝ _ ⟨z, hz, rfl⟩

theorem neg_mem_carrier {x : Plane} (hx : x ∈ P.carrier) : -x ∈ P.carrier := by
  let vertices : Set Plane := Subtype.val '' (P.generators : Set (lattice basis))
  have hsym : -vertices ⊆ vertices := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := (show -y ∈ vertices from hy)
    exact ⟨-z, P.neg_mem_generators hz, by simp [hzy]⟩
  have hneg : -P.carrier ⊆ P.carrier := by
    change -(convexHull ℝ vertices) ⊆ convexHull ℝ vertices
    rw [← convexHull_neg]
    exact convexHull_mono hsym
  exact hneg (by simpa using hx)

theorem zero_mem_carrier : (0 : Plane) ∈ P.carrier := by
  obtain ⟨z, hz⟩ := P.nonempty_generators
  have h := P.mem_carrier_of_mem_generators hz
  have hmid := P.convex_carrier h (P.neg_mem_carrier h)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simpa using hmid

/-- All lattice points of the polygon, including points on its boundary. -/
def latticePoints : Set (lattice basis) :=
  {z | (z : Plane) ∈ P.carrier}

theorem finite_latticePoints : P.latticePoints.Finite :=
  finite_lattice_inter basis P.isCompact_carrier.isBounded

noncomputable instance : Fintype P.latticePoints :=
  P.finite_latticePoints.fintype

/-- Cardinality of the full lattice intersection, including the origin. -/
noncomputable def latticePointCount : ℕ :=
  Fintype.card P.latticePoints

/-- The distinct nonzero realized classes and the origin all contribute to the polygon count. -/
theorem card_add_one_le_latticePointCount (S : Finset (lattice basis)) (hzero : 0 ∉ S)
    (hmem : ∀ z ∈ S, z ∈ P.latticePoints) : S.card + 1 ≤ P.latticePointCount := by
  classical
  let includePoint (z : (insert 0 S : Finset (lattice basis))) : P.latticePoints :=
    ⟨z.val, (Finset.mem_insert.mp z.property).elim
      (fun hz => hz.symm ▸ P.zero_mem_carrier) (hmem z.val)⟩
  have h := Fintype.card_le_of_injective includePoint (fun a b he =>
    Subtype.ext (congrArg (fun z : P.latticePoints => z.val) he))
  simpa only [Fintype.card_coe, Finset.card_insert_of_notMem hzero, latticePointCount] using h

private theorem lattice_eq_zero_of_neg_eq_self {z : lattice basis} (h : -z = z) : z = 0 := by
  have he : -(z : Plane) = (z : Plane) := congrArg (fun w : lattice basis => (w : Plane)) h
  have htwo : (2 : ℝ) • (z : Plane) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp he
  exact Subtype.ext ((smul_eq_zero.mp htwo).resolve_left two_ne_zero)

/-- A finite set of nonzero lattice classes stable under negation has even cardinality. -/
theorem card_eq_two_mul_of_neg_mem (S : Finset (lattice basis)) (hzero : 0 ∉ S)
    (hneg : ∀ z ∈ S, -z ∈ S) : ∃ k : ℕ, S.card = 2 * k := by
  let flip : Function.End S := fun z => ⟨-z.val, hneg z.val z.property⟩
  have hinv : flip ^ (2 ^ 1 : ℕ) = 1 := by
    funext z
    exact Subtype.ext (neg_neg z.val)
  let : IsEmpty flip.fixedPoints := ⟨fun ⟨z, hz⟩ => by
    have hval : z.val = 0 := lattice_eq_zero_of_neg_eq_self (congrArg (fun y : S => y.val) hz)
    exact hzero (hval ▸ z.property)⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard := Equiv.Perm.card_fixedPoints_modEq hinv
  have hfixed : Fintype.card flip.fixedPoints = 0 := Fintype.card_eq_zero
  rw [hfixed, Fintype.card_coe] at hcard
  change S.card % 2 = 0 % 2 at hcard
  exact ⟨S.card / 2, by omega⟩

/-- The antipodal involution on the lattice points only fixes the origin. -/
theorem latticePointCount_odd : Odd P.latticePointCount := by
  classical
  let origin : P.latticePoints := ⟨0, P.zero_mem_carrier⟩
  let antipode : Function.End P.latticePoints :=
    fun z => ⟨-z.val, P.neg_mem_carrier z.property⟩
  have involutive : antipode ^ (2 ^ 1 : ℕ) = 1 := by
    funext z
    apply Subtype.ext
    change - -z.val = z.val
    exact neg_neg _
  have fixed : antipode.fixedPoints = {origin} := by
    ext z
    change antipode z = z ↔ z = origin
    constructor
    · intro hz
      exact Subtype.ext (lattice_eq_zero_of_neg_eq_self (congrArg (fun y : P.latticePoints => y.val) hz))
    · rintro rfl
      apply Subtype.ext
      exact neg_zero
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard := Equiv.Perm.card_fixedPoints_modEq involutive
  have hone : Fintype.card antipode.fixedPoints = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨origin, by rw [fixed]; exact Set.mem_singleton _⟩, ?_⟩
    rintro ⟨z, hz⟩
    apply Subtype.ext
    rwa [fixed, Set.mem_singleton_iff] at hz
  rw [hone] at hcard
  exact Nat.odd_iff.mpr hcard

/-- The count thresholds for indices `2k+1` and `2k+2` are equivalent. -/
theorem paired_threshold (k : ℕ) :
    2 * k + 2 ≤ P.latticePointCount ↔ 2 * k + 3 ≤ P.latticePointCount := by
  obtain ⟨n, hn⟩ := P.latticePointCount_odd
  omega

/-- Long enough lattice segments meet every finite point-count threshold. -/
theorem exists_count_ge (basis : LatticeBasis) (p : ℕ) :
    ∃ P : LatticePolygon basis, p + 1 ≤ P.latticePointCount := by
  classical
  let v : lattice basis := ⟨basis 0, Submodule.subset_span (Set.mem_range_self 0)⟩
  let Q := ofSegment (p • v)
  suffices h : Fintype.card (Fin (p + 1)) ≤ Fintype.card Q.latticePoints by
    exact ⟨Q, by simpa [latticePointCount] using h⟩
  have hm (i : Fin (p + 1)) : ((i.val • v : lattice basis) : Plane) ∈ Q.carrier := by
    by_cases hp : p = 0
    · have hi : i.val = 0 := by omega
      simpa [hi] using Q.zero_mem_carrier
    have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
    have hi : (i.val : ℝ) ≤ p := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hv : ((p • v : lattice basis) : Plane) ∈ Q.carrier :=
      Q.mem_carrier_of_mem_generators (by simp [Q, ofSegment])
    let t : ℝ := i.val / (p : ℝ)
    have ht₀ : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hp'.le
    have ht₁ : t ≤ 1 := (div_le_one hp').mpr hi
    have h := Q.convex_carrier Q.zero_mem_carrier hv (a := 1 - t) (b := t)
      (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)
    change i.val • (v : Plane) ∈ Q.carrier
    have hscale : t * (p : ℝ) = i.val := div_mul_cancel₀ _ hp'.ne'
    have hcoe : ((p • v : lattice basis) : Plane) = p • (v : Plane) :=
      map_nsmul (lattice basis).subtype p v
    simpa only [smul_zero, zero_add, hcoe, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, hscale] using h
  refine Fintype.card_le_of_injective (fun i => ⟨i.val • v, hm i⟩) ?_
  intro i j hij
  apply Fin.ext
  have h := congrArg (fun z : Q.latticePoints => basis.repr (z.val : Plane) 0) hij
  have hcast : (i.val : ℝ) = j.val := by
    simpa [v, map_nsmul] using h
  exact_mod_cast hcast

end LatticePolygon
end MinMax.FlatTorus
