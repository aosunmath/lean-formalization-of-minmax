import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Chains of ordered simplex vertices

An ordered vertex tuple specifies an affine simplex when the vertices
lie in a convex space. The finite mod-two chains of such tuples have
face and cone operators, used to construct barycentric subdivision.
-/

namespace MinMax.SimplexChains

open Function

abbrev Chain (V : Type*) (n : ℕ) := (Fin (n + 1) → V) →₀ ZMod 2

variable {V W : Type*} {n : ℕ}

/-- The chain of a single ordered simplex. -/
noncomputable def generator (v : Fin (n + 1) → V) : Chain V n := Finsupp.single v 1

theorem linearMap_ext_on_generators {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    {f g : Chain V n →ₗ[ZMod 2] M} (h : ∀ v, f (generator v) = g (generator v)) : f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have he : Finsupp.single v a = a • generator v := by
    rw [generator, Finsupp.smul_single', mul_one]
  rw [he, map_smul, map_smul, h]

@[simp] theorem add_self_chain (c : Chain V n) : c + c = 0 := by
  ext v
  change c v + c v = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- A simplex in the support of a linear combination comes from a term
indexed by the support of its coefficients. -/
theorem exists_mem_support_of_linearCombination {α β : Type*} (f : α → β →₀ ZMod 2)
    (c : α →₀ ZMod 2) {b : β}
    (hb : b ∈ (Finsupp.linearCombination (ZMod 2) f c).support) :
    ∃ a ∈ c.support, b ∈ (f a).support := by
  classical
  rw [Finsupp.linearCombination_apply] at hb
  obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hb)
  exact ⟨a, ha, Finsupp.support_smul hba⟩

/-- Membership in the support of a sum requires membership in some summand. -/
theorem exists_mem_support_of_sum {α β : Type*} (s : Finset α) (f : α → β →₀ ZMod 2)
    {b : β} (hb : b ∈ (∑ a ∈ s, f a).support) : ∃ a ∈ s, b ∈ (f a).support := by
  classical
  exact Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)

/-- The mod-two boundary deletes each vertex in turn. -/
noncomputable def boundary (n : ℕ) : Chain V (n + 1) →ₗ[ZMod 2] Chain V n :=
  Finsupp.linearCombination (ZMod 2) fun v => ∑ i : Fin (n + 2), generator (v ∘ i.succAbove)

@[simp] theorem boundary_generator (v : Fin (n + 2) → V) :
    boundary n (generator v) = ∑ i : Fin (n + 2), generator (v ∘ i.succAbove) := by
  simp only [boundary, generator, Finsupp.linearCombination_single, one_smul]

/-- Applying the boundary twice cancels the two orders of deleting a pair of vertices. -/
theorem boundary_comp_boundary (n : ℕ) :
    (boundary (V := V) n).comp (boundary (n + 1)) = 0 := by
  apply linearMap_ext_on_generators
  intro v
  simp only [LinearMap.comp_apply, boundary_generator, map_sum, LinearMap.zero_apply]
  let swap (p : Fin (n + 3) × Fin (n + 2)) : Fin (n + 3) × Fin (n + 2) :=
    (p.1.succAbove p.2, p.2.predAbove p.1)
  let term (p : Fin (n + 3) × Fin (n + 2)) := generator ((v ∘ p.1.succAbove) ∘ p.2.succAbove)
  change (∑ i : Fin (n + 3), ∑ j : Fin (n + 2), term (i, j)) = 0
  rw [← Fintype.sum_prod_type term]
  refine Finset.sum_ninvolution swap (fun p => ?_) (fun p _ => ?_) (fun p => Finset.mem_univ _) (fun p => ?_)
  · have he : term (swap p) = term p := by
      apply congrArg generator
      funext j
      exact congrArg v (Fin.succAbove_succAbove_succAbove_predAbove p.1 p.2 j)
    rw [he, add_self_chain]
  · exact fun h => Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst h)
  · exact Prod.ext (Fin.succAbove_succAbove_predAbove p.1 p.2)
      (Fin.predAbove_predAbove_succAbove p.1 p.2)

/-- The cone on a chain prepends its common apex. -/
noncomputable def cone (a : V) (n : ℕ) : Chain V n →ₗ[ZMod 2] Chain V (n + 1) :=
  Finsupp.linearCombination (ZMod 2) fun v => generator (Fin.cons a v)

@[simp] theorem cone_generator (a : V) (v : Fin (n + 1) → V) :
    cone a n (generator v) = generator (Fin.cons a v) := by
  simp only [cone, generator, Finsupp.linearCombination_single, one_smul]

private theorem cone_firstFace (a : V) (v : Fin (n + 1) → V) :
    Fin.cons a v ∘ (0 : Fin (n + 2)).succAbove = v := by
  funext j
  simp only [comp_apply, Fin.zero_succAbove, Fin.cons_succ]

private theorem cone_otherFace (a : V) (v : Fin (n + 2) → V) (i : Fin (n + 2)) :
    Fin.cons a v ∘ i.succ.succAbove = Fin.cons a (v ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [comp_apply, Fin.succ_succAbove_zero, Fin.cons_zero]
  · simp only [comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]

/-- The boundary of a positive-dimensional cone is the chain plus the cone on its boundary. -/
theorem boundary_comp_cone (a : V) (n : ℕ) :
    (boundary (n + 1)).comp (cone a (n + 1)) =
      LinearMap.id + (cone a n).comp (boundary n) := by
  apply linearMap_ext_on_generators
  intro v
  simp only [LinearMap.comp_apply, cone_generator, boundary_generator, LinearMap.add_apply,
    LinearMap.id_apply, map_sum]
  rw [Fin.sum_univ_succ, cone_firstFace]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [cone_otherFace]

/-- The augmentation sends every vertex to one. -/
noncomputable def augmentation : Chain V 0 →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun _ => 1

@[simp] theorem augmentation_generator (v : Fin 1 → V) : augmentation (generator v) = 1 := by
  simp only [augmentation, generator, Finsupp.linearCombination_single, one_smul]

theorem augmentation_comp_boundary : (augmentation (V := V)).comp (boundary 0) = 0 := by
  apply linearMap_ext_on_generators
  intro v
  simp only [LinearMap.comp_apply, boundary_generator, map_sum, augmentation_generator, LinearMap.zero_apply]
  decide

/-- In degree zero, coning adds the vertex at the apex with the augmentation coefficient. -/
theorem boundary_cone_zero (a : V) (c : Chain V 0) :
    boundary 0 (cone a 0 c) = c + augmentation c • generator (fun _ => a) := by
  have he : (boundary 0).comp (cone a 0) =
      LinearMap.id + (LinearMap.id.smulRight (generator (fun _ => a))).comp augmentation := by
    apply linearMap_ext_on_generators
    intro v
    simp only [LinearMap.comp_apply, cone_generator, boundary_generator, LinearMap.add_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, augmentation_generator, one_smul]
    change (∑ i : Fin 2, generator (Fin.cons a v ∘ i.succAbove)) = _
    rw [Fin.sum_univ_two, cone_firstFace]
    congr 1
    apply congrArg generator
    funext j
    fin_cases j; rfl
  exact LinearMap.congr_fun he c

/-- Map each vertex by a function. -/
noncomputable def mapVertices (f : V → W) (n : ℕ) : Chain V n →ₗ[ZMod 2] Chain W n :=
  Finsupp.linearCombination (ZMod 2) fun v => generator (f ∘ v)

@[simp] theorem mapVertices_generator (f : V → W) (v : Fin (n + 1) → V) :
    mapVertices f n (generator v) = generator (f ∘ v) := by
  simp only [mapVertices, generator, Finsupp.linearCombination_single, one_smul]

theorem boundary_mapVertices (f : V → W) (c : Chain V (n + 1)) :
    boundary n (mapVertices f (n + 1) c) = mapVertices f n (boundary n c) := by
  have he : (boundary n).comp (mapVertices f (n + 1)) = (mapVertices f n).comp (boundary n) := by
    apply linearMap_ext_on_generators
    intro v
    simp only [LinearMap.comp_apply, mapVertices_generator, boundary_generator, map_sum, comp_assoc]
  exact LinearMap.congr_fun he c

theorem mapVertices_cone (f : V → W) (a : V) (c : Chain V n) :
    mapVertices f (n + 1) (cone a n c) = cone (f a) n (mapVertices f n c) := by
  have he : (mapVertices f (n + 1)).comp (cone a n) = (cone (f a) n).comp (mapVertices f n) := by
    apply linearMap_ext_on_generators
    intro v
    simp only [LinearMap.comp_apply, cone_generator, mapVertices_generator]
    apply congrArg generator
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  exact LinearMap.congr_fun he c

end MinMax.SimplexChains
