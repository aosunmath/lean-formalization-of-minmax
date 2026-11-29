import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Data.ZMod.Basic

/-!
# The singular edge cochain of a double cover

Choose a lift of each point of the base. A singular edge lifts from the
chosen point over its first vertex, and the difference at its second
vertex is a value in `ZMod 2`.
-/

namespace MinMax.SingularCoverCocycle

open Convexity Function Set Topology
open scoped BigOperators

abbrev Simplex (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

private theorem convex_barycentricRange (n : ℕ) :
    Convex ℝ (range (fun t : Simplex n => (t.weights : Fin (n + 1) → ℝ))) := by
  rw [StdSimplex.range_toFun_comp_weights]
  intro f hf g hg a b ha hb hab
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq] at hf hg ⊢
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hf.1 i)) (mul_nonneg hb (hg.1 i))
  · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hf.2, hg.2, hab]

private instance (n : ℕ) : ContractibleSpace (Simplex n) := by
  let _ := (convex_barycentricRange n).contractibleSpace
    (range_nonempty (f := fun t : Simplex n => (t.weights : Fin (n + 1) → ℝ)))
  exact (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph.contractibleSpace

private instance (n : ℕ) : LocallyPathConnectedSpace (Simplex n) := by
  let _ := (convex_barycentricRange n).locallyPathConnectedSpace
  exact (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph.symm.locallyPathConnectedSpace

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- A chosen starting lift determines a unique lift of a singular simplex. -/
theorem existsUnique_simplexLift {π : E → X} (hπ : IsCoveringMap π) {n : ℕ}
    (σ : C(Simplex n, X)) (i : Fin (n + 1)) (e : E) (he : π e = σ (.single i)) :
    ∃! f : C(Simplex n, E), f (.single i) = e ∧ π ∘ f = σ :=
  hπ.existsUnique_continuousMap_lifts σ (.single i) e he

private noncomputable def simplexMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    C(Simplex m, Simplex n) :=
  ⟨fun w => w.map f, StdSimplex.continuous_map ℝ f⟩

private theorem simplexMap_comp {l m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (g : Fin (l + 1) → Fin (m + 1)) :
    (simplexMap f).comp (simplexMap g) = simplexMap (f ∘ g) := by
  apply ContinuousMap.ext
  intro w
  exact (w.map_comp g f).symm

/-- The simplicial map carrying the edge vertices to the chosen vertices. -/
noncomputable def simplexEdge {n : ℕ} (i j : Fin (n + 1)) : C(Simplex 1, Simplex n) :=
  simplexMap (Fin.cases i (fun _ => j))

@[simp] theorem simplexEdge_zero {n : ℕ} (i j : Fin (n + 1)) :
    simplexEdge i j (.single 0) = .single i := by
  simp [simplexEdge, simplexMap]

@[simp] theorem simplexEdge_one {n : ℕ} (i j : Fin (n + 1)) :
    simplexEdge i j (.single 1) = .single j := by
  change (StdSimplex.single (R := ℝ) (0 : Fin 1).succ).map
      (Fin.cases i (fun _ => j)) = .single j
  rw [StdSimplex.map_single, Fin.cases_succ]

/-- Face inclusion inserting zero at the omitted barycentric coordinate. -/
noncomputable def simplexFace {n : ℕ} (i : Fin (n + 2)) : C(Simplex n, Simplex (n + 1)) :=
  simplexMap i.succAbove

@[simp] theorem simplexFace_single {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    simplexFace i (.single j) = .single (i.succAbove j) := by simp [simplexFace, simplexMap]

theorem simplexFace_comp_edge {n : ℕ} (i : Fin (n + 2)) (a b : Fin (n + 1)) :
    (simplexFace i).comp (simplexEdge a b) =
      simplexEdge (i.succAbove a) (i.succAbove b) := by
  rw [simplexFace, simplexEdge, simplexEdge, simplexMap_comp]
  congr 1
  funext j
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

theorem simplexFace_succ_comp_zero {n : ℕ} (i : Fin (n + 2)) :
    (simplexFace i.succ).comp (simplexFace (0 : Fin (n + 2))) =
      (simplexFace (0 : Fin (n + 3))).comp (simplexFace i) := by
  simp only [simplexFace, simplexMap_comp]
  congr 1
  funext j
  simp

/-- The mod-two coboundary, evaluated on a singular simplex. -/
noncomputable def coboundary {n : ℕ} (φ : C(Simplex n, X) → ZMod 2)
    (σ : C(Simplex (n + 1), X)) : ZMod 2 :=
  ∑ i : Fin (n + 2), φ (σ.comp (simplexFace i))

variable [AddAction (ZMod 2) E] {π : E → X} (hπ : IsAddQuotientCoveringMap π (ZMod 2))
variable (sectionLift : X → E) (hsection : ∀ x, π (sectionLift x) = x)

private noncomputable def edgeLift (σ : C(Simplex 1, X)) : C(Simplex 1, E) :=
  (existsUnique_simplexLift hπ.isCoveringMap σ 0 (sectionLift (σ (.single 0))) (hsection _)).exists.choose

private theorem edgeLift_spec (σ : C(Simplex 1, X)) :
    edgeLift hπ sectionLift hsection σ (.single 0) = sectionLift (σ (.single 0)) ∧
      π ∘ edgeLift hπ sectionLift hsection σ = σ :=
  (existsUnique_simplexLift hπ.isCoveringMap σ 0 (sectionLift (σ (.single 0))) (hsection _)).exists.choose_spec

/-- The displacement from the chosen lift at the second vertex to the
endpoint of the lifted edge. -/
noncomputable def edgeCochain (σ : C(Simplex 1, X)) : ZMod 2 :=
  (hπ.apply_eq_iff_mem_orbit.mp (show
    π (edgeLift hπ sectionLift hsection σ (.single 1)) = π (sectionLift (σ (.single 1))) by
      rw [hsection]
      exact congrFun (edgeLift_spec hπ sectionLift hsection σ).2 _)).choose

theorem edgeCochain_vadd (σ : C(Simplex 1, X)) :
    edgeCochain hπ sectionLift hsection σ +ᵥ sectionLift (σ (.single 1)) =
      edgeLift hπ sectionLift hsection σ (.single 1) :=
  (hπ.apply_eq_iff_mem_orbit.mp (show
    π (edgeLift hπ sectionLift hsection σ (.single 1)) = π (sectionLift (σ (.single 1))) by
      rw [hsection]
      exact congrFun (edgeLift_spec hπ sectionLift hsection σ).2 _)).choose_spec

private theorem add_self_eq_zero (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul]
  have ht : (2 : ZMod 2) = 0 := by decide
  rw [ht, zero_mul]

/-- Displacement can be computed using any continuous lift of the edge. -/
theorem edgeCochain_eq_of_lift (σ : C(Simplex 1, X)) (f : C(Simplex 1, E))
    (hf : π ∘ f = σ) (a b : ZMod 2)
    (ha : a +ᵥ sectionLift (σ (.single 0)) = f (.single 0))
    (hb : b +ᵥ sectionLift (σ (.single 1)) = f (.single 1)) :
    edgeCochain hπ sectionLift hsection σ = a + b := by
  let F : C(Simplex 1, E) :=
    ⟨fun x => a +ᵥ f x, (hπ.continuous_const_vadd a).comp f.continuous⟩
  have hF₀ : F (.single 0) = sectionLift (σ (.single 0)) := by
    change a +ᵥ f (.single 0) = _
    rw [← ha, ← add_vadd, add_self_eq_zero, zero_vadd]
  have hF : π ∘ F = σ := by
    funext x
    exact (hπ.map_vadd a).trans (congrFun hf x)
  obtain ⟨g, _, hg⟩ :=
    existsUnique_simplexLift hπ.isCoveringMap σ 0 (sectionLift (σ (.single 0))) (hsection _)
  have heq : F = edgeLift hπ sectionLift hsection σ :=
    (hg F ⟨hF₀, hF⟩).trans (hg _ (edgeLift_spec hπ sectionLift hsection σ)).symm
  have he := edgeCochain_vadd hπ sectionLift hsection σ
  rw [← heq] at he
  change edgeCochain hπ sectionLift hsection σ +ᵥ sectionLift (σ (.single 1)) =
    a +ᵥ f (.single 1) at he
  rw [← hb, ← add_vadd] at he
  let _ := hπ.isCancelVAdd
  exact IsCancelVAdd.right_cancel _ _ _ he

/-- Edge displacements add along the edges of any singular simplex.
For a triangle this is the singular cocycle identity. -/
theorem edgeCochain_add {n : ℕ} (σ : C(Simplex n, X)) (i j k : Fin (n + 1)) :
    edgeCochain hπ sectionLift hsection (σ.comp (simplexEdge i j)) +
      edgeCochain hπ sectionLift hsection (σ.comp (simplexEdge j k)) =
        edgeCochain hπ sectionLift hsection (σ.comp (simplexEdge i k)) := by
  obtain ⟨f, ⟨_, hf⟩, _⟩ :=
    existsUnique_simplexLift hπ.isCoveringMap σ i (sectionLift (σ (.single i))) (hsection _)
  have hexists (r : Fin (n + 1)) :
      ∃ a : ZMod 2, a +ᵥ sectionLift (σ (.single r)) = f (.single r) := by
    apply hπ.apply_eq_iff_mem_orbit.mp
    rw [hsection]
    exact congrFun hf _
  choose a ha using hexists
  have hval (r s : Fin (n + 1)) :
      edgeCochain hπ sectionLift hsection (σ.comp (simplexEdge r s)) = a r + a s := by
    refine edgeCochain_eq_of_lift hπ sectionLift hsection _ (f.comp (simplexEdge r s)) ?_
      (a r) (a s) ?_ ?_
    · funext x
      exact congrFun hf _
    · simpa using ha r
    · simpa using ha s
  rw [hval, hval, hval, add_assoc (a i), ← add_assoc (a j), add_self_eq_zero, zero_add]

/-- The Alexander–Whitney power of the one-cochain, evaluated on a
singular simplex. Each factor uses a consecutive pair of vertices. -/
noncomputable def edgePower {n : ℕ} (σ : C(Simplex n, X)) : ZMod 2 :=
  ∏ j : Fin n, edgeCochain hπ sectionLift hsection (σ.comp (simplexEdge j.castSucc j.succ))

private theorem edgePower_succ {n : ℕ} (σ : C(Simplex (n + 1), X)) :
    edgePower hπ sectionLift hsection σ =
      edgeCochain hπ sectionLift hsection (σ.comp (simplexEdge 0 1)) *
        edgePower hπ sectionLift hsection (σ.comp (simplexFace 0)) := by
  rw [edgePower, Fin.prod_univ_succ, edgePower]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [ContinuousMap.comp_assoc, simplexFace_comp_edge]
  simp only [Fin.zero_succAbove, Fin.succ_castSucc]

/-- The mod-two coboundary of the Alexander–Whitney power vanishes. -/
theorem sum_edgePower_faces_eq_zero (n : ℕ) (σ : C(Simplex (n + 1), X)) :
    ∑ i : Fin (n + 2), edgePower hπ sectionLift hsection (σ.comp (simplexFace i)) = 0 := by
  induction n with
  | zero =>
    simp [edgePower]
    decide
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    let c (i j : Fin (n + 3)) := edgeCochain hπ sectionLift hsection (σ.comp (simplexEdge i j))
    let q (i : Fin (n + 2)) := edgePower hπ sectionLift hsection
      ((σ.comp (simplexFace 0)).comp (simplexFace i))
    have htail (i : Fin (n + 2)) :
        edgePower hπ sectionLift hsection ((σ.comp (simplexFace i.succ)).comp (simplexFace 0)) =
          q i := by
      rw [ContinuousMap.comp_assoc, simplexFace_succ_comp_zero]
      rfl
    have h₀ : edgePower hπ sectionLift hsection (σ.comp (simplexFace 0)) = c 1 2 * q 0 := by
      rw [edgePower_succ, ContinuousMap.comp_assoc σ (simplexFace 0) (simplexEdge 0 1),
        simplexFace_comp_edge, Fin.zero_succAbove, Fin.zero_succAbove]
      rfl
    have h₁ : edgePower hπ sectionLift hsection
        (σ.comp (simplexFace (0 : Fin (n + 2)).succ)) = c 0 2 * q 0 := by
      rw [edgePower_succ, htail, ContinuousMap.comp_assoc σ (simplexFace _) (simplexEdge 0 1),
        simplexFace_comp_edge]
      rfl
    have hrest (i : Fin (n + 1)) : edgePower hπ sectionLift hsection
        (σ.comp (simplexFace i.succ.succ)) = c 0 1 * q i.succ := by
      rw [edgePower_succ, htail, ContinuousMap.comp_assoc σ (simplexFace _) (simplexEdge 0 1),
        simplexFace_comp_edge, Fin.succ_succAbove_zero]
      change c 0 (i.succ.succ.succAbove (0 : Fin (n + 1)).succ) * q i.succ = _
      rw [Fin.succ_succAbove_succ, Fin.succ_succAbove_zero]
      rfl
    have htriangle : c 1 2 + c 0 2 = c 0 1 := by
      have h := edgeCochain_add hπ sectionLift hsection σ 0 1 2
      change c 0 1 + c 1 2 = c 0 2 at h
      rw [← h, add_comm (c 0 1), ← add_assoc, add_self_eq_zero, zero_add]
    rw [h₀, h₁]
    simp_rw [hrest]
    rw [← add_assoc, ← add_mul, htriangle, ← Finset.mul_sum, ← mul_add, ← Fin.sum_univ_succ]
    exact mul_eq_zero_of_right _ (ih (σ.comp (simplexFace 0)))

end MinMax.SingularCoverCocycle
