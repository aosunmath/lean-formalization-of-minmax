import MinMax.VolumeSpectrum.FiniteEndpointMatchingDual
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Finite matching after collapsing a subset

The pseudodistance in this file identifies a prescribed subset while retaining
the original distance away from it.  Finite matching duality then produces a
calibrating potential which vanishes on the collapsed subset.
-/

namespace MinMax

open Metric Set

universe u

/-- The distance obtained by allowing travel either directly or through a
collapsed subset. -/
noncomputable def mirrorCollapsedDist {X : Type u} [PseudoMetricSpace X]
    (M : Set X) (x y : X) : ℝ :=
  min (dist x y) (infDist x M + infDist y M)

theorem mirrorCollapsedDist_le_dist {X : Type u} [PseudoMetricSpace X]
    (M : Set X) (x y : X) : mirrorCollapsedDist M x y ≤ dist x y :=
  min_le_left _ _

theorem mirrorCollapsedDist_eq_zero_of_mem {X : Type u} [PseudoMetricSpace X]
    {M : Set X} {x y : X} (hx : x ∈ M) (hy : y ∈ M) :
    mirrorCollapsedDist M x y = 0 := by
  simp [mirrorCollapsedDist, infDist_zero_of_mem hx, infDist_zero_of_mem hy]

private theorem mirrorCollapsedDist_triangle {X : Type u} [PseudoMetricSpace X]
    (M : Set X) (x y z : X) :
    mirrorCollapsedDist M x z ≤
      mirrorCollapsedDist M x y + mirrorCollapsedDist M y z := by
  by_cases hxy : dist x y ≤ infDist x M + infDist y M
  · by_cases hyz : dist y z ≤ infDist y M + infDist z M
    · simp only [mirrorCollapsedDist, min_eq_left hxy, min_eq_left hyz]
      exact (min_le_left _ _).trans (dist_triangle x y z)
    · simp only [mirrorCollapsedDist, min_eq_left hxy,
        min_eq_right (le_of_not_ge hyz)]
      have hx := infDist_le_infDist_add_dist (x := x) (y := y) (s := M)
      exact (min_le_right _ _).trans (by linarith)
  · by_cases hyz : dist y z ≤ infDist y M + infDist z M
    · simp only [mirrorCollapsedDist, min_eq_right (le_of_not_ge hxy),
        min_eq_left hyz]
      have hz := infDist_le_infDist_add_dist (x := z) (y := y) (s := M)
      rw [dist_comm z y] at hz
      exact (min_le_right _ _).trans (by linarith)
    · simp only [mirrorCollapsedDist, min_eq_right (le_of_not_ge hxy),
        min_eq_right (le_of_not_ge hyz)]
      exact (min_le_right _ _).trans (by
        linarith only [infDist_nonneg (x := y) (s := M)])

/-- A type copy on which the mirror-collapsed pseudometric is installed. -/
def MirrorCollapsed (X : Type u) (_M : Set X) := X

namespace MirrorCollapsed

/-- Regard a point as a point in the mirror-collapsed copy. -/
def mk {X : Type u} {M : Set X} (x : X) : MirrorCollapsed X M := x

/-- Forget the mirror-collapsed copy. -/
def val {X : Type u} {M : Set X} (x : MirrorCollapsed X M) : X := x

@[simp] theorem val_mk {X : Type u} {M : Set X} (x : X) :
    val (M := M) (mk (M := M) x) = x := rfl

@[simp] theorem mk_val {X : Type u} {M : Set X} (x : MirrorCollapsed X M) :
    mk (M := M) (val x) = x := rfl

/-- The pseudometric structure which collapses `M` to diameter zero. -/
@[instance_reducible]
noncomputable def pseudoMetricSpace {X : Type u} [PseudoMetricSpace X] (M : Set X) :
    PseudoMetricSpace (MirrorCollapsed X M) where
  dist x y := mirrorCollapsedDist M (val x) (val y)
  dist_self x := by
    rw [mirrorCollapsedDist, dist_self, min_eq_left]
    exact add_nonneg infDist_nonneg infDist_nonneg
  dist_comm x y := by simp only [mirrorCollapsedDist, dist_comm (val x) (val y), add_comm]
  dist_triangle x y z := mirrorCollapsedDist_triangle M (val x) (val y) (val z)

theorem dist_eq {X : Type u} [PseudoMetricSpace X] (M : Set X)
    (x y : MirrorCollapsed X M) :
    letI := pseudoMetricSpace M
    dist x y = mirrorCollapsedDist M (val x) (val y) := rfl

end MirrorCollapsed

/-- A minimum matching for the collapsed pseudometric is calibrated by an
ordinary one-Lipschitz function which vanishes on the collapsed subset. -/
theorem exists_perm_mirrorZero_lipschitzWith_one_sum_mirrorCollapsedDist_eq_sum_sub
    {X : Type u} [PseudoMetricSpace X] {M : Set X} (hM : M.Nonempty)
    {n : ℕ} (p q : Fin n → X) :
    ∃ (σ : Equiv.Perm (Fin n)) (f : X → ℝ),
      LipschitzWith 1 f ∧ (∀ x ∈ M, f x = 0) ∧
      (∑ i, mirrorCollapsedDist M (p i) (q (σ i))) =
        ∑ i, (f (q i) - f (p i)) := by
  let _ : PseudoMetricSpace (MirrorCollapsed X M) := MirrorCollapsed.pseudoMetricSpace M
  obtain ⟨σ, g, hg, hcal⟩ :=
    exists_perm_lipschitzWith_one_sum_dist_eq_sum_sub
      (fun i => MirrorCollapsed.mk (M := M) (p i))
      (fun i => MirrorCollapsed.mk (M := M) (q i))
  obtain ⟨m, hm⟩ := hM
  let f : X → ℝ := fun x =>
    g (MirrorCollapsed.mk (M := M) x) - g (MirrorCollapsed.mk (M := M) m)
  have hf : LipschitzWith 1 f := LipschitzWith.of_le_add fun x y => by
    have hxy := hg.le_add_mul
      (MirrorCollapsed.mk (M := M) x) (MirrorCollapsed.mk (M := M) y)
    change g (MirrorCollapsed.mk (M := M) x) ≤
      g (MirrorCollapsed.mk (M := M) y) +
        1 * mirrorCollapsedDist M x y at hxy
    dsimp only [f]
    have hcollapse := mirrorCollapsedDist_le_dist M x y
    linarith
  have hfM : ∀ x ∈ M, f x = 0 := by
    intro x hx
    have hxm : mirrorCollapsedDist M x m = 0 :=
      mirrorCollapsedDist_eq_zero_of_mem hx hm
    have hmx : mirrorCollapsedDist M m x = 0 :=
      mirrorCollapsedDist_eq_zero_of_mem hm hx
    have hle := hg.le_add_mul
      (MirrorCollapsed.mk (M := M) x) (MirrorCollapsed.mk (M := M) m)
    have hge := hg.le_add_mul
      (MirrorCollapsed.mk (M := M) m) (MirrorCollapsed.mk (M := M) x)
    change g (MirrorCollapsed.mk (M := M) x) ≤
      g (MirrorCollapsed.mk (M := M) m) + 1 * mirrorCollapsedDist M x m at hle
    change g (MirrorCollapsed.mk (M := M) m) ≤
      g (MirrorCollapsed.mk (M := M) x) + 1 * mirrorCollapsedDist M m x at hge
    dsimp only [f]
    rw [hxm] at hle
    rw [hmx] at hge
    linarith
  refine ⟨σ, f, hf, hfM, ?_⟩
  change (∑ i, mirrorCollapsedDist M (p i) (q (σ i))) =
    ∑ i, (g (MirrorCollapsed.mk (M := M) (q i)) -
      g (MirrorCollapsed.mk (M := M) m) -
      (g (MirrorCollapsed.mk (M := M) (p i)) -
        g (MirrorCollapsed.mk (M := M) m)))
  change (∑ i, mirrorCollapsedDist M (p i) (q (σ i))) =
    ∑ i, (g (MirrorCollapsed.mk (M := M) (q i)) -
      g (MirrorCollapsed.mk (M := M) (p i))) at hcal
  rw [hcal]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-! ## Pairing an arbitrary finite signed chain -/

/-- The degree of a finite integer atomic chain is the sum of its coefficients. -/
noncomputable def finiteAtomicDegree {X : Type*} : (X →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

@[simp] theorem finiteAtomicDegree_single {X : Type*} (x : X) (k : ℤ) :
    finiteAtomicDegree (Finsupp.single x k) = k := by
  simp [finiteAtomicDegree]

private noncomputable def signedAtomList {X : Type*} (L : List X) : X →₀ ℤ :=
  (L.map fun x => Finsupp.single x (1 : ℤ)).sum

private theorem signedAtomList_append {X : Type*} (P Q : List X) :
    signedAtomList (P ++ Q) = signedAtomList P + signedAtomList Q := by
  simp [signedAtomList]

private theorem signedAtomList_replicate {X : Type*} (x : X) (n : ℕ) :
    signedAtomList (List.replicate n x) = Finsupp.single x (n : ℤ) := by
  induction n with
  | zero => simp [signedAtomList]
  | succ n ih =>
    rw [List.replicate_succ]
    change Finsupp.single x 1 + signedAtomList (List.replicate n x) = _
    rw [ih, ← Finsupp.single_add, Nat.cast_succ, add_comm 1]

private theorem exists_signedAtomLists {X : Type*} (d : X →₀ ℤ) :
    ∃ P Q : List X, d = signedAtomList Q - signedAtomList P := by
  classical
  induction d using Finsupp.induction with
  | zero => exact ⟨[], [], by simp [signedAtomList]⟩
  | single_add x a d _ _ ih =>
    obtain ⟨P, Q, hd⟩ := ih
    by_cases ha : 0 ≤ a
    · refine ⟨P, List.replicate a.toNat x ++ Q, ?_⟩
      rw [signedAtomList_append, signedAtomList_replicate, Int.toNat_of_nonneg ha, hd]
      abel
    · refine ⟨List.replicate (-a).toNat x ++ P, Q, ?_⟩
      rw [signedAtomList_append, signedAtomList_replicate,
        Int.toNat_of_nonneg (by omega), Finsupp.single_neg, hd]
      abel

private theorem finiteAtomicDegree_signedAtomList {X : Type*} (L : List X) :
    finiteAtomicDegree (signedAtomList L) = (L.length : ℤ) := by
  induction L with
  | nil => simp [signedAtomList]
  | cons x L ih =>
    change finiteAtomicDegree (Finsupp.single x 1 + signedAtomList L) = _
    rw [map_add, finiteAtomicDegree_single, ih, List.length_cons, Nat.cast_succ, add_comm 1]

private theorem signedAtomList_eq_sum {X : Type*} (L : List X) :
    signedAtomList L = ∑ i : Fin L.length, Finsupp.single (L.get i) 1 := by
  rw [← List.sum_ofFn]
  change (L.map (fun x => Finsupp.single x (1 : ℤ))).sum =
    (List.ofFn ((fun x => Finsupp.single x (1 : ℤ)) ∘ L.get)).sum
  rw [← List.map_ofFn, List.ofFn_get]

/-- Every finite integer atomic chain of degree zero is a sum of equally many
positive and negative unit atoms.  Repetitions record multiplicity. -/
theorem exists_pairedAtoms_of_degree_zero {X : Type*} (d : X →₀ ℤ)
    (hd : finiteAtomicDegree d = 0) :
    ∃ (n : ℕ) (p q : Fin n → X),
      d = ∑ i, (Finsupp.single (q i) 1 - Finsupp.single (p i) 1) := by
  obtain ⟨P, Q, he⟩ := exists_signedAtomLists d
  have hLen : P.length = Q.length := by
    rw [he, map_sub, finiteAtomicDegree_signedAtomList,
      finiteAtomicDegree_signedAtomList, sub_eq_zero] at hd
    exact_mod_cast hd.symm
  let e : Fin P.length ≃ Fin Q.length := finCongr hLen
  refine ⟨P.length, P.get, Q.get ∘ e, ?_⟩
  rw [he, Finset.sum_sub_distrib, signedAtomList_eq_sum, signedAtomList_eq_sum]
  congr 1
  exact (Fintype.sum_equiv e (fun i => Finsupp.single (Q.get (e i)) 1)
    (fun j => Finsupp.single (Q.get j) 1) (fun _ => rfl)).symm

end MinMax
