import MinMax.VolumeSpectrum.IntervalPathGluing
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform path approximations on intervals and graphs

Local paths with a uniform error estimate paste along a fine interval
mesh. For a graph presented by endpoint identifications, the endpoints
can be fixed before descending the edge maps.
-/

namespace MinMax

open Metric Set Topology
open scoped unitInterval

/-- A uniform supply of paths between nearby parameter values gives an
endpoint-preserving continuous approximation on the interval. -/
theorem exists_continuous_interval_approximation_of_local_paths
    {Y Z : Type*} [TopologicalSpace Y] [PseudoMetricSpace Z]
    (f : I → Y) (π : Y → Z) (b : C(I, Z)) (P : Y → Prop)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hLocal : ∀ s t : I, dist s t < η →
      ∃ γ : Path (f s) (f t), ∀ r, dist (π (γ r)) (b s) ≤ τ / 2 ∧ P (γ r)) :
    ∃ a : C(I, Y), a 0 = f 0 ∧ a 1 = f 1 ∧ ∀ t, dist (π (a t)) (b t) ≤ τ ∧ P (a t) := by
  classical
  have hb : UniformContinuous (fun t : I => b t) := CompactSpace.uniformContinuous_of_continuous b.continuous
  obtain ⟨δ, hδ, hCont⟩ := Metric.uniformContinuous_iff.mp hb (τ / 2) (half_pos hτ)
  let d := min δ η
  have hd : 0 < d := lt_min hδ hη
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1 / d))
  have hNpos : 0 < N := by
    have h : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hN)
    exact_mod_cast h
  have hReal : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hStep : 1 / (N : ℝ) < d := by
    have h := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hN)
    exact (div_lt_iff₀ hReal).mpr (by rwa [mul_comm])
  let s (k : ℕ) : I := projIcc 0 1 zero_le_one ((k : ℝ) / N)
  have hs (k : ℕ) (hk : k ≤ N) : (s k : ℝ) = (k : ℝ) / N := by
    have hMem : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hReal.le, (div_le_one hReal).mpr (by exact_mod_cast hk)⟩
    exact congrArg Subtype.val (projIcc_of_mem (h := zero_le_one) hMem)
  have hs₀ : s 0 = 0 := by apply Subtype.ext; rw [hs 0 (Nat.zero_le _)]; simp
  have hs₁ : s N = 1 := by apply Subtype.ext; rw [hs N le_rfl, div_self hReal.ne']; rfl
  let a (k : ℕ) := f (s k)
  have hEdges (k : Fin N) : ∃ γ : Path (a k.val) (a (k.val + 1)),
      ∀ t, dist (π (γ t)) (b (s k.val)) ≤ τ / 2 ∧ P (γ t) := by
    have hk : k.val + 1 ≤ N := k.isLt
    have hDist : dist (s k.val) (s (k.val + 1)) = 1 / (N : ℝ) := by
      rw [dist_comm]
      change |(s (k.val + 1) : ℝ) - (s k.val : ℝ)| = _
      rw [hs _ hk, hs _ k.isLt.le, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
        abs_of_nonneg (one_div_nonneg.mpr hReal.le)]
    exact hLocal _ _ ((hDist.trans_lt hStep).trans_le (min_le_right _ _))
  choose γ hγ using hEdges
  obtain ⟨A, hA₀, hA₁, hA⟩ := exists_continuous_glue_interval_paths hNpos a γ
  refine ⟨A, hA₀.trans (congrArg f hs₀),
    hA₁.trans (congrArg f hs₁), fun t => ?_⟩
  obtain ⟨k, hlo, hhi⟩ := exists_unitInterval_mesh_edge hNpos t
  rw [hA k t hlo hhi]
  let z := projIcc 0 1 zero_le_one ((N : ℝ) * (t : ℝ) - k.val)
  have hlo' : (k.val : ℝ) / N ≤ (t : ℝ) := (div_le_iff₀ hReal).mpr (hlo.trans_eq (mul_comm _ _))
  have hhi' : (t : ℝ) ≤ ((k.val : ℝ) + 1) / N := (le_div_iff₀ hReal).mpr ((mul_comm _ _).trans_le hhi)
  have hDist : dist (s k.val) t ≤ 1 / (N : ℝ) := by
    rw [dist_comm]
    change |(t : ℝ) - (s k.val : ℝ)| ≤ _
    rw [hs _ k.isLt.le, abs_of_nonneg (sub_nonneg.mpr hlo')]
    calc
      _ ≤ ((k.val : ℝ) + 1) / N - (k.val : ℝ) / N := sub_le_sub_right hhi' _
      _ = _ := by rw [← sub_div, add_sub_cancel_left]
  have hBClose := hCont ((hDist.trans_lt hStep).trans_le (min_le_left _ _))
  refine ⟨?_, (hγ k z).2⟩
  exact (dist_triangle _ (b (s k.val)) _).trans ((add_le_add (hγ k z).1 hBClose.le).trans_eq (add_halves τ))

/-- Continuous approximations on the edges of a graph descend when
they preserve the prescribed values at the common vertices. -/
theorem exists_continuous_graph_approximation_of_edges
    {X Y Z E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetricSpace Z]
    [TopologicalSpace E] [DiscreteTopology E]
    (q : E × I → X) (hq : IsQuotientMap q)
    (hOverlap : ∀ p p' : E × I, p ≠ p' → q p = q p' →
      (p.2 = 0 ∨ p.2 = 1) ∧ (p'.2 = 0 ∨ p'.2 = 1))
    (f : X → Y) (π : Y → Z) (b : C(X, Z)) (P : Y → Prop) (τ : ℝ)
    (hEdge : ∀ i : E, ∃ a : C(I, Y),
      a 0 = f (q (i, 0)) ∧ a 1 = f (q (i, 1)) ∧
      ∀ t, dist (π (a t)) (b (q (i, t))) ≤ τ ∧ P (a t)) :
    ∃ a : C(X, Y),
      (∀ i, a (q (i, 0)) = f (q (i, 0)) ∧ a (q (i, 1)) = f (q (i, 1))) ∧
      ∀ x, dist (π (a x)) (b x) ≤ τ ∧ P (a x) := by
  classical
  choose A hA₀ hA₁ hA using hEdge
  let B (p : E × I) := A p.1 p.2
  have hB : Continuous B := continuous_prod_of_discrete_left.mpr fun i => (A i).continuous
  have hEnd (p : E × I) (hp : p.2 = 0 ∨ p.2 = 1) : B p = f (q p) := by
    rcases p with ⟨i, t⟩
    change t = 0 ∨ t = 1 at hp
    rcases hp with rfl | rfl
    · exact hA₀ i
    · exact hA₁ i
  have hAgree (p p' : E × I) (he : q p = q p') : B p = B p' := by
    by_cases h : p = p'
    · rw [h]
    · obtain ⟨hp, hp'⟩ := hOverlap p p' h he
      rw [hEnd p hp, hEnd p' hp', he]
  choose p hp using hq.surjective
  let a (x : X) := B (p x)
  have hComp (z : E × I) : a (q z) = B z := hAgree _ _ (hp (q z))
  have hCont : Continuous a := hq.continuous_iff.mpr (by
    have h : a ∘ q = B := funext hComp
    rwa [h])
  refine ⟨⟨a, hCont⟩, fun i => ⟨(hComp (i, 0)).trans (hA₀ i), (hComp (i, 1)).trans (hA₁ i)⟩, fun x => ?_⟩
  obtain ⟨⟨i, t⟩, rfl⟩ := hq.surjective x
  change dist (π (a (q (i, t)))) (b (q (i, t))) ≤ τ ∧ P (a (q (i, t)))
  rw [hComp]
  exact hA i t

end MinMax
