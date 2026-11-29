import MinMax.VolumeSpectrum.BarycentricMesh
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Detection of singular coboundaries on small simplices

Iterated barycentric subdivision makes every singular chain small for
an open cover. A positive-degree cocycle that vanishes on these small
simplices is a coboundary.
-/

namespace MinMax.SingularSubdivision

open Convexity Function Set
open SingularCoverCocycle (Simplex coboundary)

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

private noncomputable abbrev coordinateMetric (d : ℕ) : MetricSpace (Simplex d) :=
  let h := StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (d + 1))
  (MetricSpace.induced coordinates h.injective inferInstance).replaceTopology h.eq_induced

private theorem subdivision_iterate_eval {d e : ℕ} (σ : C(Simplex e, X)) (k : ℕ)
    (c : SimplexChains.Chain (Simplex e) d) :
    ((subdivision d : Chain X d → _)^[k]) (eval σ d c) =
      eval σ d (((SimplexChains.subdivision (center e) d) : SimplexChains.Chain (Simplex e) d → _)^[k] c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, subdivision_eval]

private theorem exists_small_simplex_subdivision {d : ℕ} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ) (σ : C(Simplex d, X)) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ τ ∈ (((subdivision d : Chain X d → _)^[k]) (generator σ)).support,
      ∃ i, range τ ⊆ U i := by
  let _ : MetricSpace (Simplex d) := coordinateMetric d
  let _ : CompactSpace (Simplex d) := StdSimplex.compactSpace ℝ (Fin (d + 1))
  let A (i : ι) := σ ⁻¹' U i
  have hA : ∀ i, IsOpen (A i) := fun i => (hU i).preimage σ.continuous
  have hAc : ⋃ i, A i = univ := by rw [← preimage_iUnion, hcover, preimage_univ]
  obtain ⟨ε, hε, hsmall⟩ := CompactSpace.lebesgue_number_lemma A hA hAc
  let r : ℝ := d / (d + 1)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by
    dsimp [r]
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr₁
  refine ⟨N, fun k hk τ hτ => ?_⟩
  rw [← eval_standardChain σ, subdivision_iterate_eval] at hτ
  obtain ⟨v, hv, hτv⟩ := SimplexChains.exists_mem_support_of_linearCombination _ _ hτ
  have he : τ = σ.comp (affineSimplex v) := by
    classical
    simpa [generator] using hτv
  have hdiam : Metric.diam (range (affineSimplex v)) ≤ ε := by
    apply Metric.diam_le_of_forall_dist_le hε.le
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change dist (coordinates (affineSimplex v a)) (coordinates (affineSimplex v b)) ≤ ε
    exact (dist_affineSimplex_le v (mesh_iterated_subdivision k hv) a b).trans
      ((pow_le_pow_of_le_one hr hr₁.le hk).trans hN.le)
  obtain ⟨i, hi⟩ := hsmall _ (range_nonempty _) hdiam
  refine ⟨i, ?_⟩
  rw [he]
  rintro _ ⟨t, rfl⟩
  exact hi (mem_range_self t)

/-- After sufficiently many subdivisions, each singular simplex in the
chain lies in one member of the open cover. -/
theorem exists_small_subdivision {d : ℕ} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ) (c : Chain X d) :
    ∃ N : ℕ, ∀ τ ∈ (((subdivision d : Chain X d → _)^[N]) c).support, ∃ i, range τ ⊆ U i := by
  classical
  choose N hN using exists_small_simplex_subdivision U hU hcover (d := d)
  let K := c.support.sup N
  let S : Module.End (ZMod 2) (Chain X d) := subdivision d
  refine ⟨K, fun τ hτ => ?_⟩
  have hlin : S ^ K = Finsupp.linearCombination (ZMod 2) fun σ => (S ^ K) (generator σ) := by
    apply linearMap_ext_on_generators
    intro σ
    rw [show Finsupp.linearCombination (ZMod 2) (fun σ => (S ^ K) (generator σ)) (generator σ) =
      (S ^ K) (generator σ) by simp only [generator, Finsupp.linearCombination_single, one_smul]]
  have hτ' : τ ∈ ((S ^ K) c).support := by simpa only [Module.End.pow_apply] using hτ
  rw [hlin] at hτ'
  obtain ⟨σ, hσ, hτs⟩ := SimplexChains.exists_mem_support_of_linearCombination _ _ hτ'
  apply hN σ K (Finset.le_sup hσ) τ
  simpa only [Module.End.pow_apply] using hτs

/-- Evaluate a cochain on a finite mod-two chain. -/
noncomputable def pairing {d : ℕ} (φ : C(Simplex d, X) → ZMod 2) : Chain X d →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) φ

@[simp] theorem pairing_generator {d : ℕ} (φ : C(Simplex d, X) → ZMod 2) (σ : C(Simplex d, X)) :
    pairing φ (generator σ) = φ σ := by
  simp only [pairing, generator, Finsupp.linearCombination_single, one_smul]

theorem pairing_boundary {d : ℕ} (φ : C(Simplex d, X) → ZMod 2) (c : Chain X (d + 1)) :
    pairing φ (boundary d c) = pairing (coboundary φ) c := by
  have he : (pairing φ).comp (boundary d) = pairing (coboundary φ) := by
    apply linearMap_ext_on_generators
    intro σ
    simp only [LinearMap.comp_apply, boundary_generator, map_sum, pairing_generator, coboundary]
  exact LinearMap.congr_fun he c

/-- The mod-two coboundary squares to zero. -/
theorem coboundary_coboundary {d : ℕ} (φ : C(Simplex d, X) → ZMod 2)
    (σ : C(Simplex (d + 2), X)) : coboundary (coboundary φ) σ = 0 := by
  rw [← pairing_generator (coboundary (coboundary φ)), ← pairing_boundary, ← pairing_boundary]
  have hzero : boundary d (boundary (d + 1) (generator σ)) = 0 :=
    LinearMap.congr_fun (boundary_comp_boundary d) (generator σ)
  rw [hzero, map_zero]

private theorem pairing_zero_of_zero_on_support {d : ℕ} (φ : C(Simplex d, X) → ZMod 2)
    (c : Chain X d) (h : ∀ σ ∈ c.support, φ σ = 0) : pairing φ c = 0 := by
  rw [pairing, Finsupp.linearCombination_apply]
  apply Finset.sum_eq_zero
  intro σ hσ
  change c σ • φ σ = 0
  rw [h σ hσ, smul_zero]

/-- Closed cochains evaluate equally on a cycle and any of its subdivisions. -/
theorem pairing_iterated_subdivision_of_cycle {d : ℕ} (φ : C(Simplex (d + 1), X) → ZMod 2)
    (hφ : ∀ σ, coboundary φ σ = 0) (k : ℕ) (c : Chain X (d + 1)) (hc : boundary d c = 0) :
    pairing φ (((subdivision (d + 1) : Chain X (d + 1) → _)^[k]) c) = pairing φ c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let c' := ((subdivision (d + 1) : Chain X (d + 1) → _)^[k]) c
    have hbd : boundary d c' = 0 := by
      have hIter (j : ℕ) : boundary d (((subdivision (d + 1) : Chain X (d + 1) → _)^[j]) c) = 0 := by
        induction j with
        | zero => exact hc
        | succ j hj => rw [Function.iterate_succ_apply', boundary_subdivision, hj, map_zero]
      exact hIter k
    have hHom := boundary_add_subdivisionHomotopy_boundary c'
    rw [hbd, map_zero, add_zero] at hHom
    have hφ' := congrArg (pairing φ) hHom
    rw [pairing_boundary, map_add] at hφ'
    have hz : pairing (coboundary φ) (subdivisionHomotopy (d + 1) c') = 0 :=
      pairing_zero_of_zero_on_support _ _ (fun σ _ => hφ σ)
    rw [hz] at hφ'
    have he := add_eq_zero_iff_eq_neg.mp hφ'.symm
    rw [ZMod.neg_eq_self_mod_two] at he
    exact he.symm.trans ih

/-- A positive-degree cochain is a coboundary if it kills every cycle. -/
theorem exists_coboundary_of_pairing_zero_on_cycles {d : ℕ}
    (φ : C(Simplex (d + 1), X) → ZMod 2)
    (hφ : ∀ c : Chain X (d + 1), boundary d c = 0 → pairing φ c = 0) :
    ∃ ψ : C(Simplex d, X) → ZMod 2, ∀ σ, φ σ = coboundary ψ σ := by
  let bd : Chain X (d + 1) →ₗ[ZMod 2] Chain X d := boundary d
  have hker : LinearMap.ker bd ≤ LinearMap.ker (pairing φ) := by
    intro c hc
    exact hφ c hc
  let q := (LinearMap.ker bd).liftQ (pairing φ) hker
  let f := q.comp bd.quotKerEquivRange.symm.toLinearMap
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  have he (c : Chain X (d + 1)) : g (bd c) = pairing φ c := by
    let r : LinearMap.range bd := ⟨bd c, LinearMap.mem_range_self bd c⟩
    change (g.comp (LinearMap.range bd).subtype) r = _
    rw [hg]
    change q (bd.quotKerEquivRange.symm r) = _
    rw [show bd.quotKerEquivRange.symm r = (LinearMap.ker bd).mkQ c from
      bd.quotKerEquivRange_symm_apply_image c r.property]
    rfl
  refine ⟨fun τ => g (generator τ), fun σ => ?_⟩
  have h := he (generator σ)
  rw [pairing_generator] at h
  change g (boundary d (generator σ)) = φ σ at h
  simpa only [boundary_generator, map_sum, coboundary] using h.symm

/-- A closed cochain vanishing on the simplices small for an open cover
has a primitive on all singular simplices. -/
theorem exists_coboundary_of_vanishing_in_cover {d : ℕ} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (φ : C(Simplex (d + 1), X) → ZMod 2) (hφ : ∀ σ, coboundary φ σ = 0)
    (hvanish : ∀ σ : C(Simplex (d + 1), X), (∃ i, range σ ⊆ U i) → φ σ = 0) :
    ∃ ψ : C(Simplex d, X) → ZMod 2, ∀ σ, φ σ = coboundary ψ σ := by
  apply exists_coboundary_of_pairing_zero_on_cycles φ
  intro c hc
  obtain ⟨N, hN⟩ := exists_small_subdivision U hU hcover c
  rw [← pairing_iterated_subdivision_of_cycle φ hφ N c hc]
  exact pairing_zero_of_zero_on_support _ _ (fun σ hσ => hvanish σ (hN σ hσ))

end MinMax.SingularSubdivision
