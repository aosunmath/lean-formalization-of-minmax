import MinMax.VolumeSpectrum.CoverPullback

/-!
# Cover powers under equivariant maps over a common base

The chosen lifts of singular edges can be transported to another double
cover over the same parameter space without changing their displacements.
-/

namespace MinMax

open ProjectiveSignSimplices SingularCoverCocycle

/-- A continuous equivariant map between double covers of the same base
preserves the nonvanishing of the detected cover power. -/
theorem detectsCoverPower_of_equivariant_map_over_base
    {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F]
    [AddAction (ZMod 2) E] [AddAction (ZMod 2) F]
    {p : E → X} {q : F → X} (hp : IsAddQuotientCoveringMap p (ZMod 2))
    (hq : IsAddQuotientCoveringMap q (ZMod 2)) (T : C(E, F))
    (hT : ∀ x, q (T x) = p x) (hEquiv : ∀ (a : ZMod 2) (x : E), T (a +ᵥ x) = a +ᵥ T x)
    {n : ℕ} (hDetect : DetectsCoverPower hp n (ContinuousMap.id X)) :
    DetectsCoverPower hq n (ContinuousMap.id X) := by
  intro t ht
  simp only [ContinuousMap.id_comp]
  refine ⟨fun σ => sum_edgePower_faces_eq_zero hq t ht (n + 1) σ, ?_⟩
  rintro ⟨φ, hφ⟩
  let s (x : X) := Classical.choose (hp.surjective x)
  have hs (x : X) : p (s x) = x := Classical.choose_spec (hp.surjective x)
  let u (x : X) := T (s x)
  have hu (x : X) : q (u x) = x := (hT (s x)).trans (hs x)
  have hEdge (σ : C(Simplex 1, X)) : edgeCochain hp s hs σ = edgeCochain hq u hu σ := by
    obtain ⟨L, ⟨hL₀, hL⟩, _⟩ := existsUnique_simplexLift hp.isCoveringMap σ 0 (s (σ (.single 0))) (hs _)
    obtain ⟨a, ha⟩ := hp.apply_eq_iff_mem_orbit.mp
      ((congrFun hL (.single 1)).trans (hs (σ (.single 1))).symm)
    have hG : q ∘ (T.comp L) = σ := funext fun x => (hT (L x)).trans (congrFun hL x)
    have hG₀ : (0 : ZMod 2) +ᵥ u (σ (.single 0)) = T.comp L (.single 0) := by
      rw [zero_vadd]
      exact congrArg T hL₀.symm
    have hG₁ : a +ᵥ u (σ (.single 1)) = T.comp L (.single 1) := by
      rw [← hEquiv a (s (σ (.single 1)))]
      exact congrArg T ha
    exact (edgeCochain_eq_of_lift hp s hs σ L hL 0 a (by rw [zero_vadd, hL₀]) ha).trans
      (edgeCochain_eq_of_lift hq u hu σ (T.comp L) hG 0 a hG₀ hG₁).symm
  obtain ⟨ψ, hψ⟩ := exists_coboundary_of_mixed_section_choices hq n u hu (fun _ => t) (fun _ => ht)
  apply (hDetect s hs).2
  refine ⟨fun σ => ψ σ + φ σ, funext fun σ => ?_⟩
  simp only [ContinuousMap.id_comp, edgePower, hEdge, coboundary, Finset.sum_add_distrib]
  change edgePower hq u hu σ = coboundary ψ σ + coboundary φ σ
  have hdiff : edgePower hq u hu σ + edgePower hq t ht σ = coboundary ψ σ := by
    simpa only [mixedEdgePower_eq_prod, edgePower] using hψ σ
  have htφ : edgePower hq t ht σ = coboundary φ σ := congrFun hφ σ
  have hz (a : ZMod 2) : a + a = 0 :=
    (congrArg (a + ·) (ZMod.neg_eq_self_mod_two a)).symm.trans (add_neg_cancel a)
  rw [← hdiff, ← htφ, add_assoc, hz, add_zero]

end MinMax
