import MinMax.VolumeSpectrum.ProjectiveChambers

/-! # Cover-power detection under a homeomorphism of the base -/

namespace MinMax.ProjectiveSignSimplices

open SingularCoverCocycle Topology

variable {W X X' E : Type*} [TopologicalSpace W] [TopologicalSpace X]
  [TopologicalSpace X'] [TopologicalSpace E] [AddAction (ZMod 2) E]
  {p : E → X} {q : E → X'}

/-- A base homeomorphism transports a double covering map. -/
theorem isAddQuotientCoveringMap_comp_homeomorph (hp : IsAddQuotientCoveringMap p (ZMod 2))
    (e : X ≃ₜ X') : IsAddQuotientCoveringMap (e ∘ p) (ZMod 2) where
  toIsQuotientMap := e.isQuotientMap.comp hp.toIsQuotientMap
  continuous_const_vadd := hp.continuous_const_vadd
  apply_eq_iff_mem_orbit := e.injective.eq_iff.trans hp.apply_eq_iff_mem_orbit
  disjoint := hp.disjoint

private theorem edgeCochain_comp_baseHomeomorph (hp : IsAddQuotientCoveringMap p (ZMod 2))
    (hq : IsAddQuotientCoveringMap q (ZMod 2)) (e : X ≃ₜ X') (he : ∀ z, q z = e (p z))
    (g : X' → E) (hg : ∀ z, q (g z) = z) (σ : C(Simplex 1, X)) :
    edgeCochain hp (g ∘ e) (fun x => e.injective ((he (g (e x))).symm.trans (hg (e x)))) σ =
      edgeCochain hq g hg ((⟨e, e.continuous⟩ : C(X, X')).comp σ) := by
  let g₀ := g ∘ e
  have hg₀ (x : X) : p (g₀ x) = x := e.injective ((he (g (e x))).symm.trans (hg (e x)))
  let τ := (⟨e, e.continuous⟩ : C(X, X')).comp σ
  obtain ⟨L, ⟨hL₀, hL⟩, _⟩ := existsUnique_simplexLift hp.isCoveringMap σ 0 (g₀ (σ (.single 0))) (hg₀ _)
  have hτ : q ∘ L = τ := by
    funext t
    exact (he (L t)).trans (congrArg e (congrFun hL t))
  obtain ⟨a, ha⟩ := hp.apply_eq_iff_mem_orbit.mp
    ((congrFun hL (.single 1)).trans (hg₀ _).symm)
  have hA := edgeCochain_eq_of_lift hp g₀ hg₀ σ L hL 0 a (by simpa only [zero_vadd] using hL₀.symm) ha
  have h₀ : (0 : ZMod 2) +ᵥ g (τ (.single 0)) = L (.single 0) := by
    rw [zero_vadd]
    exact hL₀.symm
  have hB := edgeCochain_eq_of_lift hq g hg τ L hτ 0 a h₀ ha
  exact hA.trans hB.symm

/-- Carrying a double cover and a family through the same homeomorphism
preserves detection of every cover power. -/
theorem DetectsCoverPower.map_baseHomeomorph (hp : IsAddQuotientCoveringMap p (ZMod 2))
    (hq : IsAddQuotientCoveringMap q (ZMod 2)) (e : X ≃ₜ X') (he : ∀ z, q z = e (p z))
    {n : ℕ} {b : C(W, X)} (h : DetectsCoverPower hp n b) :
    DetectsCoverPower hq n ((⟨e, e.continuous⟩ : C(X, X')).comp b) := by
  intro g hg
  let g₀ := g ∘ e
  have hg₀ (x : X) : p (g₀ x) = x := e.injective ((he (g (e x))).symm.trans (hg (e x)))
  have hP : (fun σ : C(Simplex (n + 1), W) => edgePower hp g₀ hg₀ (b.comp σ)) =
      (fun σ : C(Simplex (n + 1), W) => edgePower hq g hg (((⟨e, e.continuous⟩ : C(X, X')).comp b).comp σ)) := by
    funext σ
    unfold edgePower
    apply Finset.prod_congr rfl
    intro i _
    simp only [ContinuousMap.comp_assoc]
    exact edgeCochain_comp_baseHomeomorph hp hq e he g hg _
  exact hP ▸ h g₀ hg₀

end MinMax.ProjectiveSignSimplices
