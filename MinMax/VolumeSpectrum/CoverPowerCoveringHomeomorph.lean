import MinMax.VolumeSpectrum.CoverPowerBaseHomeomorph

/-! # Detection under an equivariant homeomorphism of double covers -/

namespace MinMax.ProjectiveSignSimplices

open SingularCoverCocycle Topology

variable {W X X' E E' : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace E] [TopologicalSpace E'] [AddAction (ZMod 2) E] [AddAction (ZMod 2) E']
  {p : E → X} {q : E' → X'}

/-- A pair of homeomorphisms intertwining the covering projections and the
deck action preserves all detected powers of the filling-cover class. -/
theorem DetectsCoverPower.map_coveringHomeomorph
    (hp : IsAddQuotientCoveringMap p (ZMod 2)) (hq : IsAddQuotientCoveringMap q (ZMod 2))
    (e : X ≃ₜ X') (coverEquiv : E ≃ₜ E') (hCover : ∀ x, q (coverEquiv x) = e (p x))
    (hAction : ∀ (a : ZMod 2) x, coverEquiv (a +ᵥ x) = a +ᵥ coverEquiv x)
    {n : ℕ} {b : C(W, X)} (h : DetectsCoverPower hp n b) :
    DetectsCoverPower hq n ((⟨e, e.continuous⟩ : C(X, X')).comp b) := by
  intro s hs
  let r (x : X) := coverEquiv.symm (s (e x))
  have hr (x : X) : p (r x) = x := by
    apply e.injective
    rw [← hCover, show coverEquiv (r x) = s (e x) from coverEquiv.apply_symm_apply _, hs]
  let m : C(X, X') := ⟨e, e.continuous⟩
  have hEdge (σ : C(Simplex 1, X)) : edgeCochain hp r hr σ = edgeCochain hq s hs (m.comp σ) := by
    obtain ⟨L, ⟨hL₀, hL⟩, _⟩ := existsUnique_simplexLift hp.isCoveringMap σ 0 (r (σ (.single 0))) (hr _)
    let L' : C(Simplex 1, E') := (⟨coverEquiv, coverEquiv.continuous⟩ : C(E, E')).comp L
    have hL' : q ∘ L' = m.comp σ := by
      funext x
      exact (hCover (L x)).trans (congrArg e (congrFun hL x))
    obtain ⟨a, ha⟩ := hp.apply_eq_iff_mem_orbit.mp
      ((congrFun hL (.single 1)).trans (hr (σ (.single 1))).symm)
    have h₀ : (0 : ZMod 2) +ᵥ r (σ (.single 0)) = L (.single 0) := by rw [zero_vadd, hL₀]
    have h₁ : (0 : ZMod 2) +ᵥ s ((m.comp σ) (.single 0)) = L' (.single 0) := by
      rw [zero_vadd]
      change s (e (σ (.single 0))) = coverEquiv (L (.single 0))
      rw [hL₀]
      exact (coverEquiv.apply_symm_apply _).symm
    have h₂ : a +ᵥ s ((m.comp σ) (.single 1)) = L' (.single 1) := by
      change a +ᵥ s (e (σ (.single 1))) = coverEquiv (L (.single 1))
      rw [← ha, hAction]
      exact congrArg (fun u => a +ᵥ u) (coverEquiv.apply_symm_apply _).symm
    exact (edgeCochain_eq_of_lift hp r hr σ L hL 0 a h₀ ha).trans
      (edgeCochain_eq_of_lift hq s hs (m.comp σ) L' hL' 0 a h₁ h₂).symm
  have hPower : (fun σ : C(Simplex (n + 1), W) => edgePower hp r hr (b.comp σ)) =
      (fun σ : C(Simplex (n + 1), W) => edgePower hq s hs ((m.comp b).comp σ)) := by
    funext σ
    unfold edgePower
    apply Finset.prod_congr rfl
    intro i _
    simp only [ContinuousMap.comp_assoc]
    exact hEdge _
  exact hPower ▸ h r hr

end MinMax.ProjectiveSignSimplices
