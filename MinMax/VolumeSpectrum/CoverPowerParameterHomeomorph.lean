import MinMax.VolumeSpectrum.ProjectiveChambers

/-! # Cover-power detection under a change of parameter space -/

namespace MinMax.ProjectiveSignSimplices

open SingularCoverCocycle

set_option maxHeartbeats 950000 in
/-- Reparametrizing by a homeomorphism preserves detection of the
pulled-back cover power. -/
theorem DetectsCoverPower.comp_homeomorph
    {W W' X Y : Type*}
    [TopologicalSpace W] [TopologicalSpace W'] [TopologicalSpace X] [TopologicalSpace Y]
    [AddAction (ZMod 2) Y] {π : Y → X} {hπ : IsAddQuotientCoveringMap π (ZMod 2)}
    {n : ℕ} {b : C(W, X)} (h : DetectsCoverPower hπ n b) (e : W' ≃ₜ W) :
    DetectsCoverPower hπ n (b.comp (⟨e, e.continuous⟩ : C(W', W))) := by
  let F : C(W', W) := ⟨e, e.continuous⟩
  let G : C(W, W') := ⟨e.symm, e.symm.continuous⟩
  change DetectsCoverPower hπ n (b.comp F)
  unfold DetectsCoverPower at h ⊢
  intro g hg
  obtain ⟨hc, hn⟩ := h g hg
  constructor
  · intro σ
    simpa only [coboundary, ContinuousMap.comp_assoc] using hc (F.comp σ)
  · rintro ⟨φ, hφ⟩
    apply hn
    refine ⟨fun σ => φ (G.comp σ), funext fun σ => ?_⟩
    have he : F.comp (G.comp σ) = σ := by
      ext x
      exact e.apply_symm_apply (σ x)
    have hσ := congrFun hφ (G.comp σ)
    change edgePower hπ g hg ((b.comp F).comp (G.comp σ)) = coboundary φ (G.comp σ) at hσ
    rw [ContinuousMap.comp_assoc, he] at hσ
    simpa only [coboundary, ContinuousMap.comp_assoc] using hσ

end MinMax.ProjectiveSignSimplices
