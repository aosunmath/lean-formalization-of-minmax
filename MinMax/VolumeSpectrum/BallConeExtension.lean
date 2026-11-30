import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.UnitInterval

/-!
# Extending a contracted boundary family over a parameter ball

Scalar multiplication maps the sphere times the unit interval onto the ball.
The fibers identify only the zero-time sphere, so a contraction descends.
-/

namespace MinMax

open Filter Function Metric Set Topology
open scoped unitInterval

/-- A continuous homotopy of a sphere family from a constant descends
over the closed ball, preserving any constraint on its image. -/
theorem exists_continuous_ball_extension_of_sphere_contraction
    {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] [TopologicalSpace Y]
    [Nonempty (sphere (0 : V) 1)] (y₀ : Y)
    (H : C(sphere (0 : V) 1 × I, Y)) (h₀ : ∀ s, H (s, 0) = y₀) :
    ∃ G : C(closedBall (0 : V) 1, Y),
      G ⟨0, mem_closedBall_self zero_le_one⟩ = y₀ ∧
      (∀ s : sphere (0 : V) 1, G ⟨s.val, sphere_subset_closedBall s.property⟩ = H (s, 1)) ∧
      Set.range G ⊆ Set.range H := by
  classical
  have : CompactSpace (sphere (0 : V) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let q (z : sphere (0 : V) 1 × I) : closedBall (0 : V) 1 :=
    ⟨(z.2 : ℝ) • z.1.val, by
      have hs : ‖z.1.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using z.1.property
      rw [mem_closedBall, dist_zero_right, norm_smul, hs, mul_one, Real.norm_of_nonneg z.2.property.1]
      exact z.2.property.2⟩
  have hNorm (z : sphere (0 : V) 1 × I) : ‖(q z).val‖ = (z.2 : ℝ) := by
    have hs : ‖z.1.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using z.1.property
    change ‖(z.2 : ℝ) • z.1.val‖ = _
    rw [norm_smul, hs, mul_one, Real.norm_of_nonneg z.2.property.1]
  have hContinuous : Continuous q :=
    ((continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have hSurj : Surjective q := by
    intro x
    by_cases h : x.val = 0
    · obtain ⟨s⟩ := (inferInstance : Nonempty (sphere (0 : V) 1))
      refine ⟨(s, 0), Subtype.ext ?_⟩
      change (0 : ℝ) • s.val = x.val
      rw [zero_smul, h]
    · let r := ‖x.val‖
      have hr : r ≠ 0 := norm_ne_zero_iff.mpr h
      have hBall : r ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using x.property
      let s : sphere (0 : V) 1 := ⟨r⁻¹ • x.val, by
        rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hr]⟩
      let t : I := ⟨r, norm_nonneg _, hBall⟩
      refine ⟨(s, t), Subtype.ext ?_⟩
      change r • (r⁻¹ • x.val) = x.val
      exact smul_inv_smul₀ hr _
  have hQ : IsQuotientMap q := hContinuous.isClosedMap.isQuotientMap hContinuous hSurj
  have hFiber (s s' : sphere (0 : V) 1) (t t' : I)
      (he : q (s, t) = q (s', t')) : H (s, t) = H (s', t') := by
    have ht : t = t' := Subtype.ext ((hNorm (s, t)).symm.trans (he ▸ hNorm (s', t')))
    subst t'
    by_cases h : (t : ℝ) = 0
    · have ht₀ : t = 0 := Subtype.ext h
      rw [ht₀, h₀, h₀]
    · have he' : (t : ℝ) • s.val = (t : ℝ) • s'.val := congrArg Subtype.val he
      have hs : s = s' := Subtype.ext (by
        simpa only [inv_smul_smul₀ h] using congrArg (fun v : V => (t : ℝ)⁻¹ • v) he')
      rw [hs]
  choose p hp using hSurj
  let g (x : closedBall (0 : V) 1) := H (p x)
  have hg (z : sphere (0 : V) 1 × I) : g (q z) = H z := hFiber _ _ _ _ (hp (q z))
  have hgContinuous : Continuous g := hQ.continuous_iff.mpr (by
    have he : g ∘ q = H := funext hg
    rw [he]
    exact H.continuous)
  refine ⟨⟨g, hgContinuous⟩, ?_, ?_, ?_⟩
  · obtain ⟨s⟩ := (inferInstance : Nonempty (sphere (0 : V) 1))
    have he : q (s, 0) = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (zero_smul _ _)
    change g ⟨0, mem_closedBall_self zero_le_one⟩ = y₀
    rw [← he, hg, h₀]
  · intro s
    have he : q (s, 1) = ⟨s.val, sphere_subset_closedBall s.property⟩ := Subtype.ext (one_smul _ _)
    change g ⟨s.val, sphere_subset_closedBall s.property⟩ = H (s, 1)
    rw [← he, hg]
  · rintro _ ⟨x, rfl⟩
    exact mem_range_self (p x)

end MinMax
