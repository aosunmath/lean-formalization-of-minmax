import MinMax.FlatTorus.QuotientMassMetric
import MinMax.VolumeSpectrum.BallConeExtension

/-!
# Cone extension for quotient mass contractions
-/

namespace MinMax.FlatTorus

open Metric Set
open scoped unitInterval

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} [MulAction G (Torus basis)]

/-- Joint contractions of mass-close families on the sphere give controlled
quotient mass extensions over the ball. -/
theorem exists_quotientMass_ball_extension_of_sphere_contractions
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [Nonempty (sphere (0 : V) 1)] {ε : ℝ} :
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    (∃ δ > 0, ∀ (a : FinitePerimeterQuotientIndicatorClass G basis)
      (b : C(sphere (0 : V) 1, FinitePerimeterQuotientIndicatorClass G basis)),
      (∀ x, dist a (b x) ≤ δ) →
      ∃ p : C(sphere (0 : V) 1 × I, FinitePerimeterQuotientIndicatorClass G basis),
        (∀ x, p (x, 0) = a ∧ p (x, 1) = b x) ∧ ∀ x t, dist a (p (x, t)) ≤ ε) →
    ∃ δ > 0, ∀ (a : FinitePerimeterQuotientIndicatorClass G basis)
      (b : C(sphere (0 : V) 1, FinitePerimeterQuotientIndicatorClass G basis)),
      (∀ x, dist a (b x) ≤ δ) →
      ∃ p : C(closedBall (0 : V) 1, FinitePerimeterQuotientIndicatorClass G basis),
        p ⟨0, mem_closedBall_self zero_le_one⟩ = a ∧
        (∀ x : sphere (0 : V) 1, p ⟨x.val, sphere_subset_closedBall x.property⟩ = b x) ∧
        ∀ x, dist a (p x) ≤ ε ∧
          torusFinitePerimeterClassPerimeter (liftQuotientMassClass (p x)) / (Nat.card G : ℝ) ≤
            torusFinitePerimeterClassPerimeter (liftQuotientMassClass a) / (Nat.card G : ℝ) + ε := by
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  rintro ⟨δ, hδ, hCut⟩
  refine ⟨δ, hδ, fun a b hb => ?_⟩
  obtain ⟨H, hH, hDist⟩ := hCut a b hb
  obtain ⟨p, hp₀, hp₁, hpRange⟩ := exists_continuous_ball_extension_of_sphere_contraction a H (fun x => (hH x).1)
  refine ⟨p, hp₀, fun x => (hp₁ x).trans (hH x).2, fun x => ?_⟩
  obtain ⟨⟨y, t⟩, hy⟩ := hpRange (mem_range_self x)
  have h := hy ▸ hDist y t
  refine ⟨h, ?_⟩
  let a' := liftQuotientMassClass a
  let x' := liftQuotientMassClass (p x)
  have hPer := (abs_le.mp (abs_classPerimeter_sub_le_massDist x' a')).2
  have hN : 0 ≤ (Nat.card G : ℝ) := Nat.cast_nonneg _
  have hPer' := div_le_div_of_nonneg_right hPer hN
  rw [sub_div] at hPer'
  change torusFinitePerimeterClassPerimeter x' / (Nat.card G : ℝ) -
    torusFinitePerimeterClassPerimeter a' / (Nat.card G : ℝ) ≤ dist (p x) a at hPer'
  rw [dist_comm] at hPer'
  linarith


end MinMax.FlatTorus
