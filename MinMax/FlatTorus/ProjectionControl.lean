import MinMax.FlatTorus.ProjectionIntegral
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Two directional projections control the mass

The local estimate for Fourier sweepouts uses two independent slicing
directions. Their absolute projections control the norm of every vector,
with a constant depending only on the two directions.
-/

namespace MinMax.FlatTorus

open MeasureTheory
open scoped InnerProductSpace

/-- Absolute projections onto a basis control the Euclidean norm. -/
theorem exists_norm_le_add_abs_inner (frame : LatticeBasis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Plane, ‖x‖ ≤
      C * (|⟪frame 0, x⟫_ℝ| + |⟪frame 1, x⟫_ℝ|) := by
  let projections : Plane →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi (fun i => (innerSL ℝ (frame i)).toLinearMap)
  have happly (x : Plane) (i : Fin 2) : projections x i = ⟪frame i, x⟫_ℝ :=
    rfl
  have hinj : Function.Injective projections := by
    intro x y heq
    have hz (i : Fin 2) : ⟪frame i, x - y⟫_ℝ = 0 := by
      rw [inner_sub_right, ← happly, ← happly, heq, sub_self]
    have hdiag : ⟪x - y, x - y⟫_ℝ = 0 := by
      calc
        ⟪x - y, x - y⟫_ℝ =
            ⟪∑ i, frame.equivFun (x - y) i • frame i, x - y⟫_ℝ := by
          rw [frame.sum_equivFun]
        _ = 0 := by
          simp only [sum_inner, real_inner_smul_left, hz, mul_zero, Finset.sum_const_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiag)
  obtain ⟨C, _, hanti⟩ := projections.injective_iff_antilipschitz.mp hinj
  refine ⟨C, C.coe_nonneg, fun x => (ZeroHomClass.bound_of_antilipschitz projections hanti x).trans ?_⟩
  gcongr
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [happly, Real.norm_eq_abs]
  fin_cases i
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

/-- The mass control is uniform over finite measures, so the same constant
works after restriction to each measurable test region. -/
theorem exists_measureReal_le_add_projectionMass {X : Type*} [MeasurableSpace X]
    (frame : LatticeBasis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure X) [IsFiniteMeasure μ] (τ : X → Plane),
      Measurable τ → (∀ x, ‖τ x‖ = 1) →
      μ.real Set.univ ≤ C * (projectionMass μ τ (frame 0) + projectionMass μ τ (frame 1)) := by
  obtain ⟨C, hC, hnorm⟩ := exists_norm_le_add_abs_inner frame
  refine ⟨C, hC, fun μ _ τ hτ hunit => ?_⟩
  have h₀ := integrable_abs_projection (μ := μ) hτ hunit (frame 0)
  have h₁ := integrable_abs_projection (μ := μ) hτ hunit (frame 1)
  have hsum : Integrable (fun x => C * (|⟪frame 0, τ x⟫_ℝ| + |⟪frame 1, τ x⟫_ℝ|)) μ := by
    simpa only [Pi.add_apply] using (h₀.add h₁).const_mul C
  have h := integral_mono (integrable_const (1 : ℝ)) hsum
    (fun x => by simpa only [hunit] using hnorm (τ x))
  simpa only [integral_const, smul_eq_mul, mul_one, integral_const_mul,
    integral_add h₀ h₁, projectionMass] using h

end MinMax.FlatTorus
