import MinMax.FlatTorus.PlanarDyadicSquares

/-!
# An invariant intersection of planar boxes

Intersecting the rotations and reflections of a centered square gives a
polyhedral neighborhood between two concentric Euclidean balls.
-/

namespace MinMax.FlatTorus

open Metric Set

variable {G : Type*} [Group G]

/-- The signed coordinate functionals of the orbit of the centered square. -/
noncomputable def planarInvariantBoxFunctional (L : G →* (Plane ≃ₗᵢ[ℝ] Plane))
    (g : G) (i : Fin 2) (s : Bool) : Plane →L[ℝ] ℝ :=
  (if s then (1 : ℝ) else -1) •
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).comp (L g).toContinuousLinearEquiv.toContinuousLinearMap

/-- The intersection of the inverse images of the centered open square. -/
def planarInvariantBox (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) (r : ℝ) : Set Plane :=
  ⋂ g : G, ⋂ i : Fin 2, ⋂ s : Bool, {x | -r < planarInvariantBoxFunctional L g i s x}

theorem measurableSet_planarInvariantBox [Finite G] (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) (r : ℝ) :
    MeasurableSet (planarInvariantBox L r) :=
  MeasurableSet.iInter fun g => MeasurableSet.iInter fun i => MeasurableSet.iInter fun s =>
    measurableSet_lt measurable_const (planarInvariantBoxFunctional L g i s).continuous.measurable

theorem isOpen_planarInvariantBox [Finite G] (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) (r : ℝ) :
    IsOpen (planarInvariantBox L r) :=
  isOpen_iInter_of_finite fun g => isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun s =>
    isOpen_lt continuous_const (planarInvariantBoxFunctional L g i s).continuous

theorem mem_planarInvariantBox_iff (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) (r : ℝ) (x : Plane) :
    x ∈ planarInvariantBox L r ↔ ∀ g i, |L g x i| < r := by
  simp only [planarInvariantBox, mem_iInter, mem_ofPred_eq]
  constructor
  · intro h g i
    have hp := h g i true
    have hn := h g i false
    change -r < 1 * L g x i at hp
    change -r < -1 * L g x i at hn
    exact abs_lt.mpr ⟨by linarith only [hp], by linarith only [hn]⟩
  · intro h g i s
    have ⟨hn, hp⟩ := abs_lt.mp (h g i)
    cases s
    · change -r < -1 * L g x i
      linarith only [hp]
    · change -r < 1 * L g x i
      linarith only [hn]

theorem mem_planarInvariantBox_linear_iff (L : G →* (Plane ≃ₗᵢ[ℝ] Plane))
    (r : ℝ) (g : G) (x : Plane) :
    L g x ∈ planarInvariantBox L r ↔ x ∈ planarInvariantBox L r := by
  simp only [mem_planarInvariantBox_iff]
  have hMul (a b : G) : L (a * b) x = L a (L b x) := by rw [map_mul]; rfl
  constructor
  · intro h k i
    simpa only [← hMul, inv_mul_cancel_right] using h (k * g⁻¹) i
  · intro h k i
    simpa only [hMul] using h (k * g) i

theorem ball_subset_planarInvariantBox (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) (r : ℝ) :
    ball (0 : Plane) r ⊆ planarInvariantBox L r := by
  intro x hx
  refine (mem_planarInvariantBox_iff L r x).mpr fun g i => ?_
  have h := PiLp.norm_apply_le (p := 2) (L g x) i
  rw [(L g).norm_map, Real.norm_eq_abs] at h
  exact h.trans_lt (by simpa only [mem_ball, dist_zero_right] using hx)

theorem planarInvariantBox_subset_ball (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) (r : ℝ) :
    planarInvariantBox L r ⊆ ball (0 : Plane) (2 * r) := by
  intro x hx
  have hOne : L 1 x = x := by rw [map_one]; rfl
  have hCoord (i : Fin 2) : |x i| < r := by
    simpa only [hOne] using (mem_planarInvariantBox_iff L r x).mp hx 1 i
  have hEq : x = x 0 • coordinateVector 0 + x 1 • coordinateVector 1 := by
    ext i
    fin_cases i <;> simp [coordinateVector, PiLp.smul_apply, PiLp.add_apply]
  have hUnit (i : Fin 2) : ‖coordinateVector i‖ = 1 := by simp [coordinateVector, PiLp.norm_single]
  rw [mem_ball, dist_zero_right, hEq]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, hUnit, hUnit, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (add_lt_add (hCoord 0) (hCoord 1)).trans_eq (two_mul r).symm

end MinMax.FlatTorus
