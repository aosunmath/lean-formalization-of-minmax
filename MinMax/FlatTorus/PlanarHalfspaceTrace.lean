import MinMax.FlatTorus.PlanarBoxTraceStability

/-!
# Stable trace on a fixed planar halfspace

Expanding open rectangles exhaust a fixed coordinate halfspace.  The
threshold-independent boundary estimate for the rectangles therefore passes
to the halfspace through strong `L¹` convergence and planar boundary
compactness.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The open halfspace above a threshold in the first planar coordinate. -/
def planarOpenCoordinateHalfspace (t : ℝ) : Set Plane :=
  {x | t < x 0}

theorem measurableSet_planarOpenCoordinateHalfspace (t : ℝ) :
    MeasurableSet (planarOpenCoordinateHalfspace t) := by
  unfold planarOpenCoordinateHalfspace
  measurability

private def planarHalfspaceExhaustionBox (t : ℝ) (n : ℕ) : Set Plane :=
  planarOpenBox t (t + (n : ℝ) + 1) (-((n : ℝ) + 1)) ((n : ℝ) + 1)

private theorem measurableSet_planarHalfspaceExhaustionBox (t : ℝ) (n : ℕ) :
    MeasurableSet (planarHalfspaceExhaustionBox t n) :=
  measurableSet_planarOpenBox _ _ _ _

private theorem eventually_mem_planarHalfspaceExhaustionBox {t : ℝ} {x : Plane}
    (hx : x ∈ planarOpenCoordinateHalfspace t) :
    ∀ᶠ n : ℕ in atTop, x ∈ planarHalfspaceExhaustionBox t n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (x 0 - t) |x 1|)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hR : max (x 0 - t) |x 1| < (n : ℝ) := hN.trans_le hNn
  have hx₀ : x 0 < t + (n : ℝ) + 1 := by
    have := (le_max_left (x 0 - t) |x 1|).trans_lt hR
    linarith
  have hx₁ : |x 1| < (n : ℝ) + 1 := by
    exact (le_max_right (x 0 - t) |x 1|).trans_lt (hR.trans (lt_add_one _))
  rcases abs_lt.mp hx₁ with ⟨hx₁Lower, hx₁Upper⟩
  exact ⟨hx, hx₀, hx₁Lower, hx₁Upper⟩

private theorem not_mem_planarHalfspaceExhaustionBox_of_not_mem {t : ℝ} {x : Plane}
    (hx : x ∉ planarOpenCoordinateHalfspace t) (n : ℕ) :
    x ∉ planarHalfspaceExhaustionBox t n := by
  intro hbox
  exact hx hbox.1

/-- Restriction to expanding rectangles converges strongly in `L¹` to
restriction to the corresponding open coordinate halfspace. -/
theorem tendsto_planarBoxRestrict_halfspace
    (u : Lp ℝ 1 (volume : Measure Plane)) (t : ℝ) :
    Tendsto
      (fun n => planarDensitySplice (planarHalfspaceExhaustionBox t n)
        (measurableSet_planarHalfspaceExhaustionBox t n) 0 u)
      atTop
      (𝓝 (planarDensitySplice (planarOpenCoordinateHalfspace t)
        (measurableSet_planarOpenCoordinateHalfspace t) 0 u)) := by
  classical
  let v (n : ℕ) := planarDensitySplice (planarHalfspaceExhaustionBox t n)
    (measurableSet_planarHalfspaceExhaustionBox t n) 0 u
  let w := planarDensitySplice (planarOpenCoordinateHalfspace t)
    (measurableSet_planarOpenCoordinateHalfspace t) 0 u
  have hv : ∀ᵐ x ∂(volume : Measure Plane), ∀ n,
      v n x = if x ∈ planarHalfspaceExhaustionBox t n then u x else 0 := by
    rw [ae_all_iff]
    intro n
    filter_upwards [coeFn_densitySplice (planarHalfspaceExhaustionBox t n)
      (measurableSet_planarHalfspaceExhaustionBox t n) 0 u] with x hx
    rw [hx, Pi.add_apply]
    by_cases hbox : x ∈ planarHalfspaceExhaustionBox t n
    · simp [hbox]
    · simp [hbox]
  have hw : ∀ᵐ x ∂(volume : Measure Plane),
      w x = if x ∈ planarOpenCoordinateHalfspace t then u x else 0 := by
    filter_upwards [coeFn_densitySplice (planarOpenCoordinateHalfspace t)
      (measurableSet_planarOpenCoordinateHalfspace t) 0 u] with x hx
    rw [hx, Pi.add_apply]
    by_cases hhalf : x ∈ planarOpenCoordinateHalfspace t
    · simp [hhalf]
    · simp [hhalf]
  have hsub : ∀ᵐ x ∂(volume : Measure Plane), ∀ n,
      (v n - w) x = v n x - w x := by
    rw [ae_all_iff]
    exact fun n => Lp.coeFn_sub (v n) w
  have hIntegral : Tendsto (fun n => ∫ x, ‖(v n - w) x‖) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun n x => ‖(v n - w) x‖) (f := fun _ => 0) (fun x => ‖u x‖)
      (fun n => (Lp.aestronglyMeasurable (v n - w)).norm)
      (L1.integrable_coeFn u).norm
      (fun n => by
        filter_upwards [hv, hw, hsub] with x hvx hwx hsubx
        rw [hsubx n, hvx n, hwx]
        by_cases hbox : x ∈ planarHalfspaceExhaustionBox t n <;>
          by_cases hhalf : x ∈ planarOpenCoordinateHalfspace t <;>
            simp [hbox, hhalf])
      (by
        filter_upwards [hv, hw, hsub] with x hvx hwx hsubx
        by_cases hhalf : x ∈ planarOpenCoordinateHalfspace t
        · have hmem := eventually_mem_planarHalfspaceExhaustionBox hhalf
          apply tendsto_const_nhds.congr'
          filter_upwards [hmem] with n hn
          rw [hsubx n, hvx n, hwx]
          simp [hn, hhalf]
        · apply tendsto_const_nhds.congr'
          filter_upwards with n
          have hn := not_mem_planarHalfspaceExhaustionBox_of_not_mem hhalf n
          rw [hsubx n, hvx n, hwx]
          simp [hn, hhalf])
    simpa using h
  rw [show (fun n => planarDensitySplice (planarHalfspaceExhaustionBox t n)
      (measurableSet_planarHalfspaceExhaustionBox t n) 0 u) = v from rfl,
    show planarDensitySplice (planarOpenCoordinateHalfspace t)
      (measurableSet_planarOpenCoordinateHalfspace t) 0 u = w from rfl,
    tendsto_iff_norm_sub_tendsto_zero]
  simpa only [L1.norm_eq_integral_norm] using hIntegral

/-- Restriction of a nonnegative planar density to a fixed open coordinate
halfspace has boundary mass controlled by the original variation and `L¹`
mass, uniformly in the threshold. -/
theorem exists_planarHalfspaceRestrict_boundary_mass_le_variation_add_norm
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U) (t : ℝ)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ u x) :
    ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧
      HasPlanarDensityBoundary
        (planarDensitySplice (planarOpenCoordinateHalfspace t)
          (measurableSet_planarOpenCoordinateHalfspace t) 0 u) W ∧
      W.variation.real univ ≤
        9 * U.variation.real univ + 8 * planarBoxTransitionDerivBound * ‖u‖ := by
  let v (n : ℕ) := planarDensitySplice (planarHalfspaceExhaustionBox t n)
    (measurableSet_planarHalfspaceExhaustionBox t n) 0 u
  let B := 9 * U.variation.real univ + 8 * planarBoxTransitionDerivBound * ‖u‖
  have hBox (n : ℕ) :
      ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧
        HasPlanarDensityBoundary (v n) W ∧ W.variation.real univ ≤ B := by
    simpa [v, B, planarHalfspaceExhaustionBox] using
      (exists_planarBoxRestrict_boundary_mass_le_variation_add_norm u U hU
        (a := t) (b := t + (n : ℝ) + 1)
        (c := -((n : ℝ) + 1)) (d := (n : ℝ) + 1)
        (by
          have hn : 0 ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
          linarith)
        (by
          have hn : 0 ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
          linarith) hu)
  choose W hWfin hW hWmass using hBox
  let _ : ∀ n, IsFiniteMeasure (W n).variation := hWfin
  simpa [v, B] using exists_planarBoundaryLimit_of_tendsto
    (tendsto_planarBoxRestrict_halfspace u t) hW hWmass tendsto_const_nhds

end MinMax.FlatTorus
