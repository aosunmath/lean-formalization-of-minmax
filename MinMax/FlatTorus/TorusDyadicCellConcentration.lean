import MinMax.FlatTorus.IndicatorMassConcentration
import MinMax.FlatTorus.PlanarDyadicPrefixBoxBound

/-!
# Uniform mass bounds on small projected squares

The maximum of the original variation over depth-`n` cells tends to zero.
The interface allowance for a prefix inside any such cell also tends to zero.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem tendsto_dyadicSide (r : ℝ) :
    Tendsto (fun n : ℕ => r / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  simpa only [← div_eq_mul_inv, inv_pow, mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul r

/-- The largest depth-`n` cell variation, plus a uniform allowance for an
internal dyadic prefix. -/
noncomputable def torusDyadicCellError (μ : Measure (Torus basis)) (o : Plane) (r : ℝ)
    (n : ℕ) : ℝ :=
  haveI : NeZero (4 ^ n) := ⟨by positivity⟩
  (Finset.univ : Finset (Fin (4 ^ n))).sup' Finset.univ_nonempty
    (fun k => μ.real ((fun p : Plane => (p : Torus basis)) '' planarDyadicCell o r n k.val)) +
    (2 * planarBoxRestrictionConstant) * (3 * (r / 2 ^ n))

theorem torusDyadicCellError_nonneg (μ : Measure (Torus basis)) (o : Plane) {r : ℝ}
    (hr : 0 ≤ r) (n : ℕ) : 0 ≤ torusDyadicCellError μ o r n := by
  unfold torusDyadicCellError
  apply add_nonneg
  · let k : Fin (4 ^ n) := ⟨0, by positivity⟩
    let f (i : Fin (4 ^ n)) :=
      μ.real ((fun p : Plane => (p : Torus basis)) '' planarDyadicCell o r n i.val)
    exact Finset.le_sup'_of_le f (Finset.mem_univ k) measureReal_nonneg
  · exact mul_nonneg (mul_nonneg two_pos.le planarBoxRestrictionConstant_nonneg)
      (mul_nonneg (by norm_num) (div_nonneg hr (by positivity)))

theorem torusDyadicCellVariation_add_le_error (μ : Measure (Torus basis)) (o : Plane) (r : ℝ)
    (n k : ℕ) (hk : k < 4 ^ n) :
    μ.real ((fun p : Plane => (p : Torus basis)) '' planarDyadicCell o r n k) +
      (2 * planarBoxRestrictionConstant) * (3 * (r / 2 ^ n)) ≤ torusDyadicCellError μ o r n := by
  unfold torusDyadicCellError
  let f (i : Fin (4 ^ n)) :=
    μ.real ((fun p : Plane => (p : Torus basis)) '' planarDyadicCell o r n i.val)
  exact add_le_add (Finset.le_sup' f (Finset.mem_univ (⟨k, hk⟩ : Fin (4 ^ n)))) le_rfl

/-- For a family with uniformly small mass in small balls, the dyadic
cell errors tend to zero uniformly over the family. -/
theorem eventually_torusDyadicCellError_lt_of_uniform_small_balls {J : Type*}
    (μ : J → Measure (Torus basis))
    (hBalls : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ j q, μ j (ball q δ) < ENNReal.ofReal ε)
    (o : Plane) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j, torusDyadicCellError (μ j) o r n < ε := by
  obtain ⟨δ, hδ, hSmall⟩ := hBalls (ε / 2) (half_pos hε)
  have hSide := tendsto_dyadicSide r
  have hRadius : Tendsto (fun n : ℕ => 2 * (r / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hSide.const_mul 2
  have hInterface : Tendsto (fun n : ℕ =>
      (2 * planarBoxRestrictionConstant) * (3 * (r / (2 : ℝ) ^ n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hSide.const_mul 3).const_mul (2 * planarBoxRestrictionConstant)
  filter_upwards [(tendsto_order.mp hRadius).2 _ hδ,
    (tendsto_order.mp hInterface).2 _ (half_pos hε)] with n hn hInterfaceSmall
  intro j
  let π (p : Plane) := (p : Torus basis)
  have hCells (k : Fin (4 ^ n)) : (μ j).real (π '' planarDyadicCell o r n k.val) ≤ ε / 2 := by
    let c := planarDyadicCellOrigin o r n k.val
    have hSub : π '' planarDyadicCell o r n k.val ⊆ ball (π c) δ := by
      rintro _ ⟨p, hp, rfl⟩
      have hpDist := planarDyadicSquare_subset_closedBall c (r / 2 ^ n) hp
      have hDist := (lipschitzWith_torusProjection basis).dist_le_mul p c
      rw [NNReal.coe_one, one_mul] at hDist
      exact (hDist.trans hpDist).trans_lt hn
    have hMass := (measure_mono hSub).trans (hSmall j (π c)).le
    simpa only [Measure.real_def, ENNReal.toReal_ofReal (half_pos hε).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
  unfold torusDyadicCellError
  refine (add_lt_add_of_le_of_lt (Finset.sup'_le _ _ (fun k _ => hCells k)) hInterfaceSmall).trans_eq ?_
  ring

/-- In the absence of atoms, the cell error tends uniformly to zero as
the depth increases. -/
theorem tendsto_torusDyadicCellError (μ : Measure (Torus basis)) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (o : Plane) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (torusDyadicCellError μ o r) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (torusDyadicCellError_nonneg μ o hr n)
  · intro ε hε
    have hBalls (η : ℝ) (hη : 0 < η) :
        ∃ δ > 0, ∀ (_ : Unit) q, μ (ball q δ) < ENNReal.ofReal η := by
      obtain ⟨δ, hδ, h⟩ := exists_radius_measure_ball_lt μ (ENNReal.ofReal_pos.mpr hη)
      exact ⟨δ, hδ, fun _ => h⟩
    exact (eventually_torusDyadicCellError_lt_of_uniform_small_balls (fun _ : Unit => μ)
      hBalls o r hε).mono fun _ hn => hn ()

end MinMax.FlatTorus
