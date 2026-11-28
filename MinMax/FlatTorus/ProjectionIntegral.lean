import MinMax.FlatTorus.DirectionalWidth
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Directional integration and polygon perimeter

These estimates apply to a finite measure carrying a measurable unit vector
field. A directional inequality can be integrated over unoriented directions
to give the corresponding bound between mass and half-perimeter.
-/

namespace MinMax.FlatTorus

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace LatticePolygon

theorem norm_direction (θ : ℝ) : ‖direction θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  change Real.sqrt (Real.cos θ ^ 2 + Real.sin θ ^ 2) = 1
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

theorem direction_add_pi (θ : ℝ) : direction (θ + Real.pi) = -direction θ := by
  ext i
  fin_cases i
  · exact Real.cos_add_pi θ
  · exact Real.sin_add_pi θ

theorem clockwiseQuarterTurn_direction (θ : ℝ) :
    clockwiseQuarterTurn (direction θ) = direction (θ - Real.pi / 2) := by
  ext i
  fin_cases i
  · change Real.sin θ = Real.cos (θ - Real.pi / 2)
    simp [Real.cos_sub]
  · change -Real.cos θ = Real.sin (θ - Real.pi / 2)
    simp [Real.sin_sub]

variable {basis : LatticeBasis} (P : LatticePolygon basis)

theorem continuous_directionalWidth : Continuous P.directionalWidth :=
  continuous_const.mul P.continuous_support

theorem halfPerimeter_toReal :
    P.halfPerimeter.toReal = ∫ θ in (0 : ℝ)..Real.pi, P.support (direction θ) :=
  ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg Real.pi_pos.le
    fun θ _ => P.support_nonneg (direction θ))

theorem integral_directionalWidth :
    (∫ θ in (0 : ℝ)..Real.pi, P.directionalWidth (direction θ)) = 2 * P.halfPerimeter.toReal := by
  simp only [directionalWidth, intervalIntegral.integral_const_mul, halfPerimeter_toReal]

/-- Quarter-turning all the directions leaves the integral of the widths unchanged. -/
theorem integral_directionalWidth_quarterTurn :
    (∫ θ in (0 : ℝ)..Real.pi, P.directionalWidth (clockwiseQuarterTurn (direction θ))) =
      2 * P.halfPerimeter.toReal := by
  let f : ℝ → ℝ := fun θ => P.directionalWidth (direction θ)
  have hper : Function.Periodic f Real.pi := fun θ => by
    simp [f, directionalWidth, direction_add_pi, P.support_neg]
  rw [← P.integral_directionalWidth]
  simp only [clockwiseQuarterTurn_direction]
  change (∫ θ in (0 : ℝ)..Real.pi, f (θ - Real.pi / 2)) = ∫ θ in (0 : ℝ)..Real.pi, f θ
  rw [intervalIntegral.integral_comp_sub_right]
  simpa only [sub_eq_neg_add, add_zero, zero_add] using hper.intervalIntegral_add_eq
    (-(Real.pi / 2)) 0

end LatticePolygon

open LatticePolygon

variable {X : Type*} [MeasurableSpace X]

/-- Total absolute projection of a vector field onto the given direction. -/
noncomputable def projectionMass (μ : Measure X) (τ : X → Plane) (u : Plane) : ℝ :=
  ∫ x, |⟪u, τ x⟫_ℝ| ∂μ

variable {μ : Measure X} [IsFiniteMeasure μ] {τ : X → Plane}

private theorem integrable_projection_prod (hτ : Measurable τ) (hunit : ∀ x, ‖τ x‖ = 1) :
    Integrable (fun q : ℝ × X => |⟪direction q.1, τ q.2⟫_ℝ|)
      ((volume.restrict (Set.uIoc 0 Real.pi)).prod μ) := by
  let ν : Measure ℝ := volume.restrict (Set.uIoc 0 Real.pi)
  let : IsFiniteMeasure ν := ⟨by simp [ν, Set.uIoc_of_le Real.pi_pos.le, Real.volume_Ioc]⟩
  have hpair : Measurable (fun q : ℝ × X => (direction q.1, τ q.2)) :=
    (continuous_direction.measurable.comp measurable_fst).prodMk (hτ.comp measurable_snd)
  have hinner : Measurable (fun q : ℝ × X => ⟪direction q.1, τ q.2⟫_ℝ) :=
    continuous_inner.measurable.comp hpair
  have habs : Measurable (fun q : ℝ × X => |⟪direction q.1, τ q.2⟫_ℝ|) :=
    (continuous_id.abs.measurable).comp hinner
  refine (integrable_const (μ := ν.prod μ) (1 : ℝ)).mono' habs.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs, abs_abs]
    simpa only [norm_direction, hunit, one_mul] using abs_real_inner_le_norm (direction q.1) (τ q.2)

theorem intervalIntegrable_projectionMass (hτ : Measurable τ) (hunit : ∀ x, ‖τ x‖ = 1) :
    IntervalIntegrable (fun θ => projectionMass μ τ (direction θ)) volume 0 Real.pi := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
  have hp := (integrable_projection_prod (μ := μ) hτ hunit).integral_prod_left
  rw [Set.uIoc_of_le Real.pi_pos.le] at hp
  exact hp

/-- A unit vector has total absolute projection two, so integrating a
unit field's projection mass gives twice its measure. -/
theorem integral_projectionMass (hτ : Measurable τ) (hunit : ∀ x, ‖τ x‖ = 1) :
    (∫ θ in (0 : ℝ)..Real.pi, projectionMass μ τ (direction θ)) = 2 * μ.real Set.univ := by
  change (∫ θ in (0 : ℝ)..Real.pi, ∫ x, |⟪direction θ, τ x⟫_ℝ| ∂μ) =
    2 * μ.real Set.univ
  rw [intervalIntegral_integral_swap (integrable_projection_prod hτ hunit)]
  simp only [integral_abs_inner_direction, hunit, mul_one, integral_const, smul_eq_mul]
  ring

theorem integrable_abs_projection (hτ : Measurable τ) (hunit : ∀ x, ‖τ x‖ = 1) (u : Plane) :
    Integrable (fun x => |⟪u, τ x⟫_ℝ|) μ := by
  have hm : Measurable (fun x => ⟪u, τ x⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable.comp hτ
  have habs : Measurable (fun x => |⟪u, τ x⟫_ℝ|) := continuous_id.abs.measurable.comp hm
  refine (integrable_const ‖u‖).mono' habs.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_abs, hunit, mul_one] using abs_real_inner_le_norm u (τ x)

/-- A bounded sign field gives a signed projection no larger than the
total absolute projection. -/
theorem integral_signed_inner_le_projectionMass (hτ : Measurable τ)
    (hunit : ∀ x, ‖τ x‖ = 1) {σ : X → ℝ} (hσ : Measurable σ)
    (hsign : ∀ x, |σ x| ≤ 1) (u : Plane) :
    (∫ x, σ x * ⟪u, τ x⟫_ℝ ∂μ) ≤ projectionMass μ τ u := by
  let proj : X → ℝ := fun x => ⟪u, τ x⟫_ℝ
  have hm : Measurable proj :=
    (continuous_const.inner continuous_id).measurable.comp hτ
  have hbound (x : X) : |proj x| ≤ ‖u‖ := by
    simpa only [hunit, mul_one] using abs_real_inner_le_norm u (τ x)
  have hsignBound (x : X) : |σ x * proj x| ≤ |proj x| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hsign x) (abs_nonneg (proj x))
  have hsigned : Integrable (fun x => σ x * proj x) μ :=
    (integrable_const ‖u‖).mono' (hσ.mul hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using (hsignBound x).trans (hbound x))
  exact integral_mono hsigned (integrable_abs_projection hτ hunit u)
    (fun x => (le_abs_self (σ x * proj x)).trans (hsignBound x))

variable {basis : LatticeBasis} (P : LatticePolygon basis)

/-- The integrated projection inequality used for the associated polygon. -/
theorem halfPerimeter_le_measure_of_width_le_projection (hτ : Measurable τ)
    (hunit : ∀ x, ‖τ x‖ = 1)
    (hproj : ∀ θ, P.directionalWidth (direction θ) ≤ projectionMass μ τ (direction θ)) :
    P.halfPerimeter ≤ μ Set.univ := by
  have h := intervalIntegral.integral_mono_on Real.pi_pos.le
    ((P.continuous_directionalWidth.comp continuous_direction).intervalIntegrable 0 Real.pi)
    (intervalIntegrable_projectionMass (μ := μ) hτ hunit) (fun θ _ => hproj θ)
  change (∫ θ in (0 : ℝ)..Real.pi, P.directionalWidth (direction θ)) ≤
    ∫ θ in (0 : ℝ)..Real.pi, projectionMass μ τ (direction θ) at h
  rw [P.integral_directionalWidth, integral_projectionMass hτ hunit] at h
  apply (ENNReal.toReal_le_toReal P.halfPerimeter_ne_top (measure_ne_top _ _)).mp
  change P.halfPerimeter.toReal ≤ μ.real Set.univ
  linarith only [h]

/-- The associated polygon estimate from integral pairings for its generators.
The representation hypothesis expresses each generator as the half-homology
of a signed representative on the common unit tangent field. -/
theorem halfPerimeter_le_measure_of_generator_representations (hτ : Measurable τ)
    (hunit : ∀ x, ‖τ x‖ = 1)
    (hrep : ∀ z ∈ P.generators, ∃ σ : X → ℝ, Measurable σ ∧
      (∀ x, |σ x| ≤ 1) ∧
      ∀ u : Plane, 2 * ⟪u, (z : Plane)⟫_ℝ = ∫ x, σ x * ⟪u, τ x⟫_ℝ ∂μ) :
    P.halfPerimeter ≤ μ Set.univ := by
  apply halfPerimeter_le_measure_of_width_le_projection P hτ hunit
  intro θ
  obtain ⟨z, hz, hmax⟩ := P.exists_generator_eq_support (direction θ)
  obtain ⟨σ, hσ, hsign, hp⟩ := hrep z hz
  rw [directionalWidth, hmax, hp]
  exact integral_signed_inner_le_projectionMass hτ hunit hσ hsign (direction θ)

/-- The integrated projection inequality used after slicing a Fourier nodal set. -/
theorem measure_le_halfPerimeter_of_projection_le_width (hτ : Measurable τ)
    (hunit : ∀ x, ‖τ x‖ = 1)
    (hproj : ∀ θ, projectionMass μ τ (direction θ) ≤
      P.directionalWidth (clockwiseQuarterTurn (direction θ))) :
    μ Set.univ ≤ P.halfPerimeter := by
  have hcont : Continuous (fun θ => P.directionalWidth (clockwiseQuarterTurn (direction θ))) := by
    simp only [clockwiseQuarterTurn_direction]
    exact P.continuous_directionalWidth.comp
      (continuous_direction.comp (continuous_id.sub continuous_const))
  have h := intervalIntegral.integral_mono_on Real.pi_pos.le
    (intervalIntegrable_projectionMass (μ := μ) hτ hunit) (hcont.intervalIntegrable 0 Real.pi)
    (fun θ _ => hproj θ)
  rw [integral_projectionMass hτ hunit, P.integral_directionalWidth_quarterTurn] at h
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) P.halfPerimeter_ne_top).mp
  change μ.real Set.univ ≤ P.halfPerimeter.toReal
  linarith only [h]

end MinMax.FlatTorus
