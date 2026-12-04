import MinMax.FlatTorus.TorusRectifiableMetricCurrent

/-!
# Directional control of plane-valued vector measures

The norming direction of each vector-measure value turns sharp scalar bounds
in every unit direction into domination of the full variation measure.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Topology
open MinMax.MetricCurrent
open scoped ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X]

/-- Sharp bounds on every scalar direction of a plane-valued vector measure
imply the same bound for its variation measure. -/
theorem variation_le_of_forall_inner_le
    (U : VectorMeasure X Plane) (μ : Measure X) [IsFiniteMeasure μ]
    (h : ∀ E : Set X, MeasurableSet E → ∀ v : Plane, ‖v‖ ≤ 1 →
      |inner ℝ (U E) v| ≤ μ.real E) :
    U.variation ≤ μ := by
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro E hE
  have hnorm : ‖U E‖ ≤ μ.real E := by
    by_cases hUE : U E = 0
    · simp [hUE]
    · let v : Plane := ‖U E‖⁻¹ • U E
      have hnorm_pos : 0 < ‖U E‖ := norm_pos_iff.mpr hUE
      have hv : ‖v‖ ≤ 1 := by
        simp [v, norm_smul, hnorm_pos.ne']
      have hvBound := h E hE v hv
      have hinner : inner ℝ (U E) v = ‖U E‖ := by
        change inner ℝ (U E) (‖U E‖⁻¹ • U E) = ‖U E‖
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      simpa [hinner, abs_of_nonneg (norm_nonneg _)] using hvBound
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E), ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- A controlling measure dominates vector-measure variation as soon as a
supplied family of unit-Lipschitz metric tests recovers every directional set
evaluation without enlarging the coefficient integral.  On an isometric
chart, the intended tests are McShane extensions of linear coordinates and
Lipschitz approximations of set indicators. -/
theorem variation_le_of_controlling_measure_of_exists_tests
    [PseudoMetricSpace X]
    (T : MetricOneCurrent X) (U : VectorMeasure X Plane) (μ : Measure X)
    [IsFiniteMeasure μ]
    (hμ : ∀ f π : LipschitzTest X, |T.action f π| ≤
      (π.lipschitzConstant : ℝ) * ∫ x, |f x| ∂μ)
    (hTests : ∀ E : Set X, MeasurableSet E → ∀ v : Plane, ‖v‖ ≤ 1 →
      ∃ f π : LipschitzTest X,
        T.action f π = inner ℝ (U E) v ∧
        π.lipschitzConstant ≤ 1 ∧
        (∫ x, |f x| ∂μ) ≤ μ.real E) :
    U.variation ≤ μ := by
  apply variation_le_of_forall_inner_le U μ
  intro E hE v hv
  obtain ⟨f, π, hAction, hπ, hf⟩ := hTests E hE v hv
  rw [← hAction]
  calc
    |T.action f π| ≤ (π.lipschitzConstant : ℝ) * ∫ x, |f x| ∂μ := hμ f π
    _ ≤ 1 * ∫ x, |f x| ∂μ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hπ)
        (integral_nonneg fun _ => abs_nonneg _)
    _ ≤ μ.real E := by simpa using hf

/-- The sequential form used by chart arguments: it is enough to recover each
directional set evaluation as a limit of unit-Lipschitz metric tests whose
coefficient integrals converge to the candidate control of the set. -/
theorem variation_le_of_controlling_measure_of_tendsto_tests
    [PseudoMetricSpace X]
    (T : MetricOneCurrent X) (U : VectorMeasure X Plane) (μ : Measure X)
    [IsFiniteMeasure μ]
    (hμ : ∀ f π : LipschitzTest X, |T.action f π| ≤
      (π.lipschitzConstant : ℝ) * ∫ x, |f x| ∂μ)
    (hTests : ∀ E : Set X, MeasurableSet E → ∀ v : Plane, ‖v‖ ≤ 1 →
      ∃ f π : ℕ → LipschitzTest X,
        (∀ n, (π n).lipschitzConstant ≤ 1) ∧
        Tendsto (fun n => T.action (f n) (π n)) atTop (𝓝 (inner ℝ (U E) v)) ∧
        Tendsto (fun n => ∫ x, |f n x| ∂μ) atTop (𝓝 (μ.real E))) :
    U.variation ≤ μ := by
  apply variation_le_of_forall_inner_le U μ
  intro E hE v hv
  obtain ⟨f, π, hπ, hAction, hIntegral⟩ := hTests E hE v hv
  apply le_of_tendsto_of_tendsto hAction.abs hIntegral
  filter_upwards [] with n
  calc
    |T.action (f n) (π n)| ≤
        ((π n).lipschitzConstant : ℝ) * ∫ x, |f n x| ∂μ := hμ (f n) (π n)
    _ ≤ 1 * ∫ x, |f n x| ∂μ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hπ n)
        (integral_nonneg fun _ => abs_nonneg _)
    _ = ∫ x, |f n x| ∂μ := one_mul _

end MinMax.FlatTorus
