import MinMax.FlatTorus.PlanarTopDegreeCurrent
import MinMax.FlatTorus.QuotientMetricAreaActions
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Transport of metric two-currents to affine torus quotients

This module supplies the quotient-side functoriality of the independent
`MetricTwoCurrent` interface.  A Lipschitz pushforward to a compact target is
again a metric two-current, controlled by the mapped source control multiplied
by the square of the map's Lipschitz constant.  The composite plane-to-quotient
projection is one-Lipschitz, so regular planar sheets incur no control loss.

No representation theorem for planar metric two-currents is assumed here.
Instead, an `IntegralPlanarIdentityChart` is transported once it has been
produced, and its determinant pairing is identified on every regular sheet
where quotient tests pull back to the standard planar coordinates.
-/

namespace MinMax.MetricCurrent

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

private theorem integrable_abs_lipschitzTest_comp
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (μ : FiniteMeasure X) (f : LipschitzTest Y) (φ : X → Y)
    (hφ : Continuous φ) :
    Integrable (fun x => |f (φ x)|) (μ : Measure X) := by
  let g : C(Y, ℝ) := ⟨fun y => |f y|, f.lipschitzWith.continuous.abs⟩
  let gb : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact g
  have hMap : Integrable (fun y => |f y|) (μ.map φ : Measure Y) := by
    convert gb.integrable (μ := (μ.map φ : Measure Y)) using 1
    funext y
    rfl
  exact hMap.comp_measurable hφ.measurable

namespace LipschitzTest

/-- Pulling back a constant test gives the same constant test. -/
@[simp] theorem const_comp
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (c : ℝ) (φ : X → Y) {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    (const c).comp φ hφ = const c := by
  simp [LipschitzTest.comp, LipschitzTest.const, Function.comp_def]

end LipschitzTest

namespace MetricTwoCurrent

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Push a finite-mass metric two-current through a Lipschitz map.

The two coordinate slots account for the square of the Lipschitz constant in
the mapped control measure. -/
noncomputable def pushforward (T : MetricTwoCurrent X) (φ : X → Y)
    {K : ℝ≥0} (hφ : LipschitzWith K φ) : MetricTwoCurrent Y where
  action f π₁ π₂ :=
    T.action (f.comp φ hφ) (π₁.comp φ hφ) (π₂.comp φ hφ)
  control := (K * K) • T.control.map φ
  add_coefficient := by
    intro f g π₁ π₂
    rw [LipschitzTest.add_comp, T.add_coefficient]
  smul_coefficient := by
    intro c f π₁ π₂
    rw [LipschitzTest.smul_comp, T.smul_coefficient]
  add_first := by
    intro f π₁ ρ₁ π₂
    rw [LipschitzTest.add_comp, T.add_first]
  smul_first := by
    intro c f π₁ π₂
    rw [LipschitzTest.smul_comp, T.smul_first]
  add_second := by
    intro f π₁ π₂ ρ₂
    rw [LipschitzTest.add_comp, T.add_second]
  smul_second := by
    intro c f π₁ π₂
    rw [LipschitzTest.smul_comp, T.smul_second]
  locality_first := by
    intro f π₁ π₂ c U hU hπ hf
    exact T.locality_first (f.comp φ hφ) (π₁.comp φ hφ) (π₂.comp φ hφ)
      c (φ ⁻¹' U) (hφ.continuous.isOpen_preimage U hU)
      (fun x hx => hπ (φ x) hx) (fun x hx => hf (φ x) hx)
  locality_second := by
    intro f π₁ π₂ c U hU hπ hf
    exact T.locality_second (f.comp φ hφ) (π₁.comp φ hφ) (π₂.comp φ hφ)
      c (φ ⁻¹' U) (hφ.continuous.isOpen_preimage U hU)
      (fun x hx => hπ (φ x) hx) (fun x hx => hf (φ x) hx)
  coordinate_continuous := by
    intro f π₁ π₂ π₁lim π₂lim K₁ K₂ hK₁ hK₂ hπ₁ hπ₂
    apply T.coordinate_continuous (f.comp φ hφ)
      (fun n => (π₁ n).comp φ hφ) (fun n => (π₂ n).comp φ hφ)
      (π₁lim.comp φ hφ) (π₂lim.comp φ hφ) (K₁ * K) (K₂ * K)
    · intro n
      change (π₁ n).lipschitzConstant * K ≤ K₁ * K
      simpa only [mul_comm] using mul_le_mul_right (hK₁ n) K
    · intro n
      change (π₂ n).lipschitzConstant * K ≤ K₂ * K
      simpa only [mul_comm] using mul_le_mul_right (hK₂ n) K
    · intro x
      exact hπ₁ (φ x)
    · intro x
      exact hπ₂ (φ x)
  mass_le := by
    intro f π₁ π₂ hf
    by_cases hK : K = 0
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x : X, (π₁.comp φ hφ) x = c := by
        by_cases hX : Nonempty X
        · obtain ⟨x₀⟩ := hX
          refine ⟨π₁ (φ x₀), fun x => dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
          change dist (π₁ (φ x)) (π₁ (φ x₀)) ≤ 0
          simpa only [hK, mul_zero, NNReal.coe_zero, zero_mul, Function.comp_apply] using
            (π₁.lipschitzWith.comp hφ).dist_le_mul x x₀
        · exact ⟨0, fun x => (hX ⟨x⟩).elim⟩
      rw [T.locality_first (f.comp φ hφ) (π₁.comp φ hφ) (π₂.comp φ hφ) c univ isOpen_univ
        (fun x _ => hc x) (fun _ _ => mem_univ _), abs_zero]
      positivity
    have hScale : (↑(K * K) : ℝ≥0∞) ≠ 0 := by exact_mod_cast mul_ne_zero hK hK
    rw [FiniteMeasure.toMeasure_smul] at hf
    change Integrable _ ((↑(K * K) : ℝ≥0∞) • (T.control.map φ : Measure Y)) at hf
    have hMapped := (integrable_smul_measure hScale ENNReal.coe_ne_top).mp hf
    have hComp : Integrable (fun x => |f (φ x)|) (T.control : Measure X) :=
      hMapped.comp_measurable hφ.continuous.measurable
    have hmap :
        ∫ y, |f y| ∂(T.control.map φ : Measure Y) =
          ∫ x, |f (φ x)| ∂(T.control : Measure X) := by
      rw [FiniteMeasure.toMeasure_map]
      exact integral_map_of_stronglyMeasurable hφ.continuous.measurable
        f.lipschitzWith.continuous.abs.stronglyMeasurable
    calc
      |T.action (f.comp φ hφ) (π₁.comp φ hφ) (π₂.comp φ hφ)| ≤
          ((π₁.comp φ hφ).lipschitzConstant : ℝ) *
            (π₂.comp φ hφ).lipschitzConstant *
              ∫ x, |(f.comp φ hφ) x| ∂(T.control : Measure X) :=
        T.mass_le (f.comp φ hφ) (π₁.comp φ hφ) (π₂.comp φ hφ) hComp
      _ = (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant *
          ∫ y, |f y| ∂(((K * K) • T.control.map φ : FiniteMeasure Y) : Measure Y) := by
        simp only [LipschitzTest.comp, Function.comp_apply, NNReal.coe_mul,
          FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
          NNReal.smul_def, smul_eq_mul]
        rw [hmap]
        ring

/-- The pushforward action is evaluation on the three pulled-back tests. -/
@[simp] theorem pushforward_action (T : MetricTwoCurrent X) (φ : X → Y)
    {K : ℝ≥0} (hφ : LipschitzWith K φ) (f π₁ π₂ : LipschitzTest Y) :
    (T.pushforward φ hφ).action f π₁ π₂ =
      T.action (f.comp φ hφ) (π₁.comp φ hφ) (π₂.comp φ hφ) := rfl

/-- The pushforward control is the squared Lipschitz factor times the mapped
source control on every measurable set. -/
theorem pushforward_control_apply (T : MetricTwoCurrent X) (φ : X → Y)
    {K : ℝ≥0} (hφ : LipschitzWith K φ) {s : Set Y} (hs : MeasurableSet s) :
    ((T.pushforward φ hφ).control : Measure Y) s =
      (K : ℝ≥0∞) * K * (T.control : Measure X) (φ ⁻¹' s) := by
  simp [pushforward, FiniteMeasure.toMeasure_smul, Measure.smul_apply,
    FiniteMeasure.toMeasure_map, Measure.map_apply hφ.continuous.measurable hs]

/-- A one-Lipschitz pushforward maps the control measure without loss. -/
theorem pushforward_one_control_apply (T : MetricTwoCurrent X) (φ : X → Y)
    (hφ : LipschitzWith 1 φ) {s : Set Y} (hs : MeasurableSet s) :
    ((T.pushforward φ hφ).control : Measure Y) s =
      (T.control : Measure X) (φ ⁻¹' s) := by
  simpa using T.pushforward_control_apply φ hφ hs

/-- A one-Lipschitz pushforward preserves the total amount of its chosen
control measure. -/
theorem pushforward_one_control_univ (T : MetricTwoCurrent X) (φ : X → Y)
    (hφ : LipschitzWith 1 φ) :
    ((T.pushforward φ hφ).control : Measure Y) univ =
      (T.control : Measure X) univ := by
  simpa using T.pushforward_one_control_apply φ hφ MeasurableSet.univ

/-- The intrinsic boundary action of a metric two-current on a Lipschitz test
pair. -/
def boundaryAction (T : MetricTwoCurrent X) (f π : LipschitzTest X) : ℝ :=
  T.action (LipschitzTest.const 1) f π

/-- Boundary action commutes with Lipschitz pushforward. -/
theorem pushforward_boundaryAction (T : MetricTwoCurrent X) (φ : X → Y)
    {K : ℝ≥0} (hφ : LipschitzWith K φ) (f π : LipschitzTest Y) :
    (T.pushforward φ hφ).boundaryAction f π =
      T.boundaryAction (f.comp φ hφ) (π.comp φ hφ) := by
  simp [boundaryAction]

/-- If a metric one-current represents the source boundary action, its
pushforward represents the boundary action of the pushed two-current. -/
theorem pushforward_boundary_eq (T : MetricTwoCurrent X) (B : MetricOneCurrent X)
    [CompactSpace Y]
    (hB : ∀ f π, T.boundaryAction f π = B.action f π)
    (φ : X → Y) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (f π : LipschitzTest Y) :
    (T.pushforward φ hφ).boundaryAction f π =
      (B.pushforward φ hφ).action f π := by
  rw [T.pushforward_boundaryAction φ hφ, hB]
  rfl

end MetricTwoCurrent

namespace IntegralPlanarIdentityChart

open FlatTorus

variable {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The determinant pairing of an integral planar identity chart transports
through a one-Lipschitz regular sheet whenever the target coordinate tests
pull back to the standard coordinates near the coefficient support. -/
theorem pushforward_action_of_eqOn {T : MetricTwoCurrent Plane}
    (hT : IntegralPlanarIdentityChart T) (φ : Plane → Y)
    (hφ : LipschitzWith 1 φ) (f p₀ p₁ : LipschitzTest Y)
    {U : Set Plane} (hU : IsOpen U)
    (hp₀ : EqOn (p₀.comp φ hφ) (planeCoordinate 0) U)
    (hp₁ : EqOn (p₁.comp φ hφ) (planeCoordinate 1) U)
    (hf : ∀ x, f (φ x) ≠ 0 → x ∈ U)
    (hInt : Integrable (fun x => hT.multiplicity x * f (φ x))) :
    (T.pushforward φ hφ).action f p₀ p₁ =
      ∫ x, hT.multiplicity x * f (φ x) := by
  rw [MetricTwoCurrent.pushforward_action]
  rw [T.action_eq_of_first_eqOn (f.comp φ hφ) (p₀.comp φ hφ)
    (planeCoordinate 0) (p₁.comp φ hφ) hU hp₀ hf]
  rw [T.action_eq_of_second_eqOn (f.comp φ hφ) (planeCoordinate 0)
    (p₁.comp φ hφ) (planeCoordinate 1) hU hp₁ hf]
  simpa only [LipschitzTest.coe_comp, Function.comp_apply] using
    hT.identity_action (f.comp φ hφ)
      (integrable_abs_lipschitzTest_comp T.control f φ hφ.continuous) hInt

end IntegralPlanarIdentityChart

end MinMax.MetricCurrent

namespace MinMax.FlatTorus

open MinMax.MetricCurrent
open MeasureTheory Set

variable {basis : LatticeBasis}

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

/-- The composite covering/orbit projection from the plane to the compact
affine torus quotient is one-Lipschitz. -/
theorem lipschitzWith_planarOrbitProjection :
    letI := A.torusMulAction
    letI := A.orbitMetric
    LipschitzWith 1
      (fun x : Plane => torusOrbitProjection G basis (x : Torus basis)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  change LipschitzWith 1
    (orbitQuotientProjection G (Torus basis) ∘ fun x : Plane => (x : Torus basis))
  simpa only [one_mul] using
    A.lipschitzWith_orbitProjection.comp (lipschitzWith_torusProjection basis)

/-- Push a planar metric two-current intrinsically to the compact affine torus
quotient. -/
noncomputable def planarQuotientMetricTwoCurrent (T : MetricTwoCurrent Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    MetricTwoCurrent (TorusOrbit G basis) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact T.pushforward
    (fun x : Plane => torusOrbitProjection G basis (x : Torus basis))
    A.lipschitzWith_planarOrbitProjection

/-- The quotient current acts by pulling all tests back through the composite
plane-to-quotient projection. -/
theorem planarQuotientMetricTwoCurrent_action (T : MetricTwoCurrent Plane)
    (f p₀ p₁ :
      letI := A.torusMulAction
      letI := A.orbitMetric
      LipschitzTest (TorusOrbit G basis)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (A.planarQuotientMetricTwoCurrent T).action f p₀ p₁ =
      T.action
        (f.comp (fun x : Plane => torusOrbitProjection G basis (x : Torus basis))
          A.lipschitzWith_planarOrbitProjection)
        (p₀.comp (fun x : Plane => torusOrbitProjection G basis (x : Torus basis))
          A.lipschitzWith_planarOrbitProjection)
        (p₁.comp (fun x : Plane => torusOrbitProjection G basis (x : Torus basis))
          A.lipschitzWith_planarOrbitProjection) := by
  rfl

/-- The quotient transport preserves the total chosen control measure. -/
theorem planarQuotientMetricTwoCurrent_control_univ (T : MetricTwoCurrent Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ((A.planarQuotientMetricTwoCurrent T).control :
      Measure (TorusOrbit G basis)) univ =
        (T.control : Measure Plane) univ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact T.pushforward_one_control_univ _ A.lipschitzWith_planarOrbitProjection

/-- On a regular planar sheet, quotient coordinate extensions recover exactly
the integer identity-chart determinant pairing. -/
theorem planarQuotientMetricTwoCurrent_action_of_eqOn
    {T : MetricTwoCurrent Plane} (hT : IntegralPlanarIdentityChart T)
    (f p₀ p₁ :
      letI := A.torusMulAction
      letI := A.orbitMetric
      LipschitzTest (TorusOrbit G basis))
    {U : Set Plane} (hU : IsOpen U)
    (hp₀ : letI := A.torusMulAction
      letI := A.orbitMetric
      EqOn
        (p₀.comp (fun x : Plane => torusOrbitProjection G basis (x : Torus basis))
          A.lipschitzWith_planarOrbitProjection)
        (planeCoordinate 0) U)
    (hp₁ : letI := A.torusMulAction
      letI := A.orbitMetric
      EqOn
        (p₁.comp (fun x : Plane => torusOrbitProjection G basis (x : Torus basis))
          A.lipschitzWith_planarOrbitProjection)
        (planeCoordinate 1) U)
    (hf : letI := A.torusMulAction
      letI := A.orbitMetric
      ∀ x : Plane,
        f (torusOrbitProjection G basis (x : Torus basis)) ≠ 0 → x ∈ U)
    (hInt : letI := A.torusMulAction
      letI := A.orbitMetric
      Integrable (fun x => hT.multiplicity x *
        f (torusOrbitProjection G basis (x : Torus basis)))) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (A.planarQuotientMetricTwoCurrent T).action f p₀ p₁ =
      ∫ x, hT.multiplicity x *
        f (torusOrbitProjection G basis (x : Torus basis)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact hT.pushforward_action_of_eqOn _ A.lipschitzWith_planarOrbitProjection
    f p₀ p₁ hU hp₀ hp₁ hf hInt

end AffineTorusAction

end MinMax.FlatTorus
