import MinMax.FlatTorus.PlanarMetricAreaCurrentContinuity
import MinMax.FlatTorus.QuotientRelativeMetricCurrentContinuity

/-!
# Intrinsic top-degree metric currents in a planar chart

This module introduces a two-dimensional metric-current interface independent
of the torus and quotient presentations.  It proves strong-locality replacement
of either coordinate and expands every locally affine coordinate pair into the
four standard coordinate-pair evaluations.

The remaining step for uniqueness from only the oriented identity pair is the
derived alternation/chain-rule theorem for metric currents, followed by Borel
extension in the coefficient variable.
-/

namespace MinMax.MetricCurrent

open Filter FlatTorus MeasureTheory Set Topology
open scoped NNReal

/-- A finite-mass metric two-current on a metric measurable space.

The fields are the local Ambrosio--Kirchheim axioms used in a planar chart:
trilinearity, simultaneous sequential continuity in the two coordinate tests,
strong locality in either coordinate, and control by a finite measure.  The
mass estimate is asserted when the (possibly unbounded) Lipschitz coefficient
is integrable against the control measure. -/
structure MetricTwoCurrent (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] where
  action : LipschitzTest X → LipschitzTest X → LipschitzTest X → ℝ
  control : FiniteMeasure X
  add_coefficient : ∀ f g π₁ π₂,
    action (f.add g) π₁ π₂ = action f π₁ π₂ + action g π₁ π₂
  smul_coefficient : ∀ c f π₁ π₂,
    action (f.smul c) π₁ π₂ = c * action f π₁ π₂
  add_first : ∀ f π₁ ρ₁ π₂,
    action f (π₁.add ρ₁) π₂ = action f π₁ π₂ + action f ρ₁ π₂
  smul_first : ∀ c f π₁ π₂,
    action f (π₁.smul c) π₂ = c * action f π₁ π₂
  add_second : ∀ f π₁ π₂ ρ₂,
    action f π₁ (π₂.add ρ₂) = action f π₁ π₂ + action f π₁ ρ₂
  smul_second : ∀ c f π₁ π₂,
    action f π₁ (π₂.smul c) = c * action f π₁ π₂
  locality_first : ∀ f π₁ π₂ c (U : Set X), IsOpen U →
    (∀ x ∈ U, π₁ x = c) → (∀ x, f x ≠ 0 → x ∈ U) → action f π₁ π₂ = 0
  locality_second : ∀ f π₁ π₂ c (U : Set X), IsOpen U →
    (∀ x ∈ U, π₂ x = c) → (∀ x, f x ≠ 0 → x ∈ U) → action f π₁ π₂ = 0
  coordinate_continuous : ∀ f (π₁ π₂ : ℕ → LipschitzTest X) π₁lim π₂lim K₁ K₂,
    (∀ n, (π₁ n).lipschitzConstant ≤ K₁) →
    (∀ n, (π₂ n).lipschitzConstant ≤ K₂) →
    (∀ x, Tendsto (fun n => π₁ n x) atTop (𝓝 (π₁lim x))) →
    (∀ x, Tendsto (fun n => π₂ n x) atTop (𝓝 (π₂lim x))) →
    Tendsto (fun n => action f (π₁ n) (π₂ n)) atTop
      (𝓝 (action f π₁lim π₂lim))
  mass_le : ∀ f π₁ π₂,
    Integrable (fun x => |f x|) (control : Measure X) →
    |action f π₁ π₂| ≤
      (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant *
        ∫ x, |f x| ∂(control : Measure X)

/-- The `i`th standard coordinate on the Euclidean plane as a Lipschitz test. -/
noncomputable def planeCoordinate (i : Fin 2) : LipschitzTest Plane where
  toFun := fun x => x i
  lipschitzConstant := ‖EuclideanSpace.proj (𝕜 := ℝ) i‖₊
  lipschitzWith := (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith

@[simp] theorem planeCoordinate_apply (i : Fin 2) (x : Plane) :
    planeCoordinate i x = x i := rfl

/-- An affine scalar coordinate on the plane, built from the two standard
coordinate tests. -/
noncomputable def planeAffineTest (a₀ a₁ c : ℝ) : LipschitzTest Plane :=
  (planeCoordinate 0).smul a₀ |>.add
    ((planeCoordinate 1).smul a₁ |>.add (LipschitzTest.const c))

@[simp] theorem planeAffineTest_apply (a₀ a₁ c : ℝ) (x : Plane) :
    planeAffineTest a₀ a₁ c x = a₀ * x 0 + (a₁ * x 1 + c) := by
  simp [planeAffineTest]

/-- Identity-coordinate integrality data for a planar metric two-current.

This is only the open-chart criterion: it specifies an integrable real
multiplicity which is integer-valued almost everywhere and represents the
oriented identity-coordinate evaluations for coefficients integrable against
the control and after multiplication by the density.  It does not assume a
representation of the current on arbitrary coordinate pairs. -/
structure IntegralPlanarIdentityChart (T : MetricTwoCurrent Plane) where
  multiplicity : Plane → ℝ
  integrable_multiplicity : Integrable multiplicity
  integer_valued : ∀ᵐ x ∂(volume : Measure Plane), ∃ z : ℤ, multiplicity x = z
  identity_action : ∀ f,
    Integrable (fun x => |f x|) (T.control : Measure Plane) →
    Integrable (fun x => multiplicity x * f x) →
    T.action f (planeCoordinate 0) (planeCoordinate 1) =
      ∫ x, multiplicity x * f x

namespace MetricTwoCurrent

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A coordinate which is constant everywhere gives zero action. -/
theorem action_const_first (T : MetricTwoCurrent X) (f π₂ : LipschitzTest X) (c : ℝ) :
    T.action f (LipschitzTest.const c) π₂ = 0 := by
  exact T.locality_first f (LipschitzTest.const c) π₂ c univ isOpen_univ
    (by intro x hx; rfl) (by intro x hx; exact mem_univ x)

/-- A second coordinate which is constant everywhere gives zero action. -/
theorem action_const_second (T : MetricTwoCurrent X) (f π₁ : LipschitzTest X) (c : ℝ) :
    T.action f π₁ (LipschitzTest.const c) = 0 := by
  exact T.locality_second f π₁ (LipschitzTest.const c) c univ isOpen_univ
    (by intro x hx; rfl) (by intro x hx; exact mem_univ x)

/-- Strong locality permits replacement of the first coordinate by a test
which agrees on an open neighbourhood of the nonzero coefficient set. -/
theorem action_eq_of_first_eqOn (T : MetricTwoCurrent X)
    (f π₁ ρ₁ π₂ : LipschitzTest X) {U : Set X} (hU : IsOpen U)
    (hπ : EqOn π₁ ρ₁ U) (hf : ∀ x, f x ≠ 0 → x ∈ U) :
    T.action f π₁ π₂ = T.action f ρ₁ π₂ := by
  have hzero : T.action f (π₁.add (ρ₁.smul (-1))) π₂ = 0 := by
    apply T.locality_first f (π₁.add (ρ₁.smul (-1))) π₂ 0 U hU
    · intro x hx
      simp only [LipschitzTest.coe_add, LipschitzTest.coe_smul]
      rw [hπ hx]
      ring
    · exact hf
  rw [T.add_first, T.smul_first] at hzero
  linarith

/-- Strong locality permits replacement of the second coordinate by a test
which agrees on an open neighbourhood of the nonzero coefficient set. -/
theorem action_eq_of_second_eqOn (T : MetricTwoCurrent X)
    (f π₁ π₂ ρ₂ : LipschitzTest X) {U : Set X} (hU : IsOpen U)
    (hπ : EqOn π₂ ρ₂ U) (hf : ∀ x, f x ≠ 0 → x ∈ U) :
    T.action f π₁ π₂ = T.action f π₁ ρ₂ := by
  have hzero : T.action f π₁ (π₂.add (ρ₂.smul (-1))) = 0 := by
    apply T.locality_second f π₁ (π₂.add (ρ₂.smul (-1))) 0 U hU
    · intro x hx
      simp only [LipschitzTest.coe_add, LipschitzTest.coe_smul]
      rw [hπ hx]
      ring
    · exact hf
  rw [T.add_second, T.smul_second] at hzero
  linarith

/-- Expansion of an affine first coordinate; the translation term vanishes by
strong locality. -/
theorem action_planeAffineTest_first (T : MetricTwoCurrent Plane)
    (f π₂ : LipschitzTest Plane) (a₀ a₁ c : ℝ) :
    T.action f (planeAffineTest a₀ a₁ c) π₂ =
      a₀ * T.action f (planeCoordinate 0) π₂ +
        a₁ * T.action f (planeCoordinate 1) π₂ := by
  rw [planeAffineTest, T.add_first, T.smul_first, T.add_first, T.smul_first,
    T.action_const_first]
  ring

/-- Expansion of an affine second coordinate; the translation term vanishes
by strong locality. -/
theorem action_planeAffineTest_second (T : MetricTwoCurrent Plane)
    (f π₁ : LipschitzTest Plane) (a₀ a₁ c : ℝ) :
    T.action f π₁ (planeAffineTest a₀ a₁ c) =
      a₀ * T.action f π₁ (planeCoordinate 0) +
        a₁ * T.action f π₁ (planeCoordinate 1) := by
  rw [planeAffineTest, T.add_second, T.smul_second, T.add_second, T.smul_second,
    T.action_const_second]
  ring

/-- Every affine coordinate pair expands into the four standard coordinate
pair evaluations.  No alternation theorem is assumed. -/
theorem action_planeAffineTest (T : MetricTwoCurrent Plane)
    (f : LipschitzTest Plane) (a₀ a₁ c b₀ b₁ d : ℝ) :
    T.action f (planeAffineTest a₀ a₁ c) (planeAffineTest b₀ b₁ d) =
      a₀ * b₀ * T.action f (planeCoordinate 0) (planeCoordinate 0) +
      a₀ * b₁ * T.action f (planeCoordinate 0) (planeCoordinate 1) +
      a₁ * b₀ * T.action f (planeCoordinate 1) (planeCoordinate 0) +
      a₁ * b₁ * T.action f (planeCoordinate 1) (planeCoordinate 1) := by
  rw [T.action_planeAffineTest_first, T.action_planeAffineTest_second,
    T.action_planeAffineTest_second]
  ring

/-- Local affine coordinates have the same four-term expansion whenever the
coefficient is supported in the affine chart. -/
theorem action_eq_planeAffineTest_of_eqOn (T : MetricTwoCurrent Plane)
    (f π₁ π₂ : LipschitzTest Plane) (a₀ a₁ c b₀ b₁ d : ℝ)
    {U : Set Plane} (hU : IsOpen U)
    (hπ₁ : EqOn π₁ (planeAffineTest a₀ a₁ c) U)
    (hπ₂ : EqOn π₂ (planeAffineTest b₀ b₁ d) U)
    (hf : ∀ x, f x ≠ 0 → x ∈ U) :
    T.action f π₁ π₂ =
      a₀ * b₀ * T.action f (planeCoordinate 0) (planeCoordinate 0) +
      a₀ * b₁ * T.action f (planeCoordinate 0) (planeCoordinate 1) +
      a₁ * b₀ * T.action f (planeCoordinate 1) (planeCoordinate 0) +
      a₁ * b₁ * T.action f (planeCoordinate 1) (planeCoordinate 1) := by
  rw [T.action_eq_of_first_eqOn f π₁ (planeAffineTest a₀ a₁ c) π₂ hU hπ₁ hf,
    T.action_eq_of_second_eqOn f (planeAffineTest a₀ a₁ c) π₂
      (planeAffineTest b₀ b₁ d) hU hπ₂ hf,
    T.action_planeAffineTest]

/-- Agreement on all four standard coordinate pairs determines the action on
every pair which is locally affine near the nonzero coefficient set. -/
theorem action_eq_of_coordinatePair_eq (T S : MetricTwoCurrent Plane)
    (hPair : ∀ f i j,
      T.action f (planeCoordinate i) (planeCoordinate j) =
        S.action f (planeCoordinate i) (planeCoordinate j))
    (f π₁ π₂ : LipschitzTest Plane) (a₀ a₁ c b₀ b₁ d : ℝ)
    {U : Set Plane} (hU : IsOpen U)
    (hπ₁ : EqOn π₁ (planeAffineTest a₀ a₁ c) U)
    (hπ₂ : EqOn π₂ (planeAffineTest b₀ b₁ d) U)
    (hf : ∀ x, f x ≠ 0 → x ∈ U) :
    T.action f π₁ π₂ = S.action f π₁ π₂ := by
  rw [T.action_eq_planeAffineTest_of_eqOn f π₁ π₂ a₀ a₁ c b₀ b₁ d hU hπ₁ hπ₂ hf,
    S.action_eq_planeAffineTest_of_eqOn f π₁ π₂ a₀ a₁ c b₀ b₁ d hU hπ₁ hπ₂ hf,
    hPair f 0 0, hPair f 0 1, hPair f 1 0, hPair f 1 1]

end MetricTwoCurrent

end MinMax.MetricCurrent
