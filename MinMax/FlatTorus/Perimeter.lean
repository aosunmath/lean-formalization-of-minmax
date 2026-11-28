import MinMax.FlatTorus.LatticePolygon
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cauchy perimeter of a lattice polygon

For a convex body symmetric about zero, its directional width is twice its
support function. Integrating the support function over unoriented directions
therefore gives half the Cauchy perimeter. This convention gives twice the
segment length as the full perimeter of a degenerate segment.
-/

namespace MinMax.FlatTorus.LatticePolygon

open scoped ENNReal InnerProductSpace

variable {basis : LatticeBasis} (P : LatticePolygon basis)

/-- The support function evaluated on the direction vector `u`. -/
noncomputable def support (u : Plane) : ℝ :=
  P.generators.sup' P.nonempty_generators fun z => ⟪u, (z : Plane)⟫_ℝ

theorem continuous_support : Continuous P.support := by
  unfold support
  exact Continuous.finset_sup'_apply _ fun _ _ => continuous_id.inner continuous_const

theorem inner_le_support {x : Plane} (hx : x ∈ P.carrier) (u : Plane) :
    ⟪u, x⟫_ℝ ≤ P.support u := by
  refine (mem_convexHull_iff.mp hx) {y | ⟪u, y⟫_ℝ ≤ P.support u} ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact Finset.le_sup' (fun z : lattice basis => ⟪u, (z : Plane)⟫_ℝ) hz
  · intro x hx y hy a b ha hb hab
    change ⟪u, x⟫_ℝ ≤ P.support u at hx
    change ⟪u, y⟫_ℝ ≤ P.support u at hy
    change ⟪u, a • x + b • y⟫_ℝ ≤ P.support u
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc
      a * ⟪u, x⟫_ℝ + b * ⟪u, y⟫_ℝ ≤
          a * P.support u + b * P.support u :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = P.support u := by rw [← add_mul, hab, one_mul]

theorem support_nonneg (u : Plane) : 0 ≤ P.support u := by
  simpa using P.inner_le_support P.zero_mem_carrier u

theorem support_le_of_subset {Q : LatticePolygon basis} (h : P.carrier ⊆ Q.carrier)
    (u : Plane) : P.support u ≤ Q.support u :=
  Finset.sup'_le _ _ fun _ hz => Q.inner_le_support (h (P.mem_carrier_of_mem_generators hz)) u

/-- Unit direction at angle `θ` in radians. -/
noncomputable def direction (θ : ℝ) : Plane :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

theorem continuous_direction : Continuous direction := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

/-- Half the perimeter, defined by the Cauchy integral of the support function. -/
noncomputable def halfPerimeter : ℝ≥0∞ :=
  ENNReal.ofReal (∫ θ in (0 : ℝ)..Real.pi, P.support (direction θ))

theorem halfPerimeter_ne_top : P.halfPerimeter ≠ ⊤ :=
  ENNReal.ofReal_ne_top

theorem halfPerimeter_mono {Q : LatticePolygon basis} (h : P.carrier ⊆ Q.carrier) :
    P.halfPerimeter ≤ Q.halfPerimeter := by
  apply ENNReal.ofReal_le_ofReal
  exact intervalIntegral.integral_mono_on Real.pi_pos.le
    ((P.continuous_support.comp continuous_direction).intervalIntegrable 0 Real.pi)
    ((Q.continuous_support.comp continuous_direction).intervalIntegrable 0 Real.pi)
    (fun θ _ => P.support_le_of_subset h (direction θ))

end MinMax.FlatTorus.LatticePolygon
