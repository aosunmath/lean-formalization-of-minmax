import MinMax.FlatTorus.FourierCurrent
import MinMax.FlatTorus.PlanarTriangleFilling
import MinMax.FlatTorus.QuotientRelativeLipschitzCurrent
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Lipschitz tests for planar top-degree density currents -/

namespace MinMax.MetricCurrent

open Filter FlatTorus MeasureTheory Set Topology
open scoped RealInnerProductSpace NNReal

/-- The coefficient of the wedge of two covectors in the standard orientation. -/
noncomputable def planeWedge (α β : Plane →L[ℝ] ℝ) : ℝ :=
  α (coordinateVector 0) * β (coordinateVector 1) -
    α (coordinateVector 1) * β (coordinateVector 0)

/-- The comass of a wedge is bounded by the product of the covector norms. -/
theorem abs_planeWedge_le (α β : Plane →L[ℝ] ℝ) : |planeWedge α β| ≤ ‖α‖ * ‖β‖ := by
  let v := (InnerProductSpace.toDual ℝ Plane).symm α
  let w := (InnerProductSpace.toDual ℝ Plane).symm β
  have hV (i : Fin 2) : α (coordinateVector i) = v i := by
    calc
      α (coordinateVector i) = ⟪v, coordinateVector i⟫ :=
        InnerProductSpace.toDual_symm_apply.symm
      _ = v i := by rw [coordinateVector, EuclideanSpace.inner_single_right]; simp
  have hW (i : Fin 2) : β (coordinateVector i) = w i := by
    calc
      β (coordinateVector i) = ⟪w, coordinateVector i⟫ :=
        InnerProductSpace.toDual_symm_apply.symm
      _ = w i := by rw [coordinateVector, EuclideanSpace.inner_single_right]; simp
  rw [planeWedge, hV, hV, hW, hW]
  change |parallelogramDet v w| ≤ _
  simpa only [v, w, LinearIsometryEquiv.norm_map] using abs_parallelogramDet_le v w

/-- The top-degree action of a planar density on a coefficient test and
two Lipschitz coordinate tests. -/
noncomputable def planeDensityCurrentAction (u : Plane → ℝ)
    (f π₁ π₂ : LipschitzTest Plane) : ℝ :=
  ∫ x, u x * f x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)

/-- Top-degree density currents have the classical mass estimate on
Lipschitz test tuples, with density given by the absolute multiplicity. -/
theorem abs_planeDensityCurrentAction_le
    (u : Plane → ℝ) (f π₁ π₂ : LipschitzTest Plane)
    (hf : Integrable (fun x => u x * f x)) :
    |planeDensityCurrentAction u f π₁ π₂| ≤
      (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant * ∫ x, |u x * f x| := by
  let K := (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant
  have hBound (x : Plane) :
      |planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)| ≤ K :=
    (abs_planeWedge_le _ _).trans (mul_le_mul
      (norm_fderiv_le_of_lipschitz ℝ π₁.lipschitzWith)
      (norm_fderiv_le_of_lipschitz ℝ π₂.lipschitzWith) (norm_nonneg _) (by positivity))
  rw [planeDensityCurrentAction, ← integral_const_mul]
  calc
    |∫ x, u x * f x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)| =
        ‖∫ x, u x * f x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖u x * f x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, K * |u x * f x| := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hf.abs.const_mul K)
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hBound x) (abs_nonneg _)

/-- The planar top-degree action vanishes if its first coordinate test is
constant on an open neighbourhood of the nonzero coefficient. -/
theorem planeDensityCurrentAction_eq_zero_of_locally_constant
    (u : Plane → ℝ) (f π₁ π₂ : LipschitzTest Plane) {U : Set Plane}
    (hU : IsOpen U) (c : ℝ) (hπ : ∀ x ∈ U, π₁ x = c)
    (hf : ∀ x, f x ≠ 0 → x ∈ U) :
    planeDensityCurrentAction u f π₁ π₂ = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [] with x
  by_cases hfx : f x = 0
  · simp [hfx]
  · have hConst : π₁ =ᶠ[𝓝 x] fun _ => c :=
      (hU.eventually_mem (hf x hfx)).mono fun y hy => hπ y hy
    have hD : fderiv ℝ π₁ x = 0 := hConst.fderiv_eq.trans (fderiv_const_apply c)
    simp [hD, planeWedge]

end MinMax.MetricCurrent
