import MinMax.FlatTorus.PlanarBoundaryMeasure
import MinMax.FlatTorus.TorusFiniteOrientedBoundary
import MinMax.FlatTorus.TorusVectorMeasureMass
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Finite-mass one-form currents on the flat torus

The space of continuously differentiable periodic one-forms carries the
uniform comass norm. Evaluating a vector measure on this space realizes its
total variation as the norm of a bounded linear functional.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

set_option maxSynthPendingDepth 4

variable {basis : LatticeBasis}

/-- Continuously differentiable periodic one-forms with the uniform norm. -/
def torusDifferentiableOneForms (basis : LatticeBasis) : Submodule ℝ (ContinuousOneForm basis) where
  carrier := {ω | ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))}
  zero_mem' := by
    change ContDiff ℝ 1 (fun _ : Plane => (0 : Plane →L[ℝ] ℝ))
    exact contDiff_const
  add_mem' {ω η} hω hη := by
    change ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) at hω
    change ContDiff ℝ 1 (fun p : Plane => η (p : Torus basis)) at hη
    exact hω.add hη
  smul_mem' c ω hω := by
    change ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) at hω
    exact hω.const_smul c

private theorem vectorMeasureOneFormEval_linear
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] :
    (∀ ω η : ContinuousOneForm basis,
      vectorMeasureOneFormEval U (ω + η : ContinuousOneForm basis) =
        vectorMeasureOneFormEval U ω + vectorMeasureOneFormEval U η) ∧
    (∀ (c : ℝ) (ω : ContinuousOneForm basis),
      vectorMeasureOneFormEval U (c • ω : ContinuousOneForm basis) = c * vectorMeasureOneFormEval U ω) := by
  obtain ⟨g, hg, hgI, hU, _⟩ := exists_planeVectorMeasure_polar U
  have hEval (ω : ContinuousOneForm basis) :=
    vectorMeasureOneFormEval_eq_integral_of_density hg hgI hU ω.continuous.measurable ω.norm_coe_le_norm
  have hIntegrable (ω : ContinuousOneForm basis) : Integrable (fun x => ω x (g x)) U.variation := by
    have hMeas : AEStronglyMeasurable (fun x => ω x (g x)) U.variation :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (ω.continuous.aestronglyMeasurable.prodMk hgI.aestronglyMeasurable)
    apply (hgI.norm.const_mul ‖ω‖).mono' hMeas
    exact Eventually.of_forall fun x => ((ω x).le_opNorm (g x)).trans
      (mul_le_mul_of_nonneg_right (ω.norm_coe_le_norm x) (norm_nonneg _))
  constructor
  · intro ω η
    rw [hEval, hEval ω, hEval η, ← integral_add (hIntegrable ω) (hIntegrable η)]
    rfl
  · intro c ω
    rw [hEval, hEval ω]
    exact integral_const_mul c _

/-- A vector measure of finite variation acts continuously on continuous one-forms. -/
noncomputable def vectorMeasureOneFormFunctional
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] :
    ContinuousOneForm basis →L[ℝ] ℝ := by
  let L : ContinuousOneForm basis →ₗ[ℝ] ℝ :=
    { toFun := fun ω => vectorMeasureOneFormEval U ω
      map_add' := (vectorMeasureOneFormEval_linear U).1
      map_smul' := (vectorMeasureOneFormEval_linear U).2 }
  exact L.mkContinuous (U.variation.real univ) fun (ω : ContinuousOneForm basis) => by
    change ‖vectorMeasureOneFormEval U ω‖ ≤ _
    rw [Real.norm_eq_abs, mul_comm]
    exact abs_vectorMeasureOneFormEval_le U ω.continuous.measurable ω.norm_coe_le_norm

@[simp] theorem vectorMeasureOneFormFunctional_apply
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormFunctional U ω = vectorMeasureOneFormEval U ω := rfl

/-- The restriction of a finite vector measure to differentiable one-forms. -/
noncomputable def torusSmoothOneFormFunctional
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] :
    torusDifferentiableOneForms basis →L[ℝ] ℝ :=
  (vectorMeasureOneFormFunctional U).comp (torusDifferentiableOneForms basis).subtypeL

@[simp] theorem torusSmoothOneFormFunctional_apply
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (ω : torusDifferentiableOneForms basis) :
    torusSmoothOneFormFunctional U ω = vectorMeasureOneFormEval U ω.val := rfl

/-- Mass is the uniform-comass operator norm on differentiable one-forms. -/
theorem norm_torusSmoothOneFormFunctional
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] :
    ‖torusSmoothOneFormFunctional U‖ = U.variation.real univ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ measureReal_nonneg
    intro ω
    rw [torusSmoothOneFormFunctional_apply, Real.norm_eq_abs, mul_comm]
    exact abs_vectorMeasureOneFormEval_le U ω.val.continuous.measurable ω.val.norm_coe_le_norm
  · apply torusVectorMeasure_variation_le_of_smooth_tests U
    intro ω hω hω₁
    let test : torusDifferentiableOneForms basis := ⟨ω, hω⟩
    have hBound : ‖test‖ ≤ 1 := (ContinuousMap.norm_le ω zero_le_one).mpr hω₁
    have h := (torusSmoothOneFormFunctional U).le_opNorm test
    rw [torusSmoothOneFormFunctional_apply, Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hBound (norm_nonneg _)).trans_eq (mul_one _))

/-- The mass norm agrees on continuous and differentiable one-forms. -/
theorem norm_vectorMeasureOneFormFunctional
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] :
    ‖vectorMeasureOneFormFunctional U‖ = U.variation.real univ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ measureReal_nonneg
    intro ω
    rw [vectorMeasureOneFormFunctional_apply, Real.norm_eq_abs, mul_comm]
    exact abs_vectorMeasureOneFormEval_le U ω.continuous.measurable ω.norm_coe_le_norm
  · apply torusVectorMeasure_variation_le_of_smooth_tests U
    intro ω _ hω₁
    have hBound : ‖ω‖ ≤ 1 := (ContinuousMap.norm_le ω zero_le_one).mpr hω₁
    have h := (vectorMeasureOneFormFunctional U).le_opNorm ω
    rw [vectorMeasureOneFormFunctional_apply, Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hBound (norm_nonneg _)).trans_eq (mul_one _))

/-- A bounded smooth one-form action extends to continuous one-forms with unchanged mass. -/
theorem exists_torusOneFormFunctional_extension
    (L : torusDifferentiableOneForms basis →L[ℝ] ℝ) :
    ∃ Λ : ContinuousOneForm basis →L[ℝ] ℝ, (∀ ω : torusDifferentiableOneForms basis, Λ ω = L ω) ∧
      ‖Λ‖ = ‖L‖ :=
  exists_extension_norm_eq (torusDifferentiableOneForms basis) L

/-- The distributional endpoint is the action of the continuous extension
on exact one-forms. The derivative of a differentiable test is continuous. -/
theorem hasTorusFiniteOrientedBoundary_iff_oneFormFunctional_exact
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] (d : Torus basis →₀ ℤ) :
    HasTorusFiniteOrientedBoundary U d ↔ ∀ ψ : differentiableTestAlgebra basis,
      vectorMeasureOneFormFunctional U ⟨testDerivative ψ.val, continuous_testDerivative ψ.property⟩ =
        endpointEval ψ.val d :=
  ⟨fun h ψ => h ψ.val ψ.property, fun h ψ hψ => h ⟨ψ, hψ⟩⟩

end MinMax.FlatTorus
