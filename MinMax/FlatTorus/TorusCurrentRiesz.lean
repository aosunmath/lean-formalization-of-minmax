import MinMax.FlatTorus.TorusSmoothCurrent
import MinMax.VolumeSpectrum.SignedRiesz

/-!
# Riesz representation of torus one-currents

Every bounded real functional on continuous one-forms of a flat two-torus is
represented by a unique finite plane-valued vector measure.
-/

namespace MinMax.FlatTorus

open MeasureTheory

set_option maxSynthPendingDepth 4

variable {basis : LatticeBasis}

private noncomputable def coordinateOneForm (i : Fin 2) :
    C(Torus basis, ℝ) →L[ℝ] ContinuousOneForm basis :=
  ContinuousLinearMap.compLeftContinuous ℝ (Torus basis)
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i))

private theorem coordinateOneForm_apply (i : Fin 2) (φ : C(Torus basis, ℝ))
    (x : Torus basis) (w : Plane) : coordinateOneForm i φ x w = φ x * w i := rfl

private theorem oneForm_eq_coordinateOneForm_sum (ω : ContinuousOneForm basis) :
    ω = coordinateOneForm 0 (formComponent 0 ω) +
      coordinateOneForm 1 (formComponent 1 ω) := by
  ext x w
  change ω x w = coordinateOneForm 0 (formComponent 0 ω) x w +
    coordinateOneForm 1 (formComponent 1 ω) x w
  simp only [coordinateOneForm_apply]
  exact oneForm_apply_eq_coordinate_sum (ω x) w

private theorem exists_torusVectorMeasure_representation
    (L : ContinuousOneForm basis →L[ℝ] ℝ) :
    ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
      ∀ ω : ContinuousOneForm basis, vectorMeasureOneFormEval U ω = L ω := by
  let m (i : Fin 2) : SignedMeasure (Torus basis) :=
    signedRiesz (L.comp (coordinateOneForm i))
  let ν := (m 0).variation + (m 1).variation
  let : ∀ i, IsFiniteMeasure (m i).variation := fun i => by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  let : IsFiniteMeasure ν :=
    inferInstanceAs (IsFiniteMeasure ((m 0).variation + (m 1).variation))
  let g (x : Torus basis) : Plane := WithLp.toLp 2 fun i => (m i).rnDeriv ν x
  have hg : Measurable g := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
    (Measurable.of_eval fun i => SignedMeasure.measurable_rnDeriv (m i) ν)
  have hgi : Integrable g ν :=
    Integrable.of_eval_piLp fun i => SignedMeasure.integrable_rnDeriv (m i) ν
  have hmDensity (i : Fin 2) : ν.withDensityᵥ (fun x => g x i) = m i := by
    apply SignedMeasure.withDensityᵥ_rnDeriv_eq
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff,
      SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
    apply Measure.absolutelyContinuous_of_le
    fin_cases i
    · exact Measure.le_add_right le_rfl
    · exact Measure.le_add_left le_rfl
  let U := ν.withDensityᵥ g
  have hU : IsFiniteMeasure U.variation := by
    change IsFiniteMeasure (ν.withDensityᵥ g).variation
    rw [Measure.variation_withDensityᵥ hgi]
    exact isFiniteMeasure_withDensity (hasFiniteIntegral_iff_enorm.mp hgi.2).ne
  have hCoord (i : Fin 2) : vectorMeasureCoordinate U i = m i := by
    apply VectorMeasure.ext
    intro s hs
    rw [vectorMeasureCoordinate_apply]
    change (ν.withDensityᵥ g s) i = m i s
    rw [withDensityᵥ_apply hgi hs,
      eval_integral_piLp (fun j => (hgi.eval_piLp j).integrableOn),
      ← withDensityᵥ_apply (hgi.eval_piLp i) hs, hmDensity i]
  refine ⟨U, hU, fun ω => ?_⟩
  rw [vectorMeasureOneFormEval, hCoord 0, hCoord 1]
  change (∫ᵛ x, formComponent 0 ω x ∂<•m 0) +
      (∫ᵛ x, formComponent 1 ω x ∂<•m 1) = L ω
  rw [show m 0 = signedRiesz (L.comp (coordinateOneForm 0)) from rfl,
    show m 1 = signedRiesz (L.comp (coordinateOneForm 1)) from rfl,
    integral_signedRiesz, integral_signedRiesz]
  change L (coordinateOneForm 0 (formComponent 0 ω)) +
      L (coordinateOneForm 1 (formComponent 1 ω)) = L ω
  rw [← map_add, ← oneForm_eq_coordinateOneForm_sum ω]

/-- A bounded functional on continuous torus one-forms has a unique finite
plane-valued representing measure whose mass is the operator norm. -/
theorem existsUnique_torusVectorMeasure_of_continuousLinearMap
    (L : ContinuousOneForm basis →L[ℝ] ℝ) :
    ∃! U : VectorMeasure (Torus basis) Plane,
      IsFiniteMeasure U.variation ∧ U.variation.real Set.univ = ‖L‖ ∧
        ∀ ω : ContinuousOneForm basis, vectorMeasureOneFormEval U ω = L ω := by
  obtain ⟨U, hU, hEval⟩ := exists_torusVectorMeasure_representation L
  let _ := hU
  have hFun : vectorMeasureOneFormFunctional U = L := ContinuousLinearMap.ext hEval
  have hNorm := (norm_vectorMeasureOneFormFunctional U).symm.trans (congrArg norm hFun)
  refine ⟨U, ⟨hU, hNorm, hEval⟩, ?_⟩
  intro V hV
  apply torusVectorMeasure_ext_of_smooth_tests
  intro ω _
  rw [hV.2.2 ω, hEval ω]

/-- A bounded functional on differentiable periodic one-forms determines a
unique finite vector measure with the same mass. -/
theorem existsUnique_torusVectorMeasure_of_smoothOneFormFunctional
    (L : torusDifferentiableOneForms basis →L[ℝ] ℝ) :
    ∃! U : VectorMeasure (Torus basis) Plane,
      IsFiniteMeasure U.variation ∧ U.variation.real Set.univ = ‖L‖ ∧
        ∀ ω : torusDifferentiableOneForms basis, vectorMeasureOneFormEval U ω.val = L ω := by
  obtain ⟨Λ, hΛ, hNorm⟩ := exists_torusOneFormFunctional_extension L
  obtain ⟨U, ⟨hU, hMass, hEval⟩, _⟩ := existsUnique_torusVectorMeasure_of_continuousLinearMap Λ
  refine ⟨U, ⟨hU, hMass.trans hNorm, fun ω => (hEval ω.val).trans (hΛ ω)⟩, ?_⟩
  intro V hV
  apply torusVectorMeasure_ext_of_smooth_tests
  intro ω hω
  exact (hV.2.2 ⟨ω, hω⟩).trans ((hEval ω).trans (hΛ ⟨ω, hω⟩)).symm

/-- Bounded extensions of a differentiable one-form action are determined
by that action, and their operator norm is unchanged. -/
theorem existsUnique_torusOneFormFunctional_extension
    (L : torusDifferentiableOneForms basis →L[ℝ] ℝ) :
    ∃! Λ : ContinuousOneForm basis →L[ℝ] ℝ,
      ∀ ω : torusDifferentiableOneForms basis, Λ ω = L ω := by
  obtain ⟨Λ, hΛ, _⟩ := exists_torusOneFormFunctional_extension L
  obtain ⟨U, ⟨_, _, hU⟩, _⟩ := existsUnique_torusVectorMeasure_of_continuousLinearMap Λ
  refine ⟨Λ, hΛ, ?_⟩
  intro Γ hΓ
  obtain ⟨V, ⟨_, _, hV⟩, _⟩ := existsUnique_torusVectorMeasure_of_continuousLinearMap Γ
  have hEq : V = U := torusVectorMeasure_ext_of_smooth_tests fun ω hω => by
    rw [hV, hU]
    exact (hΓ ⟨ω, hω⟩).trans (hΛ ⟨ω, hω⟩).symm
  ext ω
  rw [← hV, ← hU, hEq]

end MinMax.FlatTorus
