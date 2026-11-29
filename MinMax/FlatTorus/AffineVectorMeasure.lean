import MinMax.FlatTorus.AffineAreaTrace
import MinMax.FlatTorus.PlaneVectorMeasurePolar

/-!
# Affine transport of torus vector measures

The affine map moves the base point and its linear part moves the vector.
Variation is transported by the base map, and evaluation pulls back the form.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Push a vector measure forward by the affine torus action. -/
noncomputable def pushVectorMeasure (g : G) :
    VectorMeasure (Torus basis) Plane →ₗ[ℝ] VectorMeasure (Torus basis) Plane :=
  (VectorMeasure.mapRangeL (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (VectorMeasure.mapₗ (A.smulHomeomorph g))

theorem pushVectorMeasure_apply (g : G) (U : VectorMeasure (Torus basis) Plane)
    {s : Set (Torus basis)} (hs : MeasurableSet s) :
    A.pushVectorMeasure g U s = A.linear g (U (A.smulHomeomorph g ⁻¹' s)) := by
  change A.linear g ((U.map (A.smulHomeomorph g)) s) = _
  rw [VectorMeasure.map_apply _ (A.smulHomeomorph g).continuous.measurable hs]

theorem pushVectorMeasure_univ (g : G) (U : VectorMeasure (Torus basis) Plane) :
    A.pushVectorMeasure g U univ = A.linear g (U univ) := by
  rw [A.pushVectorMeasure_apply g U MeasurableSet.univ, preimage_univ]

/-- Affine transport of a vector measure preserves its total mass and moves
its variation by the underlying torus homeomorphism. -/
theorem variation_pushVectorMeasure (g : G) (U : VectorMeasure (Torus basis) Plane) :
    (A.pushVectorMeasure g U).variation = U.variation.map (A.smulHomeomorph g) := by
  let e := (A.smulHomeomorph g).toMeasurableEquiv
  have he : ∀ s : Set (Torus basis), ‖A.pushVectorMeasure g U s‖ₑ = ‖U.map e s‖ₑ :=
    fun s => (A.linear g).enorm_map ((U.map e) s)
  have hEq : (A.pushVectorMeasure g U).variation = (U.map e).variation := by
    apply le_antisymm <;> apply VectorMeasure.variation_le_of_forall_enorm_le
    · intro s _
      rw [he]
      exact VectorMeasure.enorm_measure_le_variation _ _
    · intro s _
      rw [← he]
      exact VectorMeasure.enorm_measure_le_variation _ _
  exact hEq.trans e.measurableEmbedding.variation_map

theorem finiteVariation_pushVectorMeasure (g : G) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] : IsFiniteMeasure (A.pushVectorMeasure g U).variation := by
  rw [A.variation_pushVectorMeasure]
  infer_instance

theorem pushVectorMeasure_mul (g h : G) (U : VectorMeasure (Torus basis) Plane) :
    A.pushVectorMeasure (g * h) U = A.pushVectorMeasure g (A.pushVectorMeasure h U) := by
  let _ := A.torusMulAction
  apply VectorMeasure.ext
  intro s hs
  rw [A.pushVectorMeasure_apply (g * h) U hs, A.pushVectorMeasure_apply g _ hs,
    A.pushVectorMeasure_apply h U (hs.preimage (A.smulHomeomorph g).continuous.measurable)]
  rw [map_mul]
  change A.linear g (A.linear h (U ((fun x => (g * h) • x) ⁻¹' s))) =
    A.linear g (A.linear h (U ((fun x => h • x) ⁻¹' ((fun x => g • x) ⁻¹' s))))
  simp only [preimage_preimage, mul_smul]

@[simp] theorem pushVectorMeasure_one (U : VectorMeasure (Torus basis) Plane) :
    A.pushVectorMeasure 1 U = U := by
  let _ := A.torusMulAction
  apply VectorMeasure.ext
  intro s hs
  rw [A.pushVectorMeasure_apply 1 U hs, map_one]
  change U ((fun x => (1 : G) • x) ⁻¹' s) = U s
  simp only [one_smul, preimage_id']

/-- Evaluation on a continuous form after affine transport is evaluation
on its affine pullback. -/
theorem vectorMeasureOneFormEval_pushVectorMeasure (g : G) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (A.pushVectorMeasure g U) ω =
      vectorMeasureOneFormEval U (A.pullbackOneForm g ω) := by
  let e := A.smulHomeomorph g
  let L := (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap
  let V := (VectorMeasure.mapRangeL L) U
  obtain ⟨u, hu, huI, hU, _⟩ := exists_planeVectorMeasure_polar U
  have hLU : U.variation.withDensityᵥ (fun x => L (u x)) = V := by
    apply VectorMeasure.ext
    intro s hs
    rw [withDensityᵥ_apply (L.integrable_comp huI) hs]
    change (∫ x in s, L (u x) ∂U.variation) = L (U s)
    rw [L.integral_comp_comm huI.integrableOn, ← withDensityᵥ_apply huI hs, hU]
  have hMap : A.pushVectorMeasure g U = V.map e := by
    apply VectorMeasure.ext
    intro s hs
    rw [A.pushVectorMeasure_apply g U hs, VectorMeasure.map_apply _ e.continuous.measurable hs]
    rfl
  let _ : IsFiniteMeasure V.variation := by
    rw [← hLU, Measure.variation_withDensityᵥ (L.integrable_comp huI)]
    exact isFiniteMeasure_withDensity (L.integrable_comp huI).2.ne
  rw [hMap, vectorMeasureOneFormEval_map V e.continuous.measurable ω.continuous.measurable ω.norm_coe_le_norm,
    vectorMeasureOneFormEval_eq_integral_of_density (L.continuous.measurable.comp hu) (L.integrable_comp huI)
      hLU (ω.continuous.measurable.comp e.continuous.measurable) (fun x => ω.norm_coe_le_norm (e x)),
    vectorMeasureOneFormEval_eq_integral_of_density hu huI hU
      (A.pullbackOneForm g ω).continuous.measurable (A.pullbackOneForm g ω).norm_coe_le_norm]
  rfl

end MinMax.FlatTorus.AffineTorusAction
