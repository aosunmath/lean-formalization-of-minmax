import MinMax.FlatTorus.PlanarHalfspaceTrace
import MinMax.FlatTorus.PlanarAffineBoundary
import MinMax.FlatTorus.SpliceParity
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Stable traces on fixed affine halfspaces

Linear isometries transport planar `L¹` densities and their distributional
boundaries without changing either norm.  Aligning the Riesz normal of a
nonzero affine functional with the first coordinate therefore reduces an
arbitrarily oriented halfspace to the fixed coordinate theorem.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

/-- Push both the base point and vector value of a planar vector measure
through a linear isometry. -/
noncomputable def planarLinearIsometryPushVectorMeasure (J : Plane ≃ₗᵢ[ℝ] Plane) :
    VectorMeasure Plane Plane →ₗ[ℝ] VectorMeasure Plane Plane :=
  (VectorMeasure.mapRangeL J.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (VectorMeasure.mapₗ J)

/-- Isometric pushforward transports the variation measure by the base
isometry. -/
theorem variation_planarLinearIsometryPushVectorMeasure
    (J : Plane ≃ₗᵢ[ℝ] Plane) (U : VectorMeasure Plane Plane) :
    (planarLinearIsometryPushVectorMeasure J U).variation = U.variation.map J := by
  let e := J.toMeasurableEquiv
  have he : ∀ s : Set Plane,
      ‖planarLinearIsometryPushVectorMeasure J U s‖ₑ = ‖U.map e s‖ₑ :=
    fun s => J.enorm_map ((U.map e) s)
  have hEq : (planarLinearIsometryPushVectorMeasure J U).variation =
      (U.map e).variation := by
    apply le_antisymm <;> apply VectorMeasure.variation_le_of_forall_enorm_le
    · intro s _
      rw [he]
      exact VectorMeasure.enorm_measure_le_variation _ _
    · intro s _
      rw [← he]
      exact VectorMeasure.enorm_measure_le_variation _ _
  exact hEq.trans e.measurableEmbedding.variation_map

/-- In particular, isometric pushforward preserves total variation mass. -/
theorem variation_planarLinearIsometryPushVectorMeasure_univ
    (J : Plane ≃ₗᵢ[ℝ] Plane) (U : VectorMeasure Plane Plane) :
    (planarLinearIsometryPushVectorMeasure J U).variation.real univ =
      U.variation.real univ := by
  rw [variation_planarLinearIsometryPushVectorMeasure, measureReal_def,
    Measure.map_apply J.continuous.measurable MeasurableSet.univ, preimage_univ]
  rfl

theorem finiteVariation_planarLinearIsometryPushVectorMeasure
    (J : Plane ≃ₗᵢ[ℝ] Plane) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] :
    IsFiniteMeasure (planarLinearIsometryPushVectorMeasure J U).variation := by
  rw [variation_planarLinearIsometryPushVectorMeasure]
  infer_instance

private theorem vectorMeasureOneFormEval_smul_planar (c : ℝ)
    (U : VectorMeasure Plane Plane) (ω : Plane → Plane →L[ℝ] ℝ) :
    vectorMeasureOneFormEval (c • U) ω = c * vectorMeasureOneFormEval U ω := by
  have h (i : Fin 2) : vectorMeasureCoordinate (c • U) i =
      c • vectorMeasureCoordinate U i := by
    apply VectorMeasure.ext
    intro s hs
    simp only [vectorMeasureCoordinate_apply, smul_apply, PiLp.smul_apply]
  simp only [vectorMeasureOneFormEval, h, VectorMeasure.integral_smul_vectorMeasure,
    smul_eq_mul, mul_add]

/-- Evaluation on the simultaneous base-and-range pushforward is evaluation
on the pulled-back one-form. -/
theorem vectorMeasureOneFormEval_planarLinearIsometryPushVectorMeasure
    (J : Plane ≃ₗᵢ[ℝ] Plane) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (ω : Plane → Plane →L[ℝ] ℝ)
    (hω : ContDiff ℝ 1 ω) {A : ℝ} (hA : ∀ x, ‖ω x‖ ≤ A) :
    vectorMeasureOneFormEval (planarLinearIsometryPushVectorMeasure J U) ω =
      vectorMeasureOneFormEval U
        (affinePlanarPullback J.toContinuousLinearEquiv.toContinuousLinearMap 0 ω) := by
  let L := J.toContinuousLinearEquiv.toContinuousLinearMap
  let V := (VectorMeasure.mapRangeL L) U
  obtain ⟨g, hg, hgI, hU, _⟩ := exists_planeVectorMeasure_polar U
  have hLU : U.variation.withDensityᵥ (fun x => L (g x)) = V := by
    apply VectorMeasure.ext
    intro s hs
    rw [withDensityᵥ_apply (L.integrable_comp hgI) hs]
    change (∫ x in s, L (g x) ∂U.variation) = L (U s)
    rw [L.integral_comp_comm hgI.integrableOn, ← withDensityᵥ_apply hgI hs, hU]
  have hMap : planarLinearIsometryPushVectorMeasure J U = V.map J := by
    apply VectorMeasure.ext
    intro s hs
    rw [VectorMeasure.map_apply _ J.continuous.measurable hs]
    change L ((U.map J) s) = L (U (J ⁻¹' s))
    rw [VectorMeasure.map_apply _ J.continuous.measurable hs]
  let _ : IsFiniteMeasure V.variation := by
    rw [← hLU, Measure.variation_withDensityᵥ (L.integrable_comp hgI)]
    exact isFiniteMeasure_withDensity (L.integrable_comp hgI).2.ne
  let α := affinePlanarPullback L 0 ω
  have hα : ContDiff ℝ 1 α := contDiff_affinePlanarPullback L 0 hω
  have hA0 : 0 ≤ A := (norm_nonneg (ω 0)).trans (hA 0)
  have hαA (x : Plane) : ‖α x‖ ≤ A := by
    apply ContinuousLinearMap.opNorm_le_bound _ hA0
    intro v
    change ‖ω (J x + 0) (J v)‖ ≤ A * ‖v‖
    rw [add_zero]
    exact ((ω (J x)).le_opNorm (J v)).trans
      (by rw [J.norm_map]; exact mul_le_mul_of_nonneg_right (hA (J x)) (norm_nonneg v))
  rw [hMap,
    vectorMeasureOneFormEval_map V J.continuous.measurable hω.continuous.measurable hA,
    vectorMeasureOneFormEval_eq_integral_of_density
      (L.continuous.measurable.comp hg) (L.integrable_comp hgI) hLU
      (hω.continuous.measurable.comp J.continuous.measurable) (fun x => hA (J x)),
    vectorMeasureOneFormEval_eq_integral_of_density hg hgI hU hα.continuous.measurable hαA]
  apply integral_congr_ae
  filter_upwards with x
  change ω (J x) (J (g x)) = affinePlanarPullback L 0 ω x (g x)
  change ω (J x) (J (g x)) = ω (L x + 0) (L (g x))
  simp [L]

/-- Pull an `L¹` density through the inverse of a measure-preserving linear
isometry. -/
noncomputable def planarLinearIsometryPullDensity (J : Plane ≃ₗᵢ[ℝ] Plane)
    (u : Lp ℝ 1 (volume : Measure Plane)) : Lp ℝ 1 (volume : Measure Plane) :=
  Lp.compMeasurePreserving J.symm J.symm.measurePreserving u

theorem coeFn_planarLinearIsometryPullDensity (J : Plane ≃ₗᵢ[ℝ] Plane)
    (u : Lp ℝ 1 (volume : Measure Plane)) :
    (⇑(planarLinearIsometryPullDensity J u) : Plane → ℝ) =ᵐ[volume]
      fun x => u (J.symm x) :=
  Lp.coeFn_compMeasurePreserving u J.symm.measurePreserving

@[simp] theorem norm_planarLinearIsometryPullDensity (J : Plane ≃ₗᵢ[ℝ] Plane)
    (u : Lp ℝ 1 (volume : Measure Plane)) :
    ‖planarLinearIsometryPullDensity J u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving u J.symm.measurePreserving

/-- The determinant-signed simultaneous pushforward is the distributional
boundary of the pulled density. -/
theorem hasPlanarDensityBoundary_linearIsometry_comp
    (J : Plane ≃ₗᵢ[ℝ] Plane) (u : Lp ℝ 1 (volume : Measure Plane))
    (U : VectorMeasure Plane Plane) [IsFiniteMeasure U.variation]
    (hU : HasPlanarDensityBoundary u U) :
    HasPlanarDensityBoundary (planarLinearIsometryPullDensity J u)
      (LinearMap.det J.toLinearEquiv.toLinearMap •
        planarLinearIsometryPushVectorMeasure J U) := by
  intro ω hω hωC
  let L := J.toContinuousLinearEquiv.toContinuousLinearMap
  let δ := LinearMap.det J.toLinearEquiv.toLinearMap
  let α := affinePlanarPullback L 0 ω
  have hα : ContDiff ℝ 1 α := contDiff_affinePlanarPullback L 0 hω
  have hαC : HasCompactSupport α := by
    let A : (Plane →L[ℝ] ℝ) → (Plane →L[ℝ] ℝ) := fun m => m.comp L
    have h := (hωC.comp_homeomorph J.toHomeomorph).comp_left (g := A) (by simp [A])
    convert h using 1
    funext x
    apply ContinuousLinearMap.ext
    intro v
    change ω (J x + 0) (J v) = ω (J x) (J v)
    rw [add_zero]
  obtain ⟨A, hA⟩ := hωC.exists_bound_of_continuous hω.continuous
  have hδsq : δ * δ = 1 := by
    rcases det_isometry_eq_one_or_neg_one J with h | h <;> simp [δ, h]
  have hCoe : ∀ᵐ x ∂(volume : Measure Plane),
      planarLinearIsometryPullDensity J u (J x) = u x := by
    have h := J.measurePreserving.quasiMeasurePreserving.ae
      (coeFn_planarLinearIsometryPullDensity J u)
    filter_upwards [h] with x hx
    simpa using hx
  calc
    (∫ x, planarLinearIsometryPullDensity J u x *
        planarExteriorDerivativeCoefficient ω x) =
        ∫ x, planarLinearIsometryPullDensity J u (J x) *
          planarExteriorDerivativeCoefficient ω (J x) := by
      have hmp : MeasurePreserving J.toMeasurableEquiv
          (volume : Measure Plane) volume := J.measurePreserving
      exact (hmp.integral_comp'
        (fun x => planarLinearIsometryPullDensity J u x *
          planarExteriorDerivativeCoefficient ω x)).symm
    _ = ∫ x, u x * planarExteriorDerivativeCoefficient ω (J x) := by
      apply integral_congr_ae
      filter_upwards [hCoe] with x hx
      rw [hx]
    _ = δ * ∫ x, u x * planarExteriorDerivativeCoefficient α x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [planarExteriorDerivativeCoefficient_affinePlanarPullback L 0 x hω]
      change u x * planarExteriorDerivativeCoefficient ω (J x) =
        δ * (u x * (δ * planarExteriorDerivativeCoefficient ω (J x + 0)))
      rw [add_zero]
      symm
      calc
        _ = (δ * δ) * (u x * planarExteriorDerivativeCoefficient ω (J x)) := by ring
        _ = _ := by rw [hδsq, one_mul]
    _ = δ * vectorMeasureOneFormEval U α := by rw [hU α hα hαC]
    _ = vectorMeasureOneFormEval
        (LinearMap.det J.toLinearEquiv.toLinearMap •
          planarLinearIsometryPushVectorMeasure J U) ω := by
      rw [vectorMeasureOneFormEval_smul_planar,
        vectorMeasureOneFormEval_planarLinearIsometryPushVectorMeasure J U ω hω hA]

/-- Signed boundary transport preserves total variation mass. -/
theorem variation_signedPlanarLinearIsometryPushVectorMeasure_univ
    (J : Plane ≃ₗᵢ[ℝ] Plane) (U : VectorMeasure Plane Plane) :
    (LinearMap.det J.toLinearEquiv.toLinearMap •
        planarLinearIsometryPushVectorMeasure J U).variation.real univ =
      U.variation.real univ := by
  rw [VectorMeasure.variation_smul]
  rcases det_isometry_eq_one_or_neg_one J with h | h
  · simpa [h] using variation_planarLinearIsometryPushVectorMeasure_univ J U
  · simpa [h] using variation_planarLinearIsometryPushVectorMeasure_univ J U

theorem finiteVariation_signedPlanarLinearIsometryPushVectorMeasure
    (J : Plane ≃ₗᵢ[ℝ] Plane) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] :
    IsFiniteMeasure
      (LinearMap.det J.toLinearEquiv.toLinearMap •
        planarLinearIsometryPushVectorMeasure J U).variation := by
  let _ : IsFiniteMeasure (planarLinearIsometryPushVectorMeasure J U).variation :=
    finiteVariation_planarLinearIsometryPushVectorMeasure J U
  rw [VectorMeasure.variation_smul]
  infer_instance

/-- The open affine halfspace with nonzero normal `ξ` and threshold `t`. -/
def planarOpenAffineHalfspace (ξ : Plane →L[ℝ] ℝ) (t : ℝ) : Set Plane :=
  {x | t < ξ x}

theorem measurableSet_planarOpenAffineHalfspace (ξ : Plane →L[ℝ] ℝ) (t : ℝ) :
    MeasurableSet (planarOpenAffineHalfspace ξ t) := by
  unfold planarOpenAffineHalfspace
  measurability

private theorem exists_affineFunctional_coordinate_isometry
    (ξ : Plane →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
    ∃ (J : Plane ≃ₗᵢ[ℝ] Plane) (r : ℝ), 0 < r ∧
      ∀ x, ξ (J.symm x) = r * x 0 := by
  let v : Plane := (InnerProductSpace.toDual ℝ Plane).symm ξ
  have hv : v ≠ 0 := by
    intro hv
    apply hξ
    have h := congrArg (InnerProductSpace.toDual ℝ Plane) hv
    simpa [v] using h
  obtain ⟨J, hJ⟩ := exists_linearIsometryEquiv_map_planarVelocity hv
  refine ⟨J, ‖v‖, norm_pos_iff.mpr hv, fun x => ?_⟩
  calc
    ξ (J.symm x) = ⟪v, J.symm x⟫_ℝ :=
      (InnerProductSpace.toDual_symm_apply (x := J.symm x) (y := ξ)).symm
    _ = ⟪J v, x⟫_ℝ := (J.inner_map_eq_flip v x).symm
    _ = ‖v‖ * x 0 := by
      rw [hJ]
      rw [real_inner_smul_left]
      simp [coordinateVector, EuclideanSpace.inner_single_left]

private theorem planarLinearIsometryPullDensity_splice
    (J : Plane ≃ₗᵢ[ℝ] Plane) (S : Set Plane) (hS : MeasurableSet S)
    (u : Lp ℝ 1 (volume : Measure Plane)) :
    planarLinearIsometryPullDensity J (planarDensitySplice S hS 0 u) =
      planarDensitySplice (J.symm ⁻¹' S)
        (hS.preimage J.symm.continuous.measurable) 0
        (planarLinearIsometryPullDensity J u) := by
  apply Lp.ext
  have hOuter := coeFn_planarLinearIsometryPullDensity J
    (planarDensitySplice S hS 0 u)
  have hSource := J.symm.measurePreserving.quasiMeasurePreserving.ae
    (coeFn_densitySplice S hS (0 : Lp ℝ 1 (volume : Measure Plane)) u)
  have hPull := coeFn_planarLinearIsometryPullDensity J u
  have hTarget := coeFn_densitySplice (J.symm ⁻¹' S)
    (hS.preimage J.symm.continuous.measurable)
    (0 : Lp ℝ 1 (volume : Measure Plane)) (planarLinearIsometryPullDensity J u)
  filter_upwards [hOuter, hSource, hPull, hTarget] with x hOuter hSource hPull hTarget
  rw [hOuter, hSource, hTarget]
  by_cases hx : J.symm x ∈ S <;> simp [hx, hPull]

@[simp] private theorem planarLinearIsometryPullDensity_symm_comp
    (J : Plane ≃ₗᵢ[ℝ] Plane) (u : Lp ℝ 1 (volume : Measure Plane)) :
    planarLinearIsometryPullDensity J.symm (planarLinearIsometryPullDensity J u) = u := by
  apply Lp.ext
  have hOuter := coeFn_planarLinearIsometryPullDensity J.symm
    (planarLinearIsometryPullDensity J u)
  have hInner := J.measurePreserving.quasiMeasurePreserving.ae
    (coeFn_planarLinearIsometryPullDensity J u)
  filter_upwards [hOuter, hInner] with x hOuter hInner
  rw [hOuter]
  simpa using hInner

/-- Restriction of a nonnegative planar density to any fixed open affine
halfspace has the same uniform boundary-mass estimate as a coordinate
halfspace. -/
theorem exists_planarAffineHalfspaceRestrict_boundary_mass_le_variation_add_norm
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    (ξ : Plane →L[ℝ] ℝ) (hξ : ξ ≠ 0) (t : ℝ)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ u x) :
    ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧
      HasPlanarDensityBoundary
        (planarDensitySplice (planarOpenAffineHalfspace ξ t)
          (measurableSet_planarOpenAffineHalfspace ξ t) 0 u) W ∧
      W.variation.real univ ≤
        9 * U.variation.real univ + 8 * planarBoxTransitionDerivBound * ‖u‖ := by
  obtain ⟨J, r, hr, hCoord⟩ := exists_affineFunctional_coordinate_isometry ξ hξ
  let uJ := planarLinearIsometryPullDensity J u
  let UJ := LinearMap.det J.toLinearEquiv.toLinearMap •
    planarLinearIsometryPushVectorMeasure J U
  let _ : IsFiniteMeasure UJ.variation :=
    finiteVariation_signedPlanarLinearIsometryPushVectorMeasure J U
  have hUJ : HasPlanarDensityBoundary uJ UJ :=
    hasPlanarDensityBoundary_linearIsometry_comp J u U hU
  have huJ : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ uJ x := by
    have hCoe := coeFn_planarLinearIsometryPullDensity J u
    have hNonneg := J.symm.measurePreserving.quasiMeasurePreserving.ae hu
    filter_upwards [hCoe, hNonneg] with x hCoe hNonneg
    rw [hCoe]
    exact hNonneg
  obtain ⟨WJ, hWJfin, hWJ, hWJmass⟩ :=
    exists_planarHalfspaceRestrict_boundary_mass_le_variation_add_norm
      uJ UJ hUJ (t / r) huJ
  let _ : IsFiniteMeasure WJ.variation := hWJfin
  let vJ := planarDensitySplice (planarOpenCoordinateHalfspace (t / r))
    (measurableSet_planarOpenCoordinateHalfspace (t / r)) 0 uJ
  have hPreimage : J ⁻¹' planarOpenCoordinateHalfspace (t / r) =
      planarOpenAffineHalfspace ξ t := by
    ext x
    change t / r < (J x) 0 ↔ t < ξ x
    have hξx := hCoord (J x)
    simp only [J.symm_apply_apply] at hξx
    rw [hξx]
    simpa only [mul_comm] using (div_lt_iff₀ hr)
  have hDensity : planarLinearIsometryPullDensity J.symm vJ =
      planarDensitySplice (planarOpenAffineHalfspace ξ t)
        (measurableSet_planarOpenAffineHalfspace ξ t) 0 u := by
    calc
      _ = planarDensitySplice (J ⁻¹' planarOpenCoordinateHalfspace (t / r))
          ((measurableSet_planarOpenCoordinateHalfspace (t / r)).preimage
            J.continuous.measurable) 0
          (planarLinearIsometryPullDensity J.symm uJ) :=
        planarLinearIsometryPullDensity_splice J.symm
          (planarOpenCoordinateHalfspace (t / r))
          (measurableSet_planarOpenCoordinateHalfspace (t / r)) uJ
      _ = _ := by
        rw [planarLinearIsometryPullDensity_symm_comp]
        exact densitySplice_congr_set hPreimage
          ((measurableSet_planarOpenCoordinateHalfspace (t / r)).preimage
            J.continuous.measurable)
          (measurableSet_planarOpenAffineHalfspace ξ t) 0 u
  let W := LinearMap.det J.symm.toLinearEquiv.toLinearMap •
    planarLinearIsometryPushVectorMeasure J.symm WJ
  have hWraw : HasPlanarDensityBoundary
      (planarLinearIsometryPullDensity J.symm vJ) W :=
    hasPlanarDensityBoundary_linearIsometry_comp J.symm vJ WJ hWJ
  have hW : HasPlanarDensityBoundary
      (planarDensitySplice (planarOpenAffineHalfspace ξ t)
        (measurableSet_planarOpenAffineHalfspace ξ t) 0 u) W := by
    rw [← hDensity]
    exact hWraw
  refine ⟨W, finiteVariation_signedPlanarLinearIsometryPushVectorMeasure J.symm WJ,
    hW, ?_⟩
  calc
    W.variation.real univ = WJ.variation.real univ :=
      variation_signedPlanarLinearIsometryPushVectorMeasure_univ J.symm WJ
    _ ≤ 9 * UJ.variation.real univ +
        8 * planarBoxTransitionDerivBound * ‖uJ‖ := hWJmass
    _ = 9 * U.variation.real univ +
        8 * planarBoxTransitionDerivBound * ‖u‖ := by
      rw [variation_signedPlanarLinearIsometryPushVectorMeasure_univ,
        norm_planarLinearIsometryPullDensity]

/-- The intersection of a finite list of open affine halfspaces. -/
def planarOpenAffineHalfspaceInter :
    List ((Plane →L[ℝ] ℝ) × ℝ) → Set Plane
  | [] => univ
  | (ξ, t) :: cuts =>
      planarOpenAffineHalfspace ξ t ∩ planarOpenAffineHalfspaceInter cuts

theorem measurableSet_planarOpenAffineHalfspaceInter :
    ∀ cuts : List ((Plane →L[ℝ] ℝ) × ℝ),
      MeasurableSet (planarOpenAffineHalfspaceInter cuts)
  | [] => MeasurableSet.univ
  | (ξ, t) :: cuts =>
      (measurableSet_planarOpenAffineHalfspace ξ t).inter
        (measurableSet_planarOpenAffineHalfspaceInter cuts)

private theorem planarDensitySplice_inter
    (S T : Set Plane) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (u : Lp ℝ 1 (volume : Measure Plane)) :
    planarDensitySplice S hS 0 (planarDensitySplice T hT 0 u) =
      planarDensitySplice (S ∩ T) (hS.inter hT) 0 u := by
  apply Lp.ext
  have hOuter := coeFn_densitySplice S hS
    (0 : Lp ℝ 1 (volume : Measure Plane)) (planarDensitySplice T hT 0 u)
  have hInner := coeFn_densitySplice T hT
    (0 : Lp ℝ 1 (volume : Measure Plane)) u
  have hInter := coeFn_densitySplice (S ∩ T) (hS.inter hT)
    (0 : Lp ℝ 1 (volume : Measure Plane)) u
  filter_upwards [hOuter, hInner, hInter] with x hOuter hInner hInter
  rw [hOuter, hInter]
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT, hInner]

private theorem nonnegative_planarDensitySplice_zero
    (S : Set Plane) (hS : MeasurableSet S)
    (u : Lp ℝ 1 (volume : Measure Plane))
    (hu : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ u x) :
    ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ planarDensitySplice S hS 0 u x := by
  filter_upwards [coeFn_densitySplice S hS
    (0 : Lp ℝ 1 (volume : Measure Plane)) u, hu] with x hx hu
  rw [hx]
  by_cases hmem : x ∈ S <;> simp [hmem, hu]

private theorem norm_planarDensitySplice_zero_le
    (S : Set Plane) (hS : MeasurableSet S)
    (u : Lp ℝ 1 (volume : Measure Plane)) :
    ‖planarDensitySplice S hS 0 u‖ ≤ ‖u‖ := by
  simpa using norm_densitySplice_sub_left_le S hS
    (0 : Lp ℝ 1 (volume : Measure Plane)) u

/-- A finite intersection of fixed affine halfspaces has a boundary estimate
obtained by iterating the one-halfspace bound. -/
theorem exists_planarAffineHalfspaceInterRestrict_boundary_mass_le
    (cuts : List ((Plane →L[ℝ] ℝ) × ℝ))
    (hξ : ∀ q ∈ cuts, q.1 ≠ 0)
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ u x) :
    ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧
      HasPlanarDensityBoundary
        (planarDensitySplice (planarOpenAffineHalfspaceInter cuts)
          (measurableSet_planarOpenAffineHalfspaceInter cuts) 0 u) W ∧
      W.variation.real univ +
          8 * planarBoxTransitionDerivBound *
            ‖planarDensitySplice (planarOpenAffineHalfspaceInter cuts)
              (measurableSet_planarOpenAffineHalfspaceInter cuts) 0 u‖ ≤
        9 ^ cuts.length *
          (U.variation.real univ + 8 * planarBoxTransitionDerivBound * ‖u‖) := by
  induction cuts generalizing u U with
  | nil =>
      refine ⟨U, inferInstance, ?_, ?_⟩
      · simpa [planarOpenAffineHalfspaceInter] using hU
      · simp [planarOpenAffineHalfspaceInter]
  | cons q cuts ih =>
      rcases q with ⟨ξ, t⟩
      have hξHead : ξ ≠ 0 := hξ (ξ, t) (by simp)
      have hξTail : ∀ q ∈ cuts, q.1 ≠ 0 := by
        intro q hq
        exact hξ q (by simp [hq])
      let T := planarOpenAffineHalfspaceInter cuts
      let hT : MeasurableSet T := measurableSet_planarOpenAffineHalfspaceInter cuts
      let v := planarDensitySplice T hT 0 u
      obtain ⟨V, hVfin, hV, hVmass⟩ := ih hξTail u U hU hu
      let _ : IsFiniteMeasure V.variation := hVfin
      have hV' : HasPlanarDensityBoundary v V := by simpa [v, T, hT] using hV
      have hvNonneg : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ v x :=
        nonnegative_planarDensitySplice_zero T hT u hu
      obtain ⟨W, hWfin, hW, hWmass⟩ :=
        exists_planarAffineHalfspaceRestrict_boundary_mass_le_variation_add_norm
          v V hV' ξ hξHead t hvNonneg
      let S := planarOpenAffineHalfspace ξ t
      let hS : MeasurableSet S := measurableSet_planarOpenAffineHalfspace ξ t
      have hRestrict : planarDensitySplice S hS 0 v =
          planarDensitySplice (planarOpenAffineHalfspaceInter ((ξ, t) :: cuts))
            (measurableSet_planarOpenAffineHalfspaceInter ((ξ, t) :: cuts)) 0 u := by
        simpa [S, hS, T, hT, v, planarOpenAffineHalfspaceInter] using
          planarDensitySplice_inter S T hS hT u
      have hW' : HasPlanarDensityBoundary
          (planarDensitySplice (planarOpenAffineHalfspaceInter ((ξ, t) :: cuts))
            (measurableSet_planarOpenAffineHalfspaceInter ((ξ, t) :: cuts)) 0 u) W := by
        rw [← hRestrict]
        simpa [S, hS] using hW
      have hNorm :
          ‖planarDensitySplice
              (planarOpenAffineHalfspaceInter ((ξ, t) :: cuts))
              (measurableSet_planarOpenAffineHalfspaceInter ((ξ, t) :: cuts)) 0 u‖ ≤ ‖v‖ := by
        rw [← hRestrict]
        exact norm_planarDensitySplice_zero_le S hS v
      have hC : 0 ≤ 8 * planarBoxTransitionDerivBound :=
        mul_nonneg (by norm_num) planarBoxTransitionDerivBound_nonneg
      have hStep : W.variation.real univ +
          8 * planarBoxTransitionDerivBound *
            ‖planarDensitySplice
              (planarOpenAffineHalfspaceInter ((ξ, t) :: cuts))
              (measurableSet_planarOpenAffineHalfspaceInter ((ξ, t) :: cuts)) 0 u‖ ≤
          9 * (V.variation.real univ + 8 * planarBoxTransitionDerivBound * ‖v‖) := by
        have hNorm' := mul_le_mul_of_nonneg_left hNorm hC
        have hNonneg : 0 ≤ 8 * planarBoxTransitionDerivBound * ‖v‖ :=
          mul_nonneg hC (norm_nonneg v)
        nlinarith
      refine ⟨W, hWfin, hW', ?_⟩
      calc
        _ ≤ 9 * (V.variation.real univ + 8 * planarBoxTransitionDerivBound * ‖v‖) := hStep
        _ ≤ 9 * (9 ^ cuts.length *
            (U.variation.real univ + 8 * planarBoxTransitionDerivBound * ‖u‖)) :=
          mul_le_mul_of_nonneg_left (by simpa [v, T, hT] using hVmass) (by norm_num)
        _ = 9 ^ ((ξ, t) :: cuts).length *
            (U.variation.real univ + 8 * planarBoxTransitionDerivBound * ‖u‖) := by
          rw [List.length_cons, pow_succ]
          ring

end MinMax.FlatTorus
