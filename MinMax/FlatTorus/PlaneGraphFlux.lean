import MinMax.FlatTorus.ContinuousGraphVariation
import MinMax.FlatTorus.PlanarBoundaryMeasure

/-!
# Graph flux for Euclidean-plane boundary measures

The product-coordinate bound transfers to the orthonormal coordinates used
by plane-valued boundary measures. Each coordinate is handled by testing a
one-form with only that coordinate component.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology

private noncomputable def planeProductCoordinates (i : Fin 2) : (ℝ × ℝ) ≃L[ℝ] Plane :=
  let E := ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.piFinTwo ℝ fun _ => ℝ)).symm.toContinuousLinearEquiv
  if i = 0 then E else (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans E

private theorem planeProductCoordinates_apply (i : Fin 2) (p : ℝ × ℝ) :
    planeProductCoordinates i p i = p.1 ∧ planeProductCoordinates i p (1 - i) = p.2 := by
  fin_cases i <;> simp [planeProductCoordinates, LinearEquiv.piFinTwo]

private theorem planeProductCoordinates_symm_apply (i : Fin 2) (p : Plane) :
    (planeProductCoordinates i).symm p = (p i, p (1 - i)) := by
  obtain ⟨z, rfl⟩ := (planeProductCoordinates i).surjective p
  rw [ContinuousLinearEquiv.symm_apply_apply, (planeProductCoordinates_apply i z).1,
    (planeProductCoordinates_apply i z).2]

private theorem planeProductCoordinates_vertical (i : Fin 2) :
    planeProductCoordinates i (0, 1) = coordinateVector (1 - i) := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [planeProductCoordinates, LinearEquiv.piFinTwo, coordinateVector]

private theorem measurePreserving_planeProductCoordinates (i : Fin 2) :
    MeasurePreserving (planeProductCoordinates i) volume volume := by
  let e : (ℝ × ℝ) ≃ᵐ Plane :=
    (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he : MeasurePreserving e (volume : Measure (ℝ × ℝ)) volume :=
    (PiLp.volume_preserving_toLp (ι := Fin 2)).comp (volume_preserving_piFinTwo (fun _ => ℝ)).symm
  fin_cases i
  · exact he
  · exact he.comp Measure.measurePreserving_swap

private theorem integral_vectorMeasureCoordinate_eq_planar_derivative
    (u : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane)
    (hW : HasPlanarDensityBoundary u W) (i : Fin 2) (ψ : Plane → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hC : HasCompactSupport ψ) :
    (∫ᵛ p, ψ p ∂<•vectorMeasureCoordinate W i) =
      (if i = 0 then -1 else 1) * ∫ p, u p * fderiv ℝ ψ p (coordinateVector (1 - i)) := by
  let π : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  let ω (p : Plane) : Plane →L[ℝ] ℝ := ψ p • π
  have hω : ContDiff ℝ 1 ω := hψ.smul contDiff_const
  have hωC : HasCompactSupport ω := hC.comp_left (g := fun a : ℝ => a • π) (zero_smul _ _)
  have hd (p : Plane) : fderiv ℝ ω p = (fderiv ℝ ψ p).smulRight π :=
    ((hψ.differentiable one_ne_zero p).hasFDerivAt.smul_const π).fderiv
  have hCurl (p : Plane) : planarExteriorDerivativeCoefficient ω p =
      (if i = 0 then -1 else 1) * fderiv ℝ ψ p (coordinateVector (1 - i)) := by
    rw [planarExteriorDerivativeCoefficient, hd]
    fin_cases i <;> simp [π, coordinateVector]
  have hEval : vectorMeasureOneFormEval W ω = ∫ᵛ p, ψ p ∂<•vectorMeasureCoordinate W i := by
    rw [vectorMeasureOneFormEval]
    fin_cases i <;> simp [ω, π, coordinateVector, VectorMeasure.integral_zero]
  rw [← hEval, ← hW ω hω hωC]
  simp_rw [hCurl, mul_left_comm (u _), integral_const_mul]

set_option maxHeartbeats 1600000 in
/-- The coordinate variation of a planar boundary with density in `[0, 1]`,
restricted to a graph over that coordinate and projected to the base,
is bounded by Lebesgue length. -/
theorem variation_map_restrict_planeGraph_le_volume_of_boundary
    (u : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane)
    (hW : HasPlanarDensityBoundary u W) (f : Plane → ℝ) (hf : Measurable f)
    (hLo : ∀ p, 0 ≤ f p) (hHi : ∀ p, f p ≤ 1) (hu : u =ᵐ[volume] f)
    (i : Fin 2) (g : ℝ → ℝ) (hg : Continuous g) :
    (((vectorMeasureCoordinate W i).restrict {p : Plane | p (1 - i) = g (p i)}).map
      (fun p => p i)).variation ≤ volume := by
  classical
  let e := planeProductCoordinates i
  let F : ℝ × ℝ → ℝ := f ∘ e
  let C := vectorMeasureCoordinate W i
  let V : SignedMeasure (ℝ × ℝ) := C.map e.symm
  let D : SignedMeasure (ℝ × ℝ) := if i = 0 then -V else V
  have hE : MeasurePreserving e volume volume := measurePreserving_planeProductCoordinates i
  have hD (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψC : HasCompactSupport ψ) :
      (∫ᵛ p, ψ p ∂<•D) = ∫ p, F p * fderiv ℝ ψ p (0, 1) := by
    let φ : Plane → ℝ := ψ ∘ e.symm
    have hφ : ContDiff ℝ 1 φ := hψ.comp e.symm.contDiff
    have hφC : HasCompactSupport φ := hψC.comp_homeomorph e.symm.toHomeomorph
    have hMap : (∫ᵛ p, ψ p ∂<•V) = ∫ᵛ p, φ p ∂<•C :=
      e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map_vectorMeasure
    have hDeriv (p : ℝ × ℝ) : fderiv ℝ φ (e p) (coordinateVector (1 - i)) = fderiv ℝ ψ p (0, 1) := by
      have hp := ((hψ.differentiable one_ne_zero (e.symm (e p))).hasFDerivAt.comp
        (e p) e.symm.hasFDerivAt).fderiv
      rw [← planeProductCoordinates_vertical i]
      change fderiv ℝ φ (e p) (e (0, 1)) = _
      rw [show fderiv ℝ φ (e p) = (fderiv ℝ ψ p).comp e.symm.toContinuousLinearMap from by
        simpa only [e.symm_apply_apply] using hp]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
    have hChange : (∫ p, u p * fderiv ℝ φ p (coordinateVector (1 - i))) =
        ∫ p, F p * fderiv ℝ ψ p (0, 1) := by
      rw [← hE.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun p : Plane => u p * fderiv ℝ φ p (coordinateVector (1 - i)))]
      apply integral_congr_ae
      filter_upwards [hE.quasiMeasurePreserving.ae hu] with p hp
      rw [hDeriv p, hp]
      rfl
    have hSign : (∫ᵛ p, ψ p ∂<•V) =
        (if i = 0 then -1 else 1) * ∫ p, F p * fderiv ℝ ψ p (0, 1) := by
      rw [hMap, integral_vectorMeasureCoordinate_eq_planar_derivative u W hW i φ hφ hφC, hChange]
    by_cases hi : i = 0
    · simp [D, hi, VectorMeasure.integral_neg_vectorMeasure, hSign]
    · simpa only [D, ite_eq_right hi, one_mul] using hSign
  have hBound := variation_map_restrict_continuousGraph_le_volume_of_verticalBoundary F
    (hf.comp e.continuous.measurable) (fun p => hLo (e p)) (fun p => hHi (e p)) D hD g hg
  let G := {p : ℝ × ℝ | p.2 = g p.1}
  let S := {p : Plane | p (1 - i) = g (p i)}
  have hG : MeasurableSet G := (isClosed_eq continuous_snd (hg.comp continuous_fst)).measurableSet
  have hS : MeasurableSet S := by
    have hPre : S = e.symm ⁻¹' G := by ext p; simp [S, G, e, planeProductCoordinates_symm_apply]
    exact hPre ▸ hG.preimage e.symm.continuous.measurable
  have hEq : (V.restrict G).map Prod.fst = (C.restrict S).map (fun p : Plane => p i) := by
    apply VectorMeasure.ext
    intro B hB
    let L : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    have hMeas : Measurable (fun p : Plane => p i) := L.continuous.measurable
    rw [VectorMeasure.map_apply _ measurable_fst hB, VectorMeasure.map_apply _ hMeas hB,
      VectorMeasure.restrict_apply _ hG (hB.preimage measurable_fst),
      VectorMeasure.restrict_apply _ hS (hB.preimage hMeas)]
    dsimp only [V]
    rw [VectorMeasure.map_apply _ e.symm.continuous.measurable ((hB.preimage measurable_fst).inter hG)]
    congr 1
    ext p
    simp [e, S, G, planeProductCoordinates_symm_apply]
  change ((D.restrict G).map Prod.fst).variation ≤ volume at hBound
  by_cases hi : i = 0
  · have hNeg : ((-V.restrict G).map Prod.fst) = -((V.restrict G).map Prod.fst) := by
      apply VectorMeasure.ext
      intro B hB
      rw [VectorMeasure.map_apply _ measurable_fst hB, neg_apply,
        neg_apply, VectorMeasure.map_apply _ measurable_fst hB]
    simpa only [D, ite_eq_left hi, VectorMeasure.restrict_neg, hNeg,
      VectorMeasure.variation_neg, hEq] using hBound
  · simpa only [D, ite_eq_right hi, hEq] using hBound

end MinMax.FlatTorus
