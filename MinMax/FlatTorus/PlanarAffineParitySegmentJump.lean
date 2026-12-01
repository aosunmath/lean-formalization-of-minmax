import Mathlib.Analysis.Complex.OperatorNorm
import MinMax.FlatTorus.PlanarAffineBoundary
import MinMax.FlatTorus.PlanarIntegerParitySegmentJump

/-! # Integer parity jumps in rotated planar coordinates -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology

local notation "Form" => Plane → Plane →L[ℝ] ℝ

private noncomputable def chart (L : Plane ≃ₗᵢ[ℝ] Plane) (p : Plane) : Plane ≃ₜ Plane :=
  L.toHomeomorph.trans (Homeomorph.addLeft p)

private theorem chart_apply (L : Plane ≃ₗᵢ[ℝ] Plane) (p x : Plane) : chart L p x = L x + p :=
  add_comm _ _

private theorem measurePreserving_chart (L : Plane ≃ₗᵢ[ℝ] Plane) (p : Plane) :
    MeasurePreserving (chart L p).toMeasurableEquiv (volume : Measure Plane) volume :=
  (measurePreserving_add_left volume p).comp L.measurePreserving

private noncomputable abbrev asCLM (L : Plane ≃ₗᵢ[ℝ] Plane) : Plane →L[ℝ] Plane :=
  L.toContinuousLinearEquiv.toContinuousLinearMap

private theorem tsupport_affinePlanarPullback_subset (L : Plane →L[ℝ] Plane) (p : Plane) (ω : Form) :
    tsupport (affinePlanarPullback L p ω) ⊆ (fun x => L x + p) ⁻¹' tsupport ω := by
  apply closure_minimal _ (isClosed_closure.preimage (L.continuous.add continuous_const))
  intro x hx
  apply subset_closure
  change ω (L x + p) ≠ 0
  intro hz
  apply hx
  ext v
  change ω (L x + p) (L v) = 0
  rw [hz]
  rfl

private theorem chart_inverse_affine (L : Plane ≃ₗᵢ[ℝ] Plane) (p x : Plane) :
    L.symm x + -L.symm p = (chart L p).symm x := by
  apply (chart L p).injective
  rw [Homeomorph.apply_symm_apply, chart_apply, map_add, map_neg, L.apply_symm_apply, L.apply_symm_apply]
  abel

private theorem affinePlanarPullback_inverse_cancel (L : Plane ≃ₗᵢ[ℝ] Plane) (p : Plane) (ω : Form) :
    affinePlanarPullback (asCLM L) p (affinePlanarPullback (asCLM L.symm) (-L.symm p) ω) = ω := by
  funext x
  ext v
  change ω (L.symm (L x + p) + -L.symm p) (L.symm (L v)) = ω x v
  rw [chart_inverse_affine, ← chart_apply, Homeomorph.symm_apply_apply, L.symm_apply_apply]

/-- The one-form integral along a horizontal segment after an affine isometry. -/
noncomputable def affineHorizontalSegmentEval (L : Plane ≃ₗᵢ[ℝ] Plane) (p : Plane)
    (a b t : ℝ) (ω : Form) : ℝ :=
  horizontalSegmentEval a b t (affinePlanarPullback (asCLM L) p ω)

private theorem integral_curl_affine_change (L : Plane ≃ₗᵢ[ℝ] Plane) (p : Plane)
    (hdet : LinearMap.det L.toLinearMap = 1) (u : Plane → ℝ) (ω : Form) (hω : ContDiff ℝ 1 ω) :
    (∫ x, u (chart L p x) * planarExteriorDerivativeCoefficient (affinePlanarPullback (asCLM L) p ω) x) =
      ∫ x, u x * planarExteriorDerivativeCoefficient ω x := by
  let E := chart L p
  have hI := (measurePreserving_chart L p).integral_comp' (fun x => u x * planarExteriorDerivativeCoefficient ω x)
  calc
    _ = ∫ x, u (E x) * planarExteriorDerivativeCoefficient ω (E x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [planarExteriorDerivativeCoefficient_affinePlanarPullback _ _ _ hω]
      change u (chart L p x) * (LinearMap.det L.toLinearMap * planarExteriorDerivativeCoefficient ω (L x + p)) = _
      rw [hdet, one_mul, chart_apply]
    _ = _ := hI

/-- In a positively oriented affine chart, the mod-two coefficient of
an isolated integer segment jump is the same as in horizontal coordinates. -/
theorem exists_densityParity_boundary_of_affineSegment
    (u : Lp ℝ 1 (volume : Measure Plane))
    (huInt : ∀ᵐ q ∂(volume : Measure Plane), ∃ n : ℤ, u q = n)
    (L : Plane ≃ₗᵢ[ℝ] Plane) (p : Plane) (hdet : LinearMap.det L.toLinearMap = 1)
    {a b c d t : ℝ} (hab : a < b) (hct : c < t) (htd : t < d) (k : ℤ)
    (hBoundary : ∀ ω : Form, ContDiff ℝ 1 ω →
      tsupport ω ⊆ (fun x => L x + p) '' planarOpenRectangle a b c d →
        (∫ q, u q * planarExteriorDerivativeCoefficient ω q) = (k : ℝ) * affineHorizontalSegmentEval L p a b t ω) :
    ∃ m : ℤ, ∀ ω : Form, ContDiff ℝ 1 ω →
      tsupport ω ⊆ (fun x => L x + p) '' planarOpenRectangle a b c d →
        (∫ q, densityParity u q * planarExteriorDerivativeCoefficient ω q) =
          integerSegmentParityCoefficient m k * affineHorizontalSegmentEval L p a b t ω := by
  let E := chart L p
  let Q := planarOpenRectangle a b c d
  have hE (x : Plane) : E x = L x + p := chart_apply L p x
  let hMP := measurePreserving_chart L p
  let U := Lp.compMeasurePreserving E.toMeasurableEquiv hMP u
  have hU : (U : Plane → ℝ) =ᵐ[volume] fun x => u (E x) := Lp.coeFn_compMeasurePreserving u hMP
  have hUInt : ∀ᵐ q ∂(volume : Measure Plane), ∃ n : ℤ, U q = n := by
    filter_upwards [hU, hMP.quasiMeasurePreserving.ae huInt] with q hq ⟨n, hn⟩
    exact ⟨n, hq.trans hn⟩
  have hUH (ω : Form) (hω : ContDiff ℝ 1 ω) (hSupp : tsupport ω ⊆ Q) :
      (∫ q, U q * planarExteriorDerivativeCoefficient ω q) = (k : ℝ) * horizontalSegmentEval a b t ω := by
    let Ω := affinePlanarPullback (asCLM L.symm) (-L.symm p) ω
    have hΩ : ContDiff ℝ 1 Ω := contDiff_affinePlanarPullback _ _ hω
    have hi : affinePlanarPullback (asCLM L) p Ω = ω := affinePlanarPullback_inverse_cancel L p ω
    have hΩS : tsupport Ω ⊆ (fun x => L x + p) '' Q := by
      intro x hx
      have hx' := (tsupport_affinePlanarPullback_subset (asCLM L.symm) (-L.symm p) ω) hx
      change L.symm x + -L.symm p ∈ tsupport ω at hx'
      rw [chart_inverse_affine] at hx'
      exact ⟨E.symm x, hSupp hx', (hE _).symm.trans (E.apply_symm_apply x)⟩
    calc
      _ = ∫ x, u (E x) * planarExteriorDerivativeCoefficient (affinePlanarPullback (asCLM L) p Ω) x := by
        rw [hi]
        exact integral_congr_ae (hU.mono fun x hx =>
          congrArg (fun r : ℝ => r * planarExteriorDerivativeCoefficient ω x) hx)
      _ = ∫ x, u x * planarExteriorDerivativeCoefficient Ω x := integral_curl_affine_change L p hdet u Ω hΩ
      _ = _ := by rw [hBoundary Ω hΩ hΩS, affineHorizontalSegmentEval, hi]
  obtain ⟨m, _, _, _, _, hParity⟩ := exists_integer_step_and_densityParity_boundary U hUInt hab hct htd k hUH
  have hCom : (densityParity U : Plane → ℝ) =ᵐ[volume] fun x => densityParity u (E x) := by
    filter_upwards [coeFn_densityParity U, hU, hMP.quasiMeasurePreserving.ae (coeFn_densityParity u)]
      with x hx hU' hu
    exact hx.trans ((congrArg densityParityValue hU').trans hu.symm)
  refine ⟨m, fun ω hω hωS => ?_⟩
  let ω' := affinePlanarPullback (asCLM L) p ω
  have hω'S : tsupport ω' ⊆ Q := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hωS ((tsupport_affinePlanarPullback_subset (asCLM L) p ω) hx)
    have he : y = x := E.injective ((hE y).trans (hxy.trans (hE x).symm))
    exact he ▸ hy
  calc
    _ = ∫ x, densityParity u (E x) * planarExteriorDerivativeCoefficient ω' x :=
      (integral_curl_affine_change L p hdet (densityParity u) ω hω).symm
    _ = ∫ x, densityParity U x * planarExteriorDerivativeCoefficient ω' x :=
      integral_congr_ae (hCom.symm.mono fun x hx =>
        congrArg (fun r : ℝ => r * planarExteriorDerivativeCoefficient ω' x) hx)
    _ = _ := hParity ω' (contDiff_affinePlanarPullback _ _ hω) hω'S

/-- A nonzero vector can be aligned with the positive horizontal axis
using a determinant-one linear isometry. -/
theorem exists_posOriented_linearIsometry_map_planarVelocity {v : Plane} (hv : v ≠ 0) :
    ∃ L : Plane ≃ₗᵢ[ℝ] Plane, LinearMap.det L.toLinearMap = 1 ∧
      L v = ‖v‖ • coordinateVector 0 := by
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_map_planarVelocity hv
  rcases det_isometry_eq_one_or_neg_one L with hp | hn
  · exact ⟨L, hp, hL⟩
  · let c := Complex.orthonormalBasisOneI.repr.symm
    let J := (c.trans Complex.conjLIE).trans c.symm
    have hJdet : LinearMap.det J.toLinearMap = -1 := by
      change LinearMap.det (c.symm.toLinearMap ∘ₗ Complex.conjLIE.toLinearMap ∘ₗ c.toLinearMap) = -1
      exact (LinearMap.det_conj Complex.conjLIE.toLinearMap c.symm.toLinearEquiv).trans Complex.det_conjLIE
    have hc : c.symm (1 : ℂ) = coordinateVector 0 := by
      ext i
      fin_cases i <;> simp [c, Complex.orthonormalBasisOneI_repr_apply, coordinateVector]
    have hJ : J (coordinateVector 0) = coordinateVector 0 := by
      rw [← hc]
      change c.symm (Complex.conjLIE (c (c.symm 1))) = c.symm 1
      rw [c.apply_symm_apply, Complex.conjLIE_apply, map_one]
    refine ⟨L.trans J, ?_, ?_⟩
    · change LinearMap.det (J.toLinearMap.comp L.toLinearMap) = 1
      rw [LinearMap.det_comp, hJdet, hn]
      norm_num
    · change J (L v) = _
      rw [hL, map_smul, hJ]

/-- Every oriented nondegenerate segment is the image of a horizontal
segment of its Euclidean length under a positively oriented affine chart. -/
theorem exists_posOriented_affineCoordinates_of_segment {a b : Plane} (hab : a ≠ b) :
    ∃ L : Plane ≃ₗᵢ[ℝ] Plane, LinearMap.det L.toLinearMap = 1 ∧
      L (horizontalPoint 0 0) + a = a ∧ L (horizontalPoint ‖b - a‖ 0) + a = b := by
  obtain ⟨L, hDet, hL⟩ := exists_posOriented_linearIsometry_map_planarVelocity (sub_ne_zero.mpr hab.symm)
  have hDetInv : LinearMap.det L.symm.toLinearMap = 1 := by
    have h : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact L.apply_symm_apply x
    have h' := congrArg LinearMap.det h
    rwa [LinearMap.det_comp, hDet, one_mul, LinearMap.det_id] at h'
  have hHorizontal (r : ℝ) : horizontalPoint r 0 = r • coordinateVector 0 := by
    ext i
    fin_cases i <;> simp [coordinateVector]
  refine ⟨L.symm, hDetInv, ?_, ?_⟩
  · rw [hHorizontal, zero_smul, map_zero, zero_add]
  · rw [hHorizontal, ← hL, L.symm_apply_apply, sub_add_cancel]

end MinMax.FlatTorus
