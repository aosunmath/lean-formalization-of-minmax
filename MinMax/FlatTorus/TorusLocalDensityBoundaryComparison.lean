import MinMax.FlatTorus.QuotientBoundaryOrbitParity
import MinMax.FlatTorus.TorusLocalBoundaryLift
import MinMax.FlatTorus.TorusLocalDensityOddCarrier

/-! # Comparing integer-density boundaries through local representatives -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

variable {basis : LatticeBasis}

private theorem areaDensityBoundary_eq_of_local_agreement
    (u v : Lp ℝ 1 (latticeArea basis)) {O : Set (Torus basis)}
    (hAgree : ∀ᵐ x ∂latticeArea basis, x ∈ O → u x = v x)
    (ω : SmoothTorusOneForm basis) (hω : tsupport (fun x => ω.val x) ⊆ O) :
    areaDensityBoundary ω.val ω.property u = areaDensityBoundary ω.val ω.property v := by
  simp only [areaDensityBoundary_apply]
  apply integral_congr_ae
  filter_upwards [hAgree] with x hx
  by_cases h : x ∈ O
  · rw [hx h]
  · rw [exteriorDerivativeCoefficient_eq_zero_off_tsupport ω.val (fun hs => h (hω hs)), mul_zero, mul_zero]

/-- Local agreement with an integer density of finite boundary identifies
the odd carrier of the original local boundary with the carrier of the
original density's parity boundary. -/
theorem oddCarrier_inter_ae_eq_of_local_density_replacement
    (u v : Lp ℝ 1 (latticeArea basis)) (hv : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, v q = k)
    (R Q V : TorusIntegerRectifiableOne basis) (B : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure B.variation] (O : Set (Torus basis)) (hO : IsOpen O)
    (hAgree : ∀ᵐ x ∂latticeArea basis, x ∈ O → u x = v x)
    (hR : ∀ ω : SmoothTorusOneForm basis, tsupport (fun x => ω.val x) ⊆ O →
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval R.toVectorMeasure ω.val)
    (hQ : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property v = vectorMeasureOneFormEval Q.toVectorMeasure ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property (densityParity u) =
        vectorMeasureOneFormEval V.toVectorMeasure ω.val)
    (hB : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property (densityParity v) = vectorMeasureOneFormEval B ω.val)
    (hVar : V.toVectorMeasure.variation = (μH[1] : Measure (Torus basis)).restrict V.oddCarrier) :
    R.oddCarrier ∩ O =ᵐ[(μH[1] : Measure (Torus basis))] V.oddCarrier ∩ O := by
  have hRect : Q.toVectorMeasure.restrict O = R.toVectorMeasure.restrict O := by
    apply torusVectorMeasure_restrict_eq_of_local_smooth_tests hO
    intro ω hω
    rw [← hQ ω, ← hR ω hω, areaDensityBoundary_eq_of_local_agreement u v hAgree ω hω]
  have hParity : ∀ᵐ x ∂latticeArea basis, x ∈ O → densityParity u x = densityParity v x := by
    filter_upwards [hAgree, coeFn_densityParity u, coeFn_densityParity v] with x h hu hv hx
    rw [hu, hv, h hx]
  have hBound : B.restrict O = V.toVectorMeasure.restrict O := by
    apply torusVectorMeasure_restrict_eq_of_local_smooth_tests hO
    intro ω hω
    rw [← hB ω, ← hV ω,
      areaDensityBoundary_eq_of_local_agreement (densityParity u) (densityParity v) hParity ω hω]
  have hLocal := torusDensityParityBoundary_variation_restrict_eq_of_local_boundary v hv Q R hQ B hB O hO hRect
  have hLocalVar := congrArg VectorMeasure.variation hBound
  rw [VectorMeasure.variation_restrict hO.measurableSet, VectorMeasure.variation_restrict hO.measurableSet,
    hLocal, hVar, Measure.restrict_restrict hO.measurableSet,
    Measure.restrict_restrict hO.measurableSet, inter_comm O R.oddCarrier, inter_comm O V.oddCarrier] at hLocalVar
  exact AffineTorusAction.ae_eq_of_restrict_eq _ (R.measurableSet_oddCarrier.inter hO.measurableSet)
    (V.measurableSet_oddCarrier.inter hO.measurableSet) hLocalVar

end MinMax.FlatTorus
