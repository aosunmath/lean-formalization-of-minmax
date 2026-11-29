import MinMax.FlatTorus.ProjectedParallelogram

/-!
# A weighted Stokes identity in periodic coordinates

The linear height coordinate is a sawtooth on the quotient. Applying
Stokes to the height times the form records both the average horizontal
component and its trace on the bottom edge.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set

/-- The vertical moment of a periodic curl is the mean horizontal component
minus its integral along the horizontal reference edge. -/
theorem integral_unitSquare_second_mul_curl_periodic {P Q dP dQ : ℝ × ℝ → ℝ}
    (hPc : Continuous P) (hDc : Continuous dP) (hQc : Continuous dQ)
    (hP : ∀ r u : ℝ, HasDerivAt (fun s : ℝ => P (r, s)) (dP (r, u)) u)
    (hQ : ∀ r u : ℝ, HasDerivAt (fun s : ℝ => Q (s, u)) (dQ (r, u)) r)
    (hPPer : ∀ r, P (r, 1) = P (r, 0)) (hQPer : ∀ u, Q (1, u) = Q (0, u)) :
    let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
    (∫ p, p.2 * (dQ p - dP p) ∂μ.prod μ) = (∫ p, P p ∂μ.prod μ) - ∫ r in (0 : ℝ)..1, P (r, 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let P' (p : ℝ × ℝ) := p.2 * P p
  let Q' (p : ℝ × ℝ) := p.2 * Q p
  let dP' (p : ℝ × ℝ) := P p + p.2 * dP p
  let dQ' (p : ℝ × ℝ) := p.2 * dQ p
  have hPC : Continuous dP' := hPc.add (continuous_snd.mul hDc)
  have hQC : Continuous dQ' := continuous_snd.mul hQc
  have hPD (r u : ℝ) : HasDerivAt (fun s : ℝ => P' (r, s)) (dP' (r, u)) u := by
    have h := (hasDerivAt_id' u).mul (hP r u)
    change HasDerivAt (fun s : ℝ => s * P (r, s)) (1 * P (r, u) + u * dP (r, u)) u at h
    simpa only [P', dP', one_mul] using h
  have hQD (r u : ℝ) : HasDerivAt (fun s : ℝ => Q' (s, u)) (dQ' (r, u)) r :=
    (hQ r u).const_mul u
  have hStokes := rectangle_stokes hPC hQC hPD hQD
  have hFirst (u : ℝ) : Q' (1, u) - Q' (0, u) = 0 := by
    change u * Q (1, u) - u * Q (0, u) = 0
    rw [hQPer, sub_self]
  have hSecond (r : ℝ) : P' (r, 1) - P' (r, 0) = P (r, 0) := by
    change 1 * P (r, 1) - 0 * P (r, 0) = P (r, 0)
    rw [hPPer, one_mul, zero_mul, sub_zero]
  simp only [hFirst, hSecond, intervalIntegral.integral_zero, zero_sub] at hStokes
  simp only [intervalIntegral.integral_of_le zero_le_one] at hStokes
  change (∫ r, ∫ u, (dQ' - dP') (r, u) ∂μ ∂μ) = -∫ r, P (r, 0) ∂μ at hStokes
  rw [← integral_prod _ (integrable_unitSquare_of_continuous (hQC.sub hPC))] at hStokes
  have hEq : (dQ' - dP') = fun p => p.2 * (dQ p - dP p) - P p := by
    funext p
    simp only [Pi.sub_apply, dQ', dP']
    ring
  have hInt : Integrable (fun p : ℝ × ℝ => p.2 * (dQ p - dP p)) (μ.prod μ) :=
    integrable_unitSquare_of_continuous (continuous_snd.mul (hQc.sub hDc))
  rw [hEq, integral_sub hInt (integrable_unitSquare_of_continuous hPc)] at hStokes
  change (∫ p, p.2 * (dQ p - dP p) ∂μ.prod μ) = (∫ p, P p ∂μ.prod μ) - ∫ r in (0 : ℝ)..1, P (r, 0)
  rw [intervalIntegral.integral_of_le zero_le_one]
  linarith only [hStokes]

end MinMax.FlatTorus
