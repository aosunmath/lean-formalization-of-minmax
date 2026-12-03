import MinMax.FlatTorus.TorusIntegralFlatSeminorm

/-! # Polyhedral approximation of the filling part of a flat presentation -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Regard an integrable integer area density as the filling of a flat
one-chain modulo two. -/
noncomputable def torusIntegerDensityIntegralFlatBoundary (basis : LatticeBasis) :
    torusIntegerAreaDensities basis →+ TorusIntegralFlatOneModTwo basis :=
  (QuotientAddGroup.mk' (torusEvenFlatPresentationRelations basis)).comp
    (AddMonoidHom.inr (torusIntegerRectifiableOneMeasures basis) (torusIntegerAreaDensities basis))

theorem norm_torusIntegerDensityIntegralFlatBoundary_le (u : torusIntegerAreaDensities basis) :
    letI := torusIntegralFlatOneMetric basis
    ‖torusIntegerDensityIntegralFlatBoundary basis u‖ ≤ ‖u.val‖ := by
  let _ := torusIntegralFlatOneMetric basis
  have h := norm_torusIntegralFlatOne_mk_le ((0, u) : TorusIntegerFlatPresentation basis)
  change ‖torusIntegerDensityIntegralFlatBoundary basis u‖ ≤
    (0 : VectorMeasure (Torus basis) Plane).variation.real univ + ‖u.val‖ at h
  rwa [VectorMeasure.variation_zero, measureReal_zero_apply, zero_add] at h

private theorem torusIntegerDensityIntegralFlatBoundary_even (w : torusIntegerAreaDensities basis) :
    torusIntegerDensityIntegralFlatBoundary basis (2 • w) = 0 := by
  change (QuotientAddGroup.mk ((0, 2 • w) : TorusIntegerFlatPresentation basis) :
    TorusIntegralFlatOneModTwo basis) = 0
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact (mem_torusEvenFlatPresentationRelations _).mpr
    ⟨(0, w), congrArg (torusIntegerFlatPresentationEval basis) (Prod.ext (nsmul_zero 2) rfl)⟩

private theorem ae_integer_densityParity (u : torusIntegerAreaDensities basis) :
    ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, densityParity u.val q = k :=
  (ae_densityParity_eq_zero_or_one u.val u.property).mono fun _ h =>
    h.elim (fun h => ⟨0, by simpa only [Int.cast_zero] using h⟩)
      (fun h => ⟨1, by simpa only [Int.cast_one] using h⟩)

/-- The boundary of an integer filling equals the boundary of its binary
parity filling in the integral-flat group. -/
theorem torusIntegerDensityIntegralFlatBoundary_parity (u : torusIntegerAreaDensities basis) :
    torusIntegerDensityIntegralFlatBoundary basis u = torusIntegerDensityIntegralFlatBoundary basis
      ⟨densityParity u.val, ae_integer_densityParity u⟩ := by
  let p : torusIntegerAreaDensities basis := ⟨densityParity u.val, ae_integer_densityParity u⟩
  obtain ⟨v, hv, hu⟩ := exists_integralDensity_parity_decomposition u.val u.property
  let w : torusIntegerAreaDensities basis := ⟨v, hv⟩
  have he : u = p + 2 • w := by
    apply Subtype.ext
    change u.val = densityParity u.val + (2 : ℕ) • v
    simpa only [two_nsmul, two_smul] using hu
  change torusIntegerDensityIntegralFlatBoundary basis u = torusIntegerDensityIntegralFlatBoundary basis p
  conv_lhs => rw [he]
  rw [map_add, torusIntegerDensityIntegralFlatBoundary_even, add_zero]

/-- The integral-flat boundary of a polyhedral filling agrees with its
polyhedral boundary. -/
theorem torusIntegerDensityIntegralFlatBoundary_polyhedral (v : torusPolyhedralDensities basis) :
    torusIntegerDensityIntegralFlatBoundary basis ⟨v.val, ae_integer_of_mem_torusPolyhedralDensities v.property⟩ =
      torusPolyhedralToIntegralFlatOne basis (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis v)) := by
  rw [torusPolyhedralToIntegralFlatOne_mk]
  apply torusIntegralFlatOne_mk_eq_of_eval_eq
  funext ω
  change vectorMeasureOneFormEval 0 ω.val + areaDensityBoundary ω.val ω.property v.val =
    vectorMeasureOneFormEval (torusPolyhedralBoundary basis v).val ω.val + areaDensityBoundary ω.val ω.property 0
  rw [vectorMeasureOneFormEval_zero, zero_add, map_zero, add_zero, torusPolyhedralBoundary_apply]

/-- The flat class of every integer filling lies in the closure of
polyhedral chains in the mass-defined seminorm. -/
theorem exists_polyhedral_near_torusIntegerDensityIntegralFlatBoundary
    (u : torusIntegerAreaDensities basis) {ε : ℝ} (hε : 0 < ε) :
    letI := torusIntegralFlatOneMetric basis
    ∃ x : TorusPolyhedralOneChainsModTwo basis,
      dist (torusIntegerDensityIntegralFlatBoundary basis u) (torusPolyhedralToIntegralFlatOne basis x) < ε := by
  let _ := torusIntegralFlatOneMetric basis
  let f := densityParityFilling u.val u.property
  let p : torusIntegerAreaDensities basis := ⟨f.val, ae_integer_densityParity u⟩
  obtain ⟨g, hg, hNear⟩ := exists_finitePerimeter_indicator_norm_sub_lt f (half_pos hε)
  obtain ⟨v, hGap, _⟩ := exists_torusPolyhedralIndicator_approximation g hg (half_pos hε)
  let w : torusPolyhedralDensities basis := ⟨densityParity v.val, densityParity_mem_torusPolyhedralDensities v⟩
  let V : torusIntegerAreaDensities basis := ⟨w.val, ae_integer_of_mem_torusPolyhedralDensities w.property⟩
  refine ⟨torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis w), ?_⟩
  rw [torusIntegerDensityIntegralFlatBoundary_parity u, ← torusIntegerDensityIntegralFlatBoundary_polyhedral w]
  change dist (torusIntegerDensityIntegralFlatBoundary basis p) (torusIntegerDensityIntegralFlatBoundary basis V) < ε
  rw [dist_eq_norm, ← (torusIntegerDensityIntegralFlatBoundary basis).map_sub]
  refine (norm_torusIntegerDensityIntegralFlatBoundary_le (p - V)).trans_lt ?_
  change ‖f.val - w.val‖ < ε
  have hNear' : ‖f.val - g.val‖ < ε / 2 := by rwa [norm_sub_rev]
  have hNorm : ‖f.val - w.val‖ ≤ ‖f.val - g.val‖ + ‖g.val - w.val‖ := by
    simpa only [dist_eq_norm] using dist_triangle f.val g.val w.val
  change ‖g.val - w.val‖ < ε / 2 at hGap
  exact hNorm.trans_lt (by linarith only [hNear', hGap])

end MinMax.FlatTorus
