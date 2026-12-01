import MinMax.FlatTorus.TorusPolyhedralParityApproximation

/-! # Restricting the torus flat cost to polyhedral decompositions -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem ae_integer_indicator (f : IndicatorFilling (latticeArea basis)) :
    ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, f.val q = k :=
  f.property.mono fun _ h => h.elim (fun h => ⟨0, by simpa only [Int.cast_zero] using h⟩)
    (fun h => ⟨1, by simpa only [Int.cast_one] using h⟩)

private theorem densityParity_sub_parities (u v : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (hv : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, v q = k) :
    densityParity (densityParity u - densityParity v) = densityParity (u - v) := by
  obtain ⟨p, hp, hpEq⟩ := exists_integralDensity_parity_decomposition u hu
  obtain ⟨q, hq, hqEq⟩ := exists_integralDensity_parity_decomposition v hv
  have hEq : u - v - (2 : ℝ) • (p - q) = densityParity u - densityParity v := by
    conv_lhs => rw [hpEq, hqEq, smul_sub]
    abel
  rw [← hEq]
  exact (densityParity_sub_two_smul _ _ (ae_integerDensity_sub hu hv) (ae_integerDensity_sub hp hq)).2

private noncomputable abbrev polyhedralIndicator (u : torusPolyhedralDensities basis) :
    IndicatorFilling (latticeArea basis) :=
  densityParityFilling u.val (ae_integer_of_mem_torusPolyhedralDensities u.property)

private theorem exists_polyhedralIndicator_of_project_eq (b : torusPolyhedralDensities basis)
    (g : IndicatorFilling (latticeArea basis))
    (hg : IndicatorFilling.project (latticeArea basis) g = torusPolyhedralParity b) :
    ∃ b' : torusPolyhedralDensities basis, polyhedralIndicator b' = g := by
  rcases (IndicatorFilling.project_eq_iff (latticeArea basis)).mp hg with h | h
  · exact ⟨b, h.symm⟩
  · let c := Lp.const 1 (latticeArea basis) (1 : ℝ)
    let b' : torusPolyhedralDensities basis :=
      ⟨c - b.val, sub_mem torusPolyhedralDensities_const_one b.property⟩
    refine ⟨b', Subtype.ext ?_⟩
    rw [h]
    change densityParity (c - b.val) = c - densityParity b.val
    have hc : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, c x = k :=
      (Lp.coeFn_const (p := 1) (μ := latticeArea basis) (1 : ℝ)).mono
        fun x hx => ⟨1, by simpa only [Function.const_apply, Int.cast_one] using hx⟩
    have hcId : densityParity c = c := densityParity_eq_of_indicator
      ⟨c, (Lp.coeFn_const _ _ _).mono fun _ h => Or.inr h⟩
    rw [← densityParity_sub_parities _ _ hc (ae_integer_of_mem_torusPolyhedralDensities b.property), hcId]
    apply Lp.ext
    filter_upwards [coeFn_densityParity (c - densityParity b.val),
      Lp.coeFn_sub c (densityParity b.val), Lp.coeFn_const (p := 1) (μ := latticeArea basis) (1 : ℝ),
      (polyhedralIndicator b).property] with x hp hs hc h01
    change densityParity b.val x = 0 ∨ densityParity b.val x = 1 at h01
    change c x = 1 at hc
    rw [hp, hs, Pi.sub_apply, hc]
    rcases h01 with h0 | h1
    · rw [h0, sub_zero, ← Int.cast_one (R := ℝ), densityParityValue_intCast]
      norm_num
    · rw [h1, sub_self, densityParityValue_zero]

/-- Costs of decomposing a polyhedral parity cycle into a polyhedral
residual and the boundary of a polyhedral filling. -/
noncomputable def torusPolyhedralFlatCosts (a b : torusPolyhedralDensities basis) : Set ℝ :=
  {r | ∃ b' : torusPolyhedralDensities basis, torusPolyhedralParity b' = torusPolyhedralParity b ∧
    ∃ e v : torusPolyhedralDensities basis, torusAreaDensityPerimeter (densityParity e.val) ≠ ∞ ∧
      densityParity (e.val + v.val) = densityParity (a.val - b'.val) ∧
      r = (torusAreaDensityPerimeter (densityParity e.val)).toReal + ‖densityParity v.val‖}

set_option maxHeartbeats 1250000 in
private theorem exists_torusPolyhedralFlatCost_approximation
    (a b : torusPolyhedralDensities basis) (g e v : IndicatorFilling (latticeArea basis))
    (hg : IndicatorFilling.project (latticeArea basis) g = torusPolyhedralParity b)
    (hFin : torusAreaDensityPerimeter e.val ≠ ∞)
    (hEq : densityParity (e.val + v.val) = densityParity ((polyhedralIndicator a).val - g.val))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ torusPolyhedralFlatCosts a b,
      r ≤ (torusAreaDensityPerimeter e.val).toReal + ‖v.val‖ + ε := by
  obtain ⟨b', hb'⟩ := exists_polyhedralIndicator_of_project_eq b g hg
  obtain ⟨e', hDist, hPer⟩ := exists_torusPolyhedralIndicator_approximation e hFin hε
  let v' := a - b' - e'
  have ha := ae_integer_of_mem_torusPolyhedralDensities a.property
  have hb := ae_integer_of_mem_torusPolyhedralDensities b'.property
  have he := ae_integer_of_mem_torusPolyhedralDensities e'.property
  have hd := ae_integerDensity_sub ha hb
  have hParity : densityParity (a.val - b'.val) = densityParity (e.val + v.val) := by
    rw [← densityParity_sub_parities _ _ ha hb]
    change densityParity ((polyhedralIndicator a).val - (polyhedralIndicator b').val) = _
    rw [hb']
    exact hEq.symm
  have hv' : densityParity v'.val =
      densityParity (densityParity (a.val - b'.val) - densityParity e'.val) :=
    (densityParity_sub_parities _ _ hd he).symm
  have hv : v.val = densityParity (densityParity (a.val - b'.val) - e.val) := by
    have hCancel := densityParity_sub_parities (e.val + v.val) e.val
      (ae_integerDensity_add (ae_integer_indicator e) (ae_integer_indicator v)) (ae_integer_indicator e)
    rw [densityParity_eq_of_indicator e,
      show e.val + v.val - e.val = v.val by abel, densityParity_eq_of_indicator v] at hCancel
    rw [hParity]
    exact hCancel.symm
  have hDistV : ‖densityParity v'.val - v.val‖ < ε := by
    rw [hv', hv]
    have hL := (lipschitzWith_densityParity (μ := latticeArea basis)).dist_le_mul
      (densityParity (a.val - b'.val) - densityParity e'.val)
      (densityParity (a.val - b'.val) - e.val)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      show densityParity (a.val - b'.val) - densityParity e'.val -
        (densityParity (a.val - b'.val) - e.val) = e.val - densityParity e'.val by abel] at hL
    exact hL.trans_lt hDist
  refine ⟨_, ⟨b', by rwa [show torusPolyhedralParity b' = IndicatorFilling.project _ g by rw [← hb']; rfl],
    e', v', ne_top_of_le_ne_top hFin hPer, ?_, rfl⟩, ?_⟩
  · change densityParity (e'.val + (a.val - b'.val - e'.val)) = _
    rw [show e'.val + (a.val - b'.val - e'.val) = a.val - b'.val by abel]
  · have hNorm := (norm_sub_norm_le (densityParity v'.val) v.val).trans hDistV.le
    have hMass := ENNReal.toReal_mono hFin hPer
    linarith only [hMass, hNorm]

set_option maxHeartbeats 1250000 in
/-- The flat distance between two polyhedral parity classes can be
computed using only polyhedral residuals and fillings. -/
theorem torusIndicatorFlatDist_eq_inf_polyhedral (a b : torusPolyhedralDensities basis) :
    torusIndicatorFlatDist (torusPolyhedralParity a) (torusPolyhedralParity b) =
      sInf (torusPolyhedralFlatCosts a b) := by
  let f := polyhedralIndicator a
  let g := polyhedralIndicator b
  let S := {r : ℝ | ∃ g' : IndicatorFilling (latticeArea basis),
      IndicatorFilling.project (latticeArea basis) g' = IndicatorFilling.project (latticeArea basis) g ∧
      ∃ e v : IndicatorFilling (latticeArea basis), torusAreaDensityPerimeter e.val ≠ ∞ ∧
        densityParity (e.val + v.val) = densityParity (f.val - g'.val) ∧
        r = (torusAreaDensityPerimeter e.val).toReal + ‖v.val‖}
  let T := torusPolyhedralFlatCosts a b
  change torusFillingFlatCost f g = sInf T
  rw [torusFillingFlatCost_eq_inf_indicator]
  change sInf S = sInf T
  have hSubset : T ⊆ S := by
    rintro _ ⟨b', hb', e, v, hFin, hEq, rfl⟩
    refine ⟨polyhedralIndicator b', hb', polyhedralIndicator e, polyhedralIndicator v, hFin, ?_, rfl⟩
    have hInt (u : torusPolyhedralDensities basis) := ae_integer_of_mem_torusPolyhedralDensities u.property
    change densityParity (densityParity e.val + densityParity v.val) =
      densityParity (densityParity a.val - densityParity b'.val)
    rw [densityParity_add_parities _ _ (hInt e) (hInt v),
      densityParity_sub_parities _ _ (hInt a) (hInt b'), hEq]
  have hBdd : BddBelow S := ⟨0, by
    rintro _ ⟨_, _, _, _, _, _, rfl⟩
    positivity⟩
  have hBT : BddBelow T := hBdd.mono hSubset
  have hTN : T.Nonempty := by
    refine ⟨_, b, rfl, 0, a - b, ?_, ?_, rfl⟩
    · simp [densityParity_zero, torusAreaDensityPerimeter]
    · exact congrArg densityParity (zero_add (a.val - b.val))
  refine le_antisymm (le_csInf hTN fun r hr => csInf_le hBdd (hSubset hr)) ?_
  apply le_csInf (hTN.mono hSubset)
  rintro r ⟨g', hg', e, v, hFin, hEq, rfl⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r, hr, hLe⟩ := exists_torusPolyhedralFlatCost_approximation a b g' e v hg' hFin hEq hε
  exact (csInf_le hBT hr).trans hLe

end MinMax.FlatTorus
