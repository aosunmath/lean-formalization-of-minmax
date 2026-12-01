import MinMax.FlatTorus.TorusPolyhedralDensities
import MinMax.FlatTorus.TorusParityFlatComparison
import MinMax.FlatTorus.TorusIndicatorPerimeter

/-! # Approximation by parity classes of projected triangles -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal Interval

variable {basis : LatticeBasis}

private theorem integral_torusTriangleDensity_one (a b c : Plane) :
    (∫ q, torusTriangleDensity basis a b c q ∂latticeArea basis) =
      parallelogramDet (b - a) (c - b) / 2 := by
  have h := integral_torusTriangleDensity (basis := basis) a b c (ContinuousMap.const _ 1)
  simpa [planeTriangleSweepEval, intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
    integral_id, div_eq_mul_inv, mul_comm] using h

private theorem exists_integerConstant_of_same_areaDensityBoundary {u v : Lp ℝ 1 (latticeArea basis)}
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) (hv : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, v q = k)
    (h : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = areaDensityBoundary ω.val ω.property v) :
    ∃ k : ℤ, u - v = Lp.const 1 (latticeArea basis) (k : ℝ) ∧
      ((∫ q, u q ∂latticeArea basis) - (∫ q, v q ∂latticeArea basis)) /
        (latticeArea basis).real univ = k := by
  have hzero (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun q : Plane => ω (q : Torus basis))) :
      (∫ q, (u q - v q) * exteriorDerivativeCoefficient ω q ∂latticeArea basis) = 0 := by
    have he : (fun q => (u q - v q) * exteriorDerivativeCoefficient ω q) =ᵐ[latticeArea basis]
        (fun q => (u - v) q * exteriorDerivativeCoefficient ω q) :=
      (Lp.coeFn_sub u v).mono fun q hq => by simp only [hq, Pi.sub_apply]
    rw [integral_congr_ae he,
      ← areaDensityBoundary_apply ω hω, map_sub, h ⟨ω, hω⟩, sub_self]
  obtain ⟨k, hae, hm⟩ := exists_int_of_same_distributional_boundary
    (L1.integrable_coeFn u) (L1.integrable_coeFn v) hu hv hzero
  refine ⟨k, Lp.ext ?_, hm⟩
  filter_upwards [Lp.coeFn_sub u v, Lp.coeFn_const (p := 1) (μ := latticeArea basis) (k : ℝ), hae]
    with x hsub hc he
  rw [hsub, Pi.sub_apply, hc, he, Function.const_apply]

private theorem zero_integerDensity :
    ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, (0 : Lp ℝ 1 (latticeArea basis)) x = k := by
  filter_upwards [Lp.coeFn_zero ℝ 1 (latticeArea basis)] with x hx
  exact ⟨0, by simpa only [Pi.zero_apply, Int.cast_zero] using hx⟩

/-- The constant density one is the fundamental lattice parallelogram,
split into two triangles with consistent orientation. -/
theorem torusPolyhedralDensities_const_one :
    Lp.const 1 (latticeArea basis) (1 : ℝ) ∈ torusPolyhedralDensities basis := by
  let β : Module.Basis (Fin 2) ℤ (lattice basis) := basis.restrictScalars ℤ
  let a : Plane := β 0
  let b : Plane := β 1
  let u := torusTriangleDensity basis 0 a (a + b)
  let v := torusTriangleDensity basis 0 b (a + b)
  let w := u - v
  have hw : w ∈ torusPolyhedralDensities basis :=
    sub_mem (torusTriangleDensity_mem_polyhedral _ _ _) (torusTriangleDensity_mem_polyhedral _ _ _)
  have hBoundary (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property w = areaDensityBoundary ω.val ω.property 0 := by
    change areaDensityBoundary ω.val ω.property (u - v) = _
    have h₁ : torusSegmentEval a (a + b) ω.val = torusSegmentEval 0 b ω.val := by
      simpa only [zero_add, add_comm] using torusSegmentEval_add_lattice 0 b (β 0) ω.val
    have h₂ : torusSegmentEval b (a + b) ω.val = torusSegmentEval 0 a ω.val := by
      simpa only [zero_add] using torusSegmentEval_add_lattice 0 a (β 1) ω.val
    rw [map_sub, map_zero, show u = _ from rfl, show v = _ from rfl,
      areaDensityBoundary_torusTriangleDensity, areaDensityBoundary_torusTriangleDensity, h₁, h₂]
    ring
  obtain ⟨k, hk, hArea⟩ := exists_integerConstant_of_same_areaDensityBoundary
    (ae_integer_of_mem_torusPolyhedralDensities hw) zero_integerDensity hBoundary
  have hMass : (∫ q, w q ∂latticeArea basis) = signedLatticeArea basis := by
    rw [show w = u - v from rfl]
    rw [integral_congr_ae (Lp.coeFn_sub u v), Pi.sub_def,
      integral_sub (L1.integrable_coeFn u) (L1.integrable_coeFn v)]
    dsimp only [u, v]
    rw [integral_torusTriangleDensity_one, integral_torusTriangleDensity_one,
      sub_zero, sub_zero, add_sub_cancel_left, add_sub_cancel_right]
    rw [show a = basis 0 from basis.restrictScalars_apply ℤ 0,
      show b = basis 1 from basis.restrictScalars_apply ℤ 1]
    unfold signedLatticeArea parallelogramDet
    ring
  have hReal : (latticeArea basis).real univ = |signedLatticeArea basis| := by
    rw [Measure.real_def, latticeArea_univ, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hZero : (∫ q, (0 : Lp ℝ 1 (latticeArea basis)) q ∂latticeArea basis) = 0 := by
    simpa only [Pi.zero_apply, integral_zero] using
      integral_congr_ae (Lp.coeFn_zero ℝ 1 (latticeArea basis))
  rw [hMass, hZero, sub_zero, hReal] at hArea
  rw [sub_zero] at hk
  rcases lt_or_gt_of_ne (signedLatticeArea_ne_zero basis) with hn | hp
  · have hc : (k : ℝ) = -1 := by rw [← hArea, abs_of_neg hn, div_neg, div_self hn.ne]
    rw [hc] at hk
    have he : -w = Lp.const 1 (latticeArea basis) (1 : ℝ) := by
      rw [hk]
      apply Lp.ext
      filter_upwards [Lp.coeFn_neg (Lp.const 1 (latticeArea basis) (-1 : ℝ)),
        Lp.coeFn_const (p := 1) (μ := latticeArea basis) (-1 : ℝ),
        Lp.coeFn_const (p := 1) (μ := latticeArea basis) (1 : ℝ)] with q hn hc h1
      rw [hn, Pi.neg_apply, hc, h1, Function.const_apply, Function.const_apply, neg_neg]
    exact he ▸ neg_mem hw
  · have hc : (k : ℝ) = 1 := by rw [← hArea, abs_of_pos hp, div_self hp.ne']
    rw [hc] at hk
    exact hk ▸ hw

private theorem torusPolyhedralDensities_const_int (k : ℤ) :
    Lp.const 1 (latticeArea basis) (k : ℝ) ∈ torusPolyhedralDensities basis := by
  have hz : k • Lp.const 1 (latticeArea basis) (1 : ℝ) = Lp.const 1 (latticeArea basis) (k : ℝ) := by
    rw [← Int.cast_smul_eq_zsmul ℝ]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (k : ℝ) (Lp.const 1 (latticeArea basis) (1 : ℝ)),
      Lp.coeFn_const (p := 1) (μ := latticeArea basis) (1 : ℝ),
      Lp.coeFn_const (p := 1) (μ := latticeArea basis) (k : ℝ)] with q hz h1 hc
    rw [hz, Pi.smul_apply, h1, hc, Function.const_apply, Function.const_apply, smul_eq_mul, mul_one]
  rw [← hz]
  exact (torusPolyhedralDensities basis).zsmul_mem torusPolyhedralDensities_const_one k

private theorem abs_torusSegmentEval_le (a b : Plane) (ω : ContinuousOneForm basis) :
    |torusSegmentEval a b ω| ≤ ‖ω‖ * dist a b := by
  rw [torusSegmentEval, planeSegmentEval, ← Real.norm_eq_abs, dist_comm a b, dist_eq_norm]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖ω‖ * ‖b - a‖) (f := fun s => ω ((a + s • (b - a) : Plane) : Torus basis) (b - a))
    (fun s _ => ((ω ((a + s • (b - a) : Plane) : Torus basis)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (ω.norm_coe_le_norm _) (norm_nonneg _)))
  simpa only [sub_zero, abs_one, mul_one] using h

private theorem abs_polygonalLoopEval_le (P : TorusPolygonalLoop basis) (ω : ContinuousOneForm basis) :
    |P.eval ω| ≤ ‖ω‖ * P.length := by
  change |∑ j ∈ Finset.range P.edges, torusSegmentEval (P.vertex j) (P.vertex (j + 1)) ω| ≤ _
  rw [← Real.norm_eq_abs, TorusPolygonalLoop.length, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
    rw [Real.norm_eq_abs]
    exact abs_torusSegmentEval_le _ _ _)

private theorem torusAreaDensityPerimeter_densityParity_le (u : Lp ℝ 1 (latticeArea basis)) :
    torusAreaDensityPerimeter (densityParity u) ≤ torusAreaDensityPerimeter u := by
  by_cases h : torusAreaDensityPerimeter u = ∞
  · rw [h]
    exact le_top
  · obtain ⟨U, hUfin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff u).mp h
    let _ := hUfin
    obtain ⟨W, hWfin, hW, hLe⟩ := exists_torusAreaDensityParityBoundary_variation_le u U hU
    let _ := hWfin
    rw [torusAreaDensityPerimeter_eq_variation_univ _ W hW,
      torusAreaDensityPerimeter_eq_variation_univ _ U hU]
    exact hLe univ

theorem densityParity_eq_of_indicator (f : IndicatorFilling (latticeArea basis)) :
    densityParity f.val = f.val := by
  apply Lp.ext
  filter_upwards [coeFn_densityParity f.val, f.property] with q hp hf
  rw [hp]
  rcases hf with h | h
  · rw [h, densityParityValue_zero]
  · rw [h, ← Int.cast_one (R := ℝ), densityParityValue_intCast]
    norm_num

/-- The parity class of a finite sum of projected signed triangles. -/
noncomputable def torusPolyhedralParity (u : torusPolyhedralDensities basis) :
    IndicatorFilling.ComplementQuotient (latticeArea basis) :=
  IndicatorFilling.project (latticeArea basis)
    (densityParityFilling u.val (ae_integer_of_mem_torusPolyhedralDensities u.property))

/-- Every finite-perimeter indicator is approximated in `L¹`, at its
original perimeter, by the parities of finite projected triangle sums. -/
theorem exists_torusPolyhedralIndicator_approximation
    (f : IndicatorFilling (latticeArea basis)) (hFin : torusAreaDensityPerimeter f.val ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : torusPolyhedralDensities basis,
      ‖f.val - densityParity u.val‖ < ε ∧
        torusAreaDensityPerimeter (densityParity u.val) ≤ torusAreaDensityPerimeter f.val := by
  obtain ⟨U, hUfin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff f.val).mp hFin
  let _ := hUfin
  obtain ⟨J, fJ, P, hWind, hLen, v, hInt, hMass, hEval⟩ :=
    exists_finite_polygonal_approximation_of_indicator f U hU hε
  obtain ⟨u, hu⟩ := exists_torusPolyhedral_filling_of_polygonalCycles P hWind
  have hIntF : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, f.val q = k :=
    f.property.mono fun _ h => h.elim (fun h => ⟨0, by simpa only [Int.cast_zero] using h⟩)
      (fun h => ⟨1, by simpa only [Int.cast_one] using h⟩)
  obtain ⟨k, hk, _⟩ := exists_integerConstant_of_same_areaDensityBoundary
    (ae_integerDensity_sub hIntF hInt) (ae_integer_of_mem_torusPolyhedralDensities u.property)
    (fun ω => (hEval ω).trans (hu ω.val ω.property).symm)
  have hPoly : f.val - v ∈ torusPolyhedralDensities basis := by
    rw [← sub_add_cancel (f.val - v) u.val, hk]
    exact add_mem (torusPolyhedralDensities_const_int k) u.property
  refine ⟨⟨f.val - v, hPoly⟩, ?_, ?_⟩
  · have hL := (lipschitzWith_densityParity (μ := latticeArea basis)).dist_le_mul f.val (f.val - v)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, densityParity_eq_of_indicator f,
      show f.val - (f.val - v) = v by abel] at hL
    exact hL.trans_lt hMass
  · change torusAreaDensityPerimeter (densityParity (f.val - v)) ≤ torusAreaDensityPerimeter f.val
    rw [torusAreaDensityPerimeter_eq_variation_univ _ U hU]
    refine (torusAreaDensityPerimeter_densityParity_le _).trans ?_
    apply iSup_le
    intro ω
    rw [hEval ω.val, ← ENNReal.ofReal_toReal (measure_ne_top U.variation univ)]
    apply ENNReal.ofReal_le_ofReal
    have hunit : ‖ω.val.val‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr ω.property
    rw [← Real.norm_eq_abs]
    calc
      ‖∑ j, (P j).eval ω.val.val‖ ≤ ∑ j, ‖(P j).eval ω.val.val‖ := norm_sum_le _ _
      _ ≤ ∑ j, (P j).length := by
        apply Finset.sum_le_sum
        intro j _
        rw [Real.norm_eq_abs]
        exact (abs_polygonalLoopEval_le (P j) ω.val.val).trans
          (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => dist_nonneg) hunit)
      _ ≤ _ := hLen

/-- The same approximation holds in the torus flat metric after
passing to unoriented parity classes. -/
theorem exists_torusPolyhedralParity_flatApproximation
    (f : IndicatorFilling (latticeArea basis)) (hFin : torusAreaDensityPerimeter f.val ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : torusPolyhedralDensities basis,
      torusIndicatorFlatDist (IndicatorFilling.project (latticeArea basis) f) (torusPolyhedralParity u) < ε ∧
        torusIndicatorClassPerimeter (torusPolyhedralParity u) ≤ torusAreaDensityPerimeter f.val := by
  obtain ⟨u, hDist, hP⟩ := exists_torusPolyhedralIndicator_approximation f hFin hε
  let g := densityParityFilling u.val (ae_integer_of_mem_torusPolyhedralDensities u.property)
  refine ⟨u, ?_, ?_⟩
  · change torusFillingFlatCost f g < ε
    exact ((torusFillingFlatCost_comparison f g).1.trans (min_le_left _ _)).trans_lt hDist
  · change torusIndicatorClassPerimeter (IndicatorFilling.project (latticeArea basis) g) ≤ _
    rwa [torusIndicatorClassPerimeter_project]

end MinMax.FlatTorus
