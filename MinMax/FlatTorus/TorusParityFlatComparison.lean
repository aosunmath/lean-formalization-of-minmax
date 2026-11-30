import MinMax.FlatTorus.TorusDensityPerimeter

/-!
# Flat comparison for indicator fillings

A flat decomposition controls the distance between two indicator
fillings modulo complement. The residual boundary contributes
through the torus Poincaré inequality, and the integral flat filling
contributes through the Lipschitz parity map.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The distance between two indicator choices modulo complement. -/
noncomputable def torusFillingDistance (f g : IndicatorFilling (latticeArea basis)) : ℝ :=
  min ‖f.val - g.val‖ ‖f.val - (IndicatorFilling.complement (latticeArea basis) g).val‖

private theorem torusFillingDistance_nonneg (f g : IndicatorFilling (latticeArea basis)) :
    0 ≤ torusFillingDistance f g := le_min (norm_nonneg _) (norm_nonneg _)

private theorem indicatorFilling_dist_eq_norm (f g : IndicatorFilling (latticeArea basis)) :
    dist f g = ‖f.val - g.val‖ := by rw [Subtype.dist_eq, dist_eq_norm]

/-- The Poincaré constant obtained by averaging distances to the origin. -/
noncomputable def torusFillingPoincareConstant (basis : LatticeBasis) : ℝ :=
  ∫ x : Torus basis, ‖x‖ ∂latticeProbability basis

private theorem torusFillingPoincareConstant_nonneg (basis : LatticeBasis) :
    0 ≤ torusFillingPoincareConstant basis := integral_nonneg fun _ => norm_nonneg _

private theorem indicator_complement_val_ae (f : IndicatorFilling (latticeArea basis)) :
    ∀ᵐ q ∂latticeArea basis, (IndicatorFilling.complement (latticeArea basis) f).val q = 1 - f.val q := by
  let c := Lp.const 1 (latticeArea basis) (1 : ℝ)
  filter_upwards [Lp.coeFn_sub c f.val, Lp.coeFn_const (p := 1) (μ := latticeArea basis) (1 : ℝ)] with q h hC
  change c q = 1 at hC
  change (c - f.val) q = _
  rw [h, Pi.sub_apply, hC]

private theorem integral_areaProbabilityDensity_indicator_norm (f : IndicatorFilling (latticeArea basis)) :
    (∫ q, areaProbabilityDensity basis f.val q ∂latticeProbability basis) = ‖f.val‖ / |signedLatticeArea basis| := by
  rw [integral_areaProbabilityDensity, L1.norm_eq_integral_norm]
  congr 1
  apply integral_congr_ae
  filter_upwards [f.property] with q hq
  exact (Real.norm_of_nonneg (by rcases hq with hq | hq <;> simp [hq])).symm

private theorem areaProbabilityDensity_complement_ae (f : IndicatorFilling (latticeArea basis)) :
    ∀ᵐ q ∂latticeProbability basis,
      areaProbabilityDensity basis (IndicatorFilling.complement (latticeArea basis) f).val q =
        1 - areaProbabilityDensity basis f.val q := by
  have h := (indicator_complement_val_ae f).filter_mono (ae_latticeArea_eq_probability basis).ge
  filter_upwards [coeFn_areaProbabilityDensity f.val,
    coeFn_areaProbabilityDensity (IndicatorFilling.complement (latticeArea basis) f).val, h] with q hf hc hComp
  exact hc.trans (hComp.trans (congrArg (1 - ·) hf.symm))

/-- Renormalizing a torus density divides its variation bound by the cell area. -/
theorem torusVariationBound_areaProbabilityDensity {u : Lp ℝ 1 (latticeArea basis)}
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val) :
    TorusVariationBound (areaProbabilityDensity basis u) (U.variation.real univ / |signedLatticeArea basis|) := by
  let a := |signedLatticeArea basis|
  have ha : 0 < a := abs_pos.mpr (signedLatticeArea_ne_zero basis)
  apply torusVariationBound_of_densityBoundaryTrace (div_nonneg measureReal_nonneg ha.le)
  intro ω
  have h : densityBoundaryTrace basis (areaProbabilityDensity basis u) ω =
      vectorMeasureOneFormEval U ω.val / a := by
    apply (eq_div_iff ha.ne').mpr
    rw [mul_comm]
    exact (areaDensityBoundary_eq_normalized u ω).symm.trans (hU ω)
  rw [h, norm_div, Real.norm_of_nonneg ha.le]
  calc
    _ ≤ (‖ω.val‖ * U.variation.real univ) / a := by
      apply div_le_div_of_nonneg_right _ ha.le
      rw [Real.norm_eq_abs]
      exact abs_vectorMeasureOneFormEval_le U ω.val.continuous.measurable ω.val.norm_coe_le_norm
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- The smaller of a filling and its complement has area bounded
by the torus Poincaré constant times the boundary mass. -/
theorem min_indicatorFilling_norm_le_boundaryMass (f : IndicatorFilling (latticeArea basis))
    (W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property f.val = vectorMeasureOneFormEval W ω.val) :
    min ‖f.val‖ ‖(IndicatorFilling.complement (latticeArea basis) f).val‖ ≤
      torusFillingPoincareConstant basis * W.variation.real univ := by
  let μ := latticeProbability basis
  let F := areaProbabilityDensity basis f.val
  let C := areaProbabilityDensity basis (IndicatorFilling.complement (latticeArea basis) f).val
  let a := |signedLatticeArea basis|
  let m := ∫ q, F q ∂μ
  have ha : 0 < a := abs_pos.mpr (signedLatticeArea_ne_zero basis)
  have h01 : ∀ᵐ q ∂μ, F q = 0 ∨ F q = 1 := by
    have h := f.property.filter_mono (ae_latticeArea_eq_probability basis).ge
    filter_upwards [coeFn_areaProbabilityDensity f.val, h] with q hF hQ
    exact hQ.imp (hF.trans ·) (hF.trans ·)
  have hF : Integrable F μ := L1.integrable_coeFn F
  have hm₀ : 0 ≤ m := integral_nonneg_of_ae (h01.mono fun _ h => by rcases h with h | h <;> simp [h])
  have hm₁ : m ≤ 1 := by
    have h : m ≤ ∫ _ : Torus basis, (1 : ℝ) ∂μ := integral_mono_ae hF (integrable_const 1)
      (h01.mono fun _ h => by rcases h with h | h <;> simp [h])
    simpa [μ] using h
  have hNormF : ‖f.val‖ = a * m := by
    have h := (eq_div_iff ha.ne').mp (integral_areaProbabilityDensity_indicator_norm f)
    exact h.symm.trans (mul_comm m a)
  have hMeanC : (∫ q, C q ∂μ) = 1 - m := by
    have hC := areaProbabilityDensity_complement_ae f
    rw [integral_congr_ae hC, integral_sub (integrable_const 1) hF]
    simp [μ, m]
  have hNormC : ‖(IndicatorFilling.complement (latticeArea basis) f).val‖ = a * (1 - m) := by
    have h := (eq_div_iff ha.ne').mp
      (integral_areaProbabilityDensity_indicator_norm (IndicatorFilling.complement (latticeArea basis) f))
    rw [show (∫ q, areaProbabilityDensity basis (IndicatorFilling.complement (latticeArea basis) f).val q ∂μ) =
      1 - m from hMeanC] at h
    exact h.symm.trans (mul_comm _ _)
  have hPoint : ∀ᵐ q ∂μ, min m (1 - m) ≤ ‖F q - m‖ := by
    filter_upwards [h01] with q hq
    rcases hq with hq | hq
    · rw [hq, zero_sub, norm_neg, Real.norm_of_nonneg hm₀]
      exact min_le_left _ _
    · rw [hq, Real.norm_of_nonneg (sub_nonneg.mpr hm₁)]
      exact min_le_right _ _
  have hMin : min m (1 - m) ≤ ∫ q, ‖F q - m‖ ∂μ := by
    have h := integral_mono_ae (integrable_const (min m (1 - m))) (hF.sub (integrable_const m)).norm hPoint
    simpa [μ] using h
  have hVar := torusVariationBound_areaProbabilityDensity W hW
  have hP := integral_norm_sub_average_le_of_variation hF (div_nonneg measureReal_nonneg ha.le) hVar
  rw [hNormF, hNormC, ← mul_min_of_nonneg m (1 - m) ha.le]
  calc
    _ ≤ a * ((W.variation.real univ / a) * torusFillingPoincareConstant basis) :=
      mul_le_mul_of_nonneg_left (hMin.trans hP) ha.le
    _ = _ := by field_simp [ha.ne']

private theorem indicator_distance_eq_parity_norm (f g : IndicatorFilling (latticeArea basis)) :
    torusFillingDistance f g =
      min ‖densityParity (f.val - g.val)‖
        ‖Lp.const 1 (latticeArea basis) (1 : ℝ) - densityParity (f.val - g.val)‖ := by
  let c := Lp.const 1 (latticeArea basis) (1 : ℝ)
  let h := IndicatorFilling.complement (latticeArea basis) g
  let p := densityParity (f.val - g.val)
  have hp₁ : densityParityValue 1 = 1 := by simpa using densityParityValue_intCast 1
  have hpNeg : densityParityValue (-1) = 1 := by simpa using densityParityValue_intCast (-1)
  have hPoint : ∀ᵐ q ∂latticeArea basis,
      ‖(f.val - g.val) q‖ = ‖p q‖ ∧ ‖(f.val - h.val) q‖ = ‖(c - p) q‖ := by
    filter_upwards [f.property, g.property, Lp.coeFn_sub f.val g.val, Lp.coeFn_sub f.val h.val,
      Lp.coeFn_sub c p, Lp.coeFn_const (p := 1) (μ := latticeArea basis) (1 : ℝ),
      coeFn_densityParity (f.val - g.val), indicator_complement_val_ae g] with
      q hf hg hFG hFH hCP hc hp hC
    change c q = 1 at hc
    change p q = densityParityValue ((f.val - g.val) q) at hp
    rw [hFG, hFH, hCP, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hC, hc, hp, hFG, Pi.sub_apply]
    rcases hf with hf | hf <;> rcases hg with hg | hg <;>
      norm_num [hf, hg, densityParityValue_zero, hp₁, hpNeg]
  change min ‖f.val - g.val‖ ‖f.val - h.val‖ = min ‖p‖ ‖c - p‖
  simp only [L1.norm_eq_integral_norm]
  exact congrArg₂ min (integral_congr_ae (hPoint.mono fun _ hq => hq.1))
    (integral_congr_ae (hPoint.mono fun _ hq => hq.2))

private theorem min_parity_norm_sub_le (d w : Lp ℝ 1 (latticeArea basis)) :
    let c := Lp.const 1 (latticeArea basis) (1 : ℝ)
    min ‖densityParity d‖ ‖c - densityParity d‖ ≤
      min ‖densityParity (d - w)‖ ‖c - densityParity (d - w)‖ + ‖w‖ := by
  let c := Lp.const 1 (latticeArea basis) (1 : ℝ)
  let p := densityParity d
  let q := densityParity (d - w)
  have hD : ‖p - q‖ ≤ ‖w‖ := by
    have h := (lipschitzWith_densityParity (μ := latticeArea basis)).dist_le_mul d (d - w)
    rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel, NNReal.coe_one, one_mul] at h
    exact h
  have h₀ : ‖p‖ ≤ ‖q‖ + ‖w‖ := by
    have hp : p = q + (p - q) := by abel
    nth_rw 1 [hp]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hD)
  have h₁ : ‖c - p‖ ≤ ‖c - q‖ + ‖w‖ := by
    have hp : c - p = (c - q) + (q - p) := by abel
    nth_rw 1 [hp]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_rev _ _).trans_le hD))
  change min ‖p‖ ‖c - p‖ ≤ min ‖q‖ ‖c - q‖ + ‖w‖
  rcases le_total ‖q‖ ‖c - q‖ with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans h₀
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans h₁

set_option maxHeartbeats 950000 in
/-- Every density flat decomposition of the indicator difference bounds
the distance between the corresponding fillings modulo complement. -/
theorem torusFillingDistance_le_flat_decomposition (f g : IndicatorFilling (latticeArea basis))
    (d w : Lp ℝ 1 (latticeArea basis)) (R : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure R.variation]
    (hd : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, d q = k)
    (hw : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, w q = k)
    (hparity : densityParity d = densityParity (f.val - g.val))
    (hFlat : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property d =
      vectorMeasureOneFormEval R ω.val + areaDensityBoundary ω.val ω.property w) :
    torusFillingDistance f g ≤ torusFillingPoincareConstant basis * R.variation.real univ + ‖w‖ := by
  let v := d - w
  have hv : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, v q = k := by
    filter_upwards [hd, hw, Lp.coeFn_sub d w] with q ⟨i, hi⟩ ⟨j, hj⟩ h
    exact ⟨i - j, by rw [show v q = (d - w) q from rfl, h, Pi.sub_apply, hi, hj, Int.cast_sub]⟩
  have hV (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property v = vectorMeasureOneFormEval R ω.val := by
    change areaDensityBoundary ω.val ω.property (d - w) = _
    rw [map_sub, hFlat ω, add_sub_cancel_right]
  obtain ⟨W, hWfin, hW, hMass⟩ := exists_torusAreaDensityParityBoundary_mass_le v R hV
  let _ := hWfin
  let p := densityParityFilling v hv
  have hMin := min_indicatorFilling_norm_le_boundaryMass p W hW
  have hD := min_parity_norm_sub_le d w
  rw [indicator_distance_eq_parity_norm, ← hparity]
  exact hD.trans (add_le_add
    (hMin.trans (mul_le_mul_of_nonneg_left hMass (torusFillingPoincareConstant_nonneg basis))) le_rfl)

/-- The minimum distance to the two fillings of a class detects
convergence in the complement quotient topology. -/
theorem tendsto_indicatorClass_iff_fillingDistance {f : ℕ → IndicatorFilling (latticeArea basis)}
    {a : IndicatorFilling (latticeArea basis)} :
    Tendsto (fun n => IndicatorFilling.project (latticeArea basis) (f n)) atTop
      (𝓝 (IndicatorFilling.project (latticeArea basis) a)) ↔
    Tendsto (fun n => torusFillingDistance (f n) a) atTop (𝓝 0) := by
  let μ := latticeArea basis
  let q := IndicatorFilling.project μ
  have hμ : μ univ ≠ 0 := by
    rw [latticeArea_univ]
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (signedLatticeArea_ne_zero basis))).ne'
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hOpen : IsOpen (q '' ball a ε) :=
      (IndicatorFilling.isAddQuotientCoveringMap_project μ hμ).isOpenQuotientMap.isOpenMap _ isOpen_ball
    have hSmall := h.eventually (hOpen.mem_nhds (mem_image_of_mem q (mem_ball_self hε)))
    filter_upwards [hSmall] with n hn
    obtain ⟨g, hg, he⟩ := hn
    have hd : torusFillingDistance (f n) a < ε := by
      rcases (IndicatorFilling.project_eq_iff μ).mp he.symm with he | he
      · rw [he]
        exact (min_le_left _ _).trans_lt (by rwa [← indicatorFilling_dist_eq_norm])
      · rw [he]
        apply (min_le_right _ _).trans_lt
        rw [← indicatorFilling_dist_eq_norm, (IndicatorFilling.isometry_complement μ).dist_eq]
        exact Metric.mem_ball.mp hg
    rwa [dist_zero_right, Real.norm_of_nonneg (torusFillingDistance_nonneg (f n) a)]
  · intro h
    let g (n : ℕ) := if ‖(f n).val - a.val‖ ≤ ‖(f n).val - (IndicatorFilling.complement μ a).val‖ then a
      else IndicatorFilling.complement μ a
    have hg (n : ℕ) : q (g n) = q a := by
      by_cases hLe : ‖(f n).val - a.val‖ ≤ ‖(f n).val - (IndicatorFilling.complement μ a).val‖
      · simp [g, hLe]
      · simpa [g, hLe, q] using (IndicatorFilling.project_eq_iff μ).mpr (Or.inr rfl : _ ∨
          IndicatorFilling.complement μ a = IndicatorFilling.complement μ a)
    have hDist : (fun n => dist (f n) (g n)) = fun n => torusFillingDistance (f n) a := by
      funext n
      by_cases hLe : ‖(f n).val - a.val‖ ≤ ‖(f n).val - (IndicatorFilling.complement μ a).val‖
      · rw [show g n = a from ite_eq_left hLe, indicatorFilling_dist_eq_norm, torusFillingDistance]
        exact (min_eq_left hLe).symm
      · rw [show g n = IndicatorFilling.complement μ a from ite_eq_right hLe,
          indicatorFilling_dist_eq_norm, torusFillingDistance]
        exact (min_eq_right (le_of_not_ge hLe)).symm
    apply IndicatorFilling.tendsto_project_of_dist_tendsto_zero μ hμ f g a hg
    rwa [hDist]

private def orientedFlatCosts (a : Lp ℝ 1 (latticeArea basis)) : Set ℝ :=
  {r | ∃ (d w : Lp ℝ 1 (latticeArea basis)) (R : VectorMeasure (Torus basis) Plane),
      IsFiniteMeasure R.variation ∧
      (∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, d x = k) ∧
      (∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, w x = k) ∧
      densityParity d = densityParity a ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property d =
        vectorMeasureOneFormEval R ω.val + areaDensityBoundary ω.val ω.property w) ∧
      r = R.variation.real univ + ‖w‖}

private def torusFillingFlatCosts (f g : IndicatorFilling (latticeArea basis)) : Set ℝ :=
  {r | ∃ g' : IndicatorFilling (latticeArea basis),
    IndicatorFilling.project (latticeArea basis) g' = IndicatorFilling.project (latticeArea basis) g ∧
    r ∈ orientedFlatCosts (f.val - g'.val)}

/-- The infimum of residual mass plus filling mass in the torus density model. -/
noncomputable def torusFillingFlatCost (f g : IndicatorFilling (latticeArea basis)) : ℝ :=
  sInf (torusFillingFlatCosts f g)

private theorem torusFillingFlatCosts_nonneg (f g : IndicatorFilling (latticeArea basis))
    {r : ℝ} (hr : r ∈ torusFillingFlatCosts f g) : 0 ≤ r := by
  obtain ⟨g', _, d, w, R, _, _, _, _, _, rfl⟩ := hr
  exact add_nonneg measureReal_nonneg (norm_nonneg _)

private theorem orientedFlatCosts_neg {a : Lp ℝ 1 (latticeArea basis)}
    (ha : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, a x = k)
    {r : ℝ} (hr : r ∈ orientedFlatCosts a) :
    r ∈ orientedFlatCosts (-a) := by
  obtain ⟨d, w, R, hR, hd, hw, hp, hBound, rfl⟩ := hr
  refine ⟨-d, -w, -R, VectorMeasure.variation_neg R ▸ hR,
    ae_integerDensity_neg hd, ae_integerDensity_neg hw, ?_, fun ω => ?_, ?_⟩
  · rw [densityParity_neg _ hd, densityParity_neg _ ha, hp]
  · rw [map_neg, hBound ω, vectorMeasureOneFormEval_neg, map_neg, neg_add]
  · rw [VectorMeasure.variation_neg, norm_neg]

private theorem exists_orientedFlatCosts_add_le {a b : Lp ℝ 1 (latticeArea basis)}
    (ha : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, a x = k)
    (hb : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, b x = k)
    {r s : ℝ} (hr : r ∈ orientedFlatCosts a) (hs : s ∈ orientedFlatCosts b) :
    ∃ t ∈ orientedFlatCosts (a + b), t ≤ r + s := by
  obtain ⟨d, w, R, hR, hd, hw, hp, hBound, rfl⟩ := hr
  obtain ⟨e, v, S, hS, he, hv, hq, hEval, rfl⟩ := hs
  let _ := hR
  let _ := hS
  have hFin : IsFiniteMeasure (R + S).variation :=
    isFiniteMeasure_of_le (R.variation + S.variation) VectorMeasure.variation_add_le
  refine ⟨_, ⟨d + e, w + v, R + S, hFin, ae_integerDensity_add hd he,
    ae_integerDensity_add hw hv, ?_, fun ω => ?_, rfl⟩, ?_⟩
  · rw [← densityParity_add_parities d e hd he, hp, hq, densityParity_add_parities a b ha hb]
  · rw [map_add, hBound ω, hEval ω,
      vectorMeasureOneFormEval_add R S ω.val.continuous.measurable ω.val.norm_coe_le_norm, map_add]
    abel
  · have hMass : (R + S).variation.real univ ≤ R.variation.real univ + S.variation.real univ := by
      have h := ENNReal.toReal_mono (measure_ne_top (R.variation + S.variation) univ)
        (Measure.le_iff'.mp (VectorMeasure.variation_add_le (μ := R) (ν := S)) univ)
      rwa [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    linarith only [hMass, norm_add_le w v]

private theorem indicator_ae_integer (f : IndicatorFilling (latticeArea basis)) :
    ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, f.val x = k :=
  f.property.mono fun _ h => h.elim (fun hz => ⟨0, by simpa using hz⟩)
    (fun ho => ⟨1, by simpa using ho⟩)

private theorem norm_indicator_sub_mem_flatCosts (f g g' : IndicatorFilling (latticeArea basis))
    (h : IndicatorFilling.project (latticeArea basis) g' = IndicatorFilling.project (latticeArea basis) g) :
    ‖f.val - g'.val‖ ∈ torusFillingFlatCosts f g := by
  let d := f.val - g'.val
  have hd : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, d x = k :=
    ae_integerDensity_sub (indicator_ae_integer f) (indicator_ae_integer g')
  refine ⟨g', h, d, d, 0, by simp only [VectorMeasure.variation_zero]; infer_instance, hd, hd, rfl, fun ω => ?_, ?_⟩
  · simp only [vectorMeasureOneFormEval_zero, zero_add]
  · simp [d]

private theorem torusFillingDistance_congr_right (f g g' : IndicatorFilling (latticeArea basis))
    (h : IndicatorFilling.project (latticeArea basis) g' = IndicatorFilling.project (latticeArea basis) g) :
    torusFillingDistance f g' = torusFillingDistance f g := by
  rcases (IndicatorFilling.project_eq_iff (latticeArea basis)).mp h with rfl | rfl
  · rfl
  · simp only [torusFillingDistance, IndicatorFilling.complement_complement, min_comm]

private theorem torusFillingFlatCost_nonneg (f g : IndicatorFilling (latticeArea basis)) :
    0 ≤ torusFillingFlatCost f g :=
  le_csInf ⟨_, norm_indicator_sub_mem_flatCosts f g g rfl⟩
    fun _ hr => torusFillingFlatCosts_nonneg f g hr

/-- Reversing the two fillings preserves the flat cost. -/
theorem torusFillingFlatCost_comm (f g : IndicatorFilling (latticeArea basis)) :
    torusFillingFlatCost f g = torusFillingFlatCost g f := by
  let μ := latticeArea basis
  let C := IndicatorFilling.complement μ
  suffices ∀ a b : IndicatorFilling μ, torusFillingFlatCosts a b ⊆ torusFillingFlatCosts b a by
    rw [torusFillingFlatCost, torusFillingFlatCost, Subset.antisymm (this f g) (this g f)]
  rintro a b r ⟨b', hb', hr⟩
  rcases (IndicatorFilling.project_eq_iff μ).mp hb' with hb | hb
  · subst b'
    refine ⟨a, rfl, ?_⟩
    rw [← neg_sub]
    exact orientedFlatCosts_neg (ae_integerDensity_sub (indicator_ae_integer a) (indicator_ae_integer b)) hr
  · subst b'
    refine ⟨C a, (IndicatorFilling.project_eq_iff μ).mpr (Or.inr rfl), ?_⟩
    have hEq : b.val - (C a).val = a.val - (C b).val := by
      change b.val - (Lp.const 1 μ (1 : ℝ) - a.val) = a.val - (Lp.const 1 μ (1 : ℝ) - b.val)
      abel
    rwa [hEq]

/-- Changing either filling by its complement preserves the flat cost. -/
theorem torusFillingFlatCost_congr (f g f' g' : IndicatorFilling (latticeArea basis))
    (hf : IndicatorFilling.project (latticeArea basis) f = IndicatorFilling.project (latticeArea basis) f')
    (hg : IndicatorFilling.project (latticeArea basis) g = IndicatorFilling.project (latticeArea basis) g') :
    torusFillingFlatCost f g = torusFillingFlatCost f' g' := by
  have hRight (a b c : IndicatorFilling (latticeArea basis))
      (h : IndicatorFilling.project (latticeArea basis) b = IndicatorFilling.project (latticeArea basis) c) :
      torusFillingFlatCost a b = torusFillingFlatCost a c := by
    apply congrArg sInf
    ext r
    simp only [torusFillingFlatCosts, mem_ofPred_eq, h]
  calc
    _ = torusFillingFlatCost f g' := hRight f g g' hg
    _ = torusFillingFlatCost g' f := torusFillingFlatCost_comm _ _
    _ = torusFillingFlatCost g' f' := hRight g' f f' hf
    _ = _ := torusFillingFlatCost_comm _ _

private theorem exists_torusFillingFlatCosts_add_le
    (f g h : IndicatorFilling (latticeArea basis)) {r s : ℝ}
    (hr : r ∈ torusFillingFlatCosts f g) (hs : s ∈ torusFillingFlatCosts g h) :
    ∃ t ∈ torusFillingFlatCosts f h, t ≤ r + s := by
  let μ := latticeArea basis
  let C := IndicatorFilling.complement μ
  obtain ⟨g', hg', hr⟩ := hr
  obtain ⟨h', hh', hs⟩ := hs
  have hSum (k : IndicatorFilling μ)
      (hk : IndicatorFilling.project μ k = IndicatorFilling.project μ h)
      (hc : s ∈ orientedFlatCosts (g'.val - k.val)) :
      ∃ t ∈ torusFillingFlatCosts f h, t ≤ r + s := by
    obtain ⟨t, ht, hLe⟩ := exists_orientedFlatCosts_add_le
      (ae_integerDensity_sub (indicator_ae_integer f) (indicator_ae_integer g'))
      (ae_integerDensity_sub (indicator_ae_integer g') (indicator_ae_integer k)) hr hc
    exact ⟨t, ⟨k, hk, by simpa only [sub_add_sub_cancel] using ht⟩, hLe⟩
  rcases (IndicatorFilling.project_eq_iff μ).mp hg' with rfl | rfl
  · exact hSum h' hh' hs
  · apply hSum (C h') ((IndicatorFilling.project_eq_iff μ).mpr (Or.inr rfl) |>.trans hh')
    have hEq : (C g).val - (C h').val = -(g.val - h'.val) := by
      change (Lp.const 1 μ (1 : ℝ) - g.val) - (Lp.const 1 μ (1 : ℝ) - h'.val) = _
      abel
    rw [hEq]
    exact orientedFlatCosts_neg (ae_integerDensity_sub (indicator_ae_integer g) (indicator_ae_integer h')) hs

/-- The flat cost satisfies the triangle inequality on filling classes. -/
theorem torusFillingFlatCost_triangle (f g h : IndicatorFilling (latticeArea basis)) :
    torusFillingFlatCost f h ≤ torusFillingFlatCost f g + torusFillingFlatCost g h := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := exists_lt_of_csInf_lt ⟨_, norm_indicator_sub_mem_flatCosts f g g rfl⟩
    (lt_add_of_pos_right (torusFillingFlatCost f g) (half_pos hε))
  obtain ⟨s, hs, hsε⟩ := exists_lt_of_csInf_lt ⟨_, norm_indicator_sub_mem_flatCosts g h h rfl⟩
    (lt_add_of_pos_right (torusFillingFlatCost g h) (half_pos hε))
  obtain ⟨t, ht, htLe⟩ := exists_torusFillingFlatCosts_add_le f g h hr hs
  have htInf : torusFillingFlatCost f h ≤ t :=
    csInf_le ⟨0, fun _ hu => torusFillingFlatCosts_nonneg f h hu⟩ ht
  linarith only [hrε, hsε, htLe, htInf]

private def indicatorFlatCosts (f g : IndicatorFilling (latticeArea basis)) : Set ℝ :=
  {r | ∃ g' : IndicatorFilling (latticeArea basis),
    IndicatorFilling.project (latticeArea basis) g' = IndicatorFilling.project (latticeArea basis) g ∧
    ∃ e v : IndicatorFilling (latticeArea basis), torusAreaDensityPerimeter e.val ≠ ∞ ∧
      densityParity (e.val + v.val) = densityParity (f.val - g'.val) ∧
      r = (torusAreaDensityPerimeter e.val).toReal + ‖v.val‖}

private theorem indicatorFlatCosts_subset (f g : IndicatorFilling (latticeArea basis)) :
    indicatorFlatCosts f g ⊆ torusFillingFlatCosts f g := by
  rintro r ⟨g', hg', e, v, hFin, hParity, rfl⟩
  obtain ⟨R, hRfin, hR⟩ := (torusAreaDensityPerimeter_ne_top_iff e.val).mp hFin
  let _ := hRfin
  refine ⟨g', hg', e.val + v.val, v.val, R, hRfin,
    ae_integerDensity_add (indicator_ae_integer e) (indicator_ae_integer v),
    indicator_ae_integer v, hParity, fun ω => ?_, ?_⟩
  · rw [map_add, hR ω]
  · rw [torusAreaDensityPerimeter_eq_variation_univ e.val R hR, Measure.real_def]

private theorem exists_indicatorFlatCosts_le (f g : IndicatorFilling (latticeArea basis))
    {r : ℝ} (hr : r ∈ torusFillingFlatCosts f g) :
    ∃ s ∈ indicatorFlatCosts f g, s ≤ r := by
  obtain ⟨g', hg', d, w, R, hRfin, hd, hw, hParity, hBound, rfl⟩ := hr
  let _ := hRfin
  let u := d - w
  have hu := ae_integerDensity_sub hd hw
  have hU (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval R ω.val := by
    change areaDensityBoundary ω.val ω.property (d - w) = _
    rw [map_sub, hBound ω, add_sub_cancel_right]
  obtain ⟨S, hSfin, hS, hMass⟩ := exists_torusAreaDensityParityBoundary_mass_le u R hU
  let e := densityParityFilling u hu
  let v := densityParityFilling w hw
  let _ := hSfin
  have hPer := torusAreaDensityPerimeter_eq_variation_univ e.val S hS
  have hFin : torusAreaDensityPerimeter e.val ≠ ∞ := hPer.trans_ne (measure_ne_top _ _)
  have he : densityParity (e.val + v.val) = densityParity (f.val - g'.val) := by
    change densityParity (densityParity u + densityParity w) = _
    rw [densityParity_add_parities u w hu hw, show u + w = d from sub_add_cancel d w, hParity]
  refine ⟨_, ⟨g', hg', e, v, hFin, he, rfl⟩, ?_⟩
  rw [hPer]
  exact add_le_add hMass (norm_densityParity_le w)

/-- In the density model, both terms of a flat decomposition can be taken
as indicators. The residual cost is its perimeter and the filling cost
is its area. -/
theorem torusFillingFlatCost_eq_inf_indicator (f g : IndicatorFilling (latticeArea basis)) :
    torusFillingFlatCost f g = sInf
      {r | ∃ g' : IndicatorFilling (latticeArea basis),
        IndicatorFilling.project (latticeArea basis) g' = IndicatorFilling.project (latticeArea basis) g ∧
        ∃ e v : IndicatorFilling (latticeArea basis), torusAreaDensityPerimeter e.val ≠ ∞ ∧
          densityParity (e.val + v.val) = densityParity (f.val - g'.val) ∧
          r = (torusAreaDensityPerimeter e.val).toReal + ‖v.val‖} := by
  change sInf (torusFillingFlatCosts f g) = sInf (indicatorFlatCosts f g)
  have h := norm_indicator_sub_mem_flatCosts f g g rfl
  obtain ⟨s, hs, _⟩ := exists_indicatorFlatCosts_le f g h
  have hBdd : BddBelow (torusFillingFlatCosts f g) :=
    ⟨0, fun _ hr => torusFillingFlatCosts_nonneg f g hr⟩
  refine le_antisymm (le_csInf ⟨s, hs⟩ fun r hr =>
    csInf_le hBdd (indicatorFlatCosts_subset f g hr)) ?_
  apply le_csInf ⟨_, h⟩
  intro r hr
  obtain ⟨a, ha, hLe⟩ := exists_indicatorFlatCosts_le f g hr
  exact (csInf_le (hBdd.mono (indicatorFlatCosts_subset f g)) ha).trans hLe

/-- The density flat cost and the minimum filling distance bound each
other with a constant depending only on the torus. -/
theorem torusFillingFlatCost_comparison (f g : IndicatorFilling (latticeArea basis)) :
    torusFillingFlatCost f g ≤ torusFillingDistance f g ∧
    torusFillingDistance f g ≤ max 1 (torusFillingPoincareConstant basis) * torusFillingFlatCost f g := by
  let g' := IndicatorFilling.complement (latticeArea basis) g
  have hProj : IndicatorFilling.project (latticeArea basis) g' = IndicatorFilling.project (latticeArea basis) g :=
    (IndicatorFilling.project_eq_iff (latticeArea basis)).mpr (Or.inr rfl)
  have h₁ := norm_indicator_sub_mem_flatCosts f g g rfl
  have h₂ := norm_indicator_sub_mem_flatCosts f g g' hProj
  have hBound : BddBelow (torusFillingFlatCosts f g) := ⟨0, fun _ hr => torusFillingFlatCosts_nonneg f g hr⟩
  refine ⟨le_min (csInf_le hBound h₁) (csInf_le hBound h₂), ?_⟩
  let C := max 1 (torusFillingPoincareConstant basis)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  change torusFillingDistance f g ≤ C * torusFillingFlatCost f g
  rw [mul_comm C]
  apply (div_le_iff₀ hC).mp
  change torusFillingDistance f g / C ≤ sInf (torusFillingFlatCosts f g)
  apply le_csInf ⟨_, h₁⟩
  intro r hr
  obtain ⟨g'', hg, d, w, R, hR, hd, hw, hp, hFlat, rfl⟩ := hr
  let _ := hR
  apply (div_le_iff₀ hC).mpr
  rw [← torusFillingDistance_congr_right f g g'' hg]
  calc
    _ ≤ torusFillingPoincareConstant basis * R.variation.real univ + ‖w‖ :=
      torusFillingDistance_le_flat_decomposition f g'' d w R hd hw hp hFlat
    _ ≤ C * R.variation.real univ + C * ‖w‖ := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg)
      (by
        have hOne : 1 ≤ C := le_max_left _ _
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (norm_nonneg w))
    _ = _ := by ring

/-- Flat cost on complement classes, independent of the two orientations. -/
noncomputable def torusIndicatorFlatDist (a b : IndicatorFilling.ComplementQuotient (latticeArea basis)) : ℝ :=
  Quotient.liftOn₂' a b torusFillingFlatCost fun f g f' g' hf hg =>
    torusFillingFlatCost_congr f g f' g' (Quotient.sound' hf) (Quotient.sound' hg)

@[simp] theorem torusIndicatorFlatDist_project (f g : IndicatorFilling (latticeArea basis)) :
    torusIndicatorFlatDist (IndicatorFilling.project (latticeArea basis) f)
      (IndicatorFilling.project (latticeArea basis) g) = torusFillingFlatCost f g :=
  rfl

/-- The flat distance is a metric and induces the existing quotient topology. -/
@[instance_reducible]
noncomputable def torusIndicatorFlatMetric : MetricSpace (IndicatorFilling.ComplementQuotient (latticeArea basis)) := by
  let μ := latticeArea basis
  let q := IndicatorFilling.project μ
  let d := torusIndicatorFlatDist (basis := basis)
  let K := max 1 (torusFillingPoincareConstant basis)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  refine MetricSpace.ofDistTopology d ?_ ?_ ?_ ?_ ?_
  · intro a
    obtain ⟨f, rfl⟩ := hq.surjective a
    change torusFillingFlatCost f f = 0
    refine le_antisymm ((torusFillingFlatCost_comparison f f).1.trans ?_)
      (torusFillingFlatCost_nonneg f f)
    simpa only [torusFillingDistance, sub_self, norm_zero] using min_le_left (0 : ℝ) _
  · intro a b
    obtain ⟨f, rfl⟩ := hq.surjective a
    obtain ⟨g, rfl⟩ := hq.surjective b
    exact torusFillingFlatCost_comm f g
  · intro a b c
    obtain ⟨f, rfl⟩ := hq.surjective a
    obtain ⟨g, rfl⟩ := hq.surjective b
    obtain ⟨h, rfl⟩ := hq.surjective c
    exact torusFillingFlatCost_triangle f g h
  · intro S
    rw [← hq.isCoinducing.isOpen_preimage]
    constructor
    · intro hs a ha
      obtain ⟨f, rfl⟩ := hq.surjective a
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs f ha
      refine ⟨ε / K, div_pos hε hK, fun b hb => ?_⟩
      obtain ⟨g, rfl⟩ := hq.surjective b
      have hg : torusFillingFlatCost f g < ε / K := hb
      have hm : torusFillingDistance f g < ε :=
        (torusFillingFlatCost_comparison f g).2.trans_lt
          ((mul_comm K (torusFillingFlatCost f g)).trans_lt ((lt_div_iff₀ hK).mp hg))
      rcases min_lt_iff.mp hm with hm | hm
      · apply hball
        rwa [mem_ball, dist_comm, indicatorFilling_dist_eq_norm]
      · have hc : q (IndicatorFilling.complement μ g) = q g :=
          (IndicatorFilling.project_eq_iff μ).mpr (Or.inr rfl)
        rw [← hc]
        apply hball
        rwa [mem_ball, dist_comm, indicatorFilling_dist_eq_norm]
    · intro hs
      apply Metric.isOpen_iff.mpr
      intro f hf
      obtain ⟨ε, hε, hball⟩ := hs (q f) hf
      refine ⟨ε, hε, fun g hg => hball (q g) ?_⟩
      change torusFillingFlatCost f g < ε
      refine (torusFillingFlatCost_comparison f g).1.trans_lt ((min_le_left _ _).trans_lt ?_)
      rwa [mem_ball, dist_comm, indicatorFilling_dist_eq_norm] at hg
  · intro a b hab
    obtain ⟨f, rfl⟩ := hq.surjective a
    obtain ⟨g, rfl⟩ := hq.surjective b
    change torusFillingFlatCost f g = 0 at hab
    have hLe := (torusFillingFlatCost_comparison f g).2
    rw [hab, mul_zero] at hLe
    rcases min_le_iff.mp hLe with h | h
    · exact congrArg q (Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp h)))
    · exact (IndicatorFilling.project_eq_iff μ).mpr
        (Or.inr (Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp h))))

/-- In the density model, vanishing flat cost is equivalent to convergence
of the corresponding unoriented filling classes. -/
theorem tendsto_indicatorClass_iff_flatCost {f : ℕ → IndicatorFilling (latticeArea basis)}
    {a : IndicatorFilling (latticeArea basis)} :
    Tendsto (fun n => IndicatorFilling.project (latticeArea basis) (f n)) atTop
      (𝓝 (IndicatorFilling.project (latticeArea basis) a)) ↔
    Tendsto (fun n => torusFillingFlatCost (f n) a) atTop (𝓝 0) := by
  rw [tendsto_indicatorClass_iff_fillingDistance]
  constructor
  · exact fun h => squeeze_zero (fun n => torusFillingFlatCost_nonneg (f n) a)
      (fun n => (torusFillingFlatCost_comparison (f n) a).1) h
  · intro h
    have h' := h.const_mul (max 1 (torusFillingPoincareConstant basis))
    rw [mul_zero] at h'
    exact squeeze_zero (fun n => torusFillingDistance_nonneg (f n) a)
      (fun n => (torusFillingFlatCost_comparison (f n) a).2) h'

end MinMax.FlatTorus
