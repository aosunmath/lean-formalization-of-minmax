import MinMax.FlatTorus.IndicatorBoundaryMultiplicityOne
import MinMax.FlatTorus.TorusPolyhedralMass
import MinMax.FlatTorus.TorusShortSegmentCoefficients

/-! # Least mod-two mass among all oriented segment representatives -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem withDensityᵥ_shortTorusSegmentDensity_eq_of_support_subset
    (s : Finset (ShortTorusSegment basis)) (c : ShortTorusSegment basis →₀ ℤ)
    (hc : c.support ⊆ s) :
    (shortTorusSegmentCarrierMeasure s).withDensityᵥ (shortTorusSegmentDensity s c) =
      c.sum fun P k => k • P.vectorMeasure := by
  classical
  rw [withDensityᵥ_shortTorusSegmentDensity, Finsupp.sum]
  symm
  exact Finset.sum_subset hc fun P _ hP => by rw [Finsupp.notMem_support_iff.mp hP, zero_zsmul]

private theorem norm_int_smul_le_of_even_difference {e : Plane} (he : ‖e‖ = 1)
    {p r k : ℤ} (h : r = p + k + k) (hp : ‖(p : ℝ) • e‖ ≤ 1) :
    ‖(p : ℝ) • e‖ ≤ ‖(r : ℝ) • e‖ := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hpAbs : |(p : ℝ)| ≤ 1 := by rwa [norm_smul, he, mul_one, Real.norm_eq_abs] at hp
    obtain ⟨hL, hR⟩ := abs_le.mp hpAbs
    have hpL : -1 ≤ p := by exact_mod_cast hL
    have hpR : p ≤ 1 := by exact_mod_cast hR
    have hr0 : r ≠ 0 := by omega
    have hb : (1 : ℝ) ≤ |(r : ℝ)| := by
      have hb' : (1 : ℤ) ≤ |r| := by
        by_cases h : 0 ≤ r
        · rw [abs_of_nonneg h]
          omega
        · rw [abs_of_neg (lt_of_not_ge h)]
          omega
      exact_mod_cast hb'
    exact hp.trans (by simpa only [norm_smul, he, mul_one, Real.norm_eq_abs] using hb)

/-- A multiplicity-one oriented polyhedral chain minimizes variation in
its mod-two class among all oriented segment representatives. -/
theorem variation_torusPolyhedralOneChain_le_of_restrict_hausdorff_and_even_difference
    (P U W : torusPolyhedralOneChains basis) (S : Set (Torus basis)) (hS : MeasurableSet S)
    (hP : P.val.variation = (μH[1] : Measure (Torus basis)).restrict S)
    (hU : U = P + W + W) : P.val.variation ≤ U.val.variation := by
  classical
  obtain ⟨cp, hcp⟩ := exists_shortTorusSegment_coefficients P
  obtain ⟨cu, hcu⟩ := exists_shortTorusSegment_coefficients U
  obtain ⟨cw, hcw⟩ := exists_shortTorusSegment_coefficients W
  let s := cp.support ∪ cu.support ∪ cw.support
  let C : Set (Torus basis) := ⋃ A ∈ s, A.carrier
  let ν := shortTorusSegmentCarrierMeasure s
  let D (c : ShortTorusSegment basis →₀ ℤ) := shortTorusSegmentDensity s c
  have hDp : ν.withDensityᵥ (D cp) = P.val :=
    (withDensityᵥ_shortTorusSegmentDensity_eq_of_support_subset s cp
      ((Finset.subset_union_left).trans Finset.subset_union_left)).trans hcp.symm
  have hDu : ν.withDensityᵥ (D cu) = U.val :=
    (withDensityᵥ_shortTorusSegmentDensity_eq_of_support_subset s cu
      ((Finset.subset_union_right).trans Finset.subset_union_left)).trans hcu.symm
  have hDw : ν.withDensityᵥ (D cw) = W.val :=
    (withDensityᵥ_shortTorusSegmentDensity_eq_of_support_subset s cw Finset.subset_union_right).trans hcw.symm
  have hInt (c : ShortTorusSegment basis →₀ ℤ) : Integrable (D c) ν := integrable_shortTorusSegmentDensity _ _
  have hAE : D cu =ᵐ[ν] D cp + D cw + D cw := by
    apply (hInt cu).ae_eq_of_withDensityᵥ_eq (((hInt cp).add (hInt cw)).add (hInt cw))
    rw [withDensityᵥ_add ((hInt cp).add (hInt cw)) (hInt cw), withDensityᵥ_add (hInt cp) (hInt cw), hDp, hDu, hDw]
    exact congrArg Subtype.val hU
  have hVar : P.val.variation = ν.withDensity (fun q => ‖D cp q‖ₑ) := by
    rw [← hDp, Measure.variation_withDensityᵥ (hInt cp)]
  have hVarLe : P.val.variation ≤ ν := by
    have hC : MeasurableSet C := by
      have hEqC : C = ⋃ A : s, A.val.carrier := by
        ext q
        simp only [C, mem_iUnion]
        constructor
        · rintro ⟨A, hA, hq⟩
          exact ⟨⟨A, hA⟩, hq⟩
        · rintro ⟨A, hq⟩
          exact ⟨A.val, A.property, hq⟩
      rw [hEqC]
      exact MeasurableSet.iUnion fun A : s => A.val.measurableSet_carrier
    have hRest : P.val.variation.restrict C = P.val.variation := by
      rw [hVar, restrict_withDensity hC, show ν.restrict C = ν from Measure.restrict_restrict_of_subset Subset.rfl]
    calc
      _ = ((μH[1] : Measure (Torus basis)).restrict S).restrict C := by rw [← hRest, hP]
      _ = ν.restrict S := by
        change ((μH[1] : Measure (Torus basis)).restrict S).restrict C = (μH[1].restrict C).restrict S
        rw [Measure.restrict_restrict hC, Measure.restrict_restrict hS, inter_comm]
      _ ≤ ν := Measure.restrict_le_self
  have hBound : (fun q => ‖D cp q‖ₑ) ≤ᵐ[ν] fun _ => (1 : ℝ≥0∞) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ (hInt cp).aestronglyMeasurable.enorm
    intro B hB _
    rw [← withDensity_apply _ hB, ← hVar, lintegral_const, Measure.restrict_apply_univ, one_mul]
    exact hVarLe B
  have hInequality : (fun q => ‖D cp q‖ₑ) ≤ᵐ[ν] fun q => ‖D cu q‖ₑ := by
    filter_upwards [hAE, hBound, ae_shortTorusSegment_displacements_parallel s] with q hq hBoundq hqPar
    obtain ⟨e, he, n, hn⟩ := exists_unitTangent_shortTorusSegmentDensity s q hqPar
    let p := ∑ A ∈ s, cp A * n A
    let u := ∑ A ∈ s, cu A * n A
    let w := ∑ A ∈ s, cw A * n A
    have hq' : D cu q = D cp q + D cw q + D cw q := hq
    have hPq : D cp q = (p : ℝ) • e := hn cp
    have hUq : D cu q = (u : ℝ) • e := hn cu
    have hWq : D cw q = (w : ℝ) • e := hn cw
    change ‖D cp q‖ₑ ≤ 1 at hBoundq
    have hNorm := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hBoundq
    rw [toReal_enorm, ENNReal.toReal_one] at hNorm
    have hCod : u = p + w + w := by
      have hE0 : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
      have hSc : (u : ℝ) • e = ((p : ℝ) + (w : ℝ) + (w : ℝ)) • e := by
        rw [add_smul, add_smul, ← hPq, ← hWq, ← hUq]
        exact hq'
      exact_mod_cast (smul_left_injective ℝ hE0 hSc)
    have hReal : ‖D cp q‖ ≤ ‖D cu q‖ := by
      rw [hPq, hUq]
      exact norm_int_smul_le_of_even_difference he hCod (by simpa only [hPq] using hNorm)
    exact ENNReal.coe_le_coe.mpr (show ‖D cp q‖₊ ≤ ‖D cu q‖₊ from hReal)
  rw [hVar, ← hDu, Measure.variation_withDensityᵥ (hInt cu)]
  exact withDensity_mono hInequality

/-- An oriented polyhedral representative of an indicator boundary modulo
two has variation at least that indicator boundary's variation, even when
the representative is allowed to have nonzero oriented endpoints. -/
theorem variation_torusPolyhedralIndicatorBoundary_le_of_ambient_even_difference
    (f : IndicatorFilling (latticeArea basis))
    (P U W : torusPolyhedralOneChains basis)
    (hP : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval P.val ω.val)
    (hU : U = P + W + W) : P.val.variation ≤ U.val.variation := by
  obtain ⟨S, hS, _, hV⟩ := exists_multiplicityOne_carrier_of_areaIndicatorBoundary f P.val hP
  exact variation_torusPolyhedralOneChain_le_of_restrict_hausdorff_and_even_difference P U W S hS hV hU

end MinMax.FlatTorus
