import MinMax.FlatTorus.QuotientMetricAreaSingleSheet

/-! # Quotient area on a regular sheet -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The projection from a regular Borel sheet preserves the normalized
quotient area of an effective finite affine action. -/
theorem measurePreserving_orbitProjection_restrict_sheet
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (F : Set (Torus basis)) (hF : MeasurableSet F)
    (hInj : letI := A.torusMulAction; Set.InjOn (torusOrbitProjection G basis) F)
    (hImage : letI := A.torusMulAction; torusOrbitProjection G basis '' F = A.regularOrbitLocus) :
    letI := A.torusMulAction
    MeasurePreserving (torusOrbitProjection G basis) ((latticeArea basis).restrict F)
      (torusOrbitArea G basis) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  have hqm : Measurable q := (continuous_torusOrbitProjection G basis).measurable
  have hCard : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hNorm : A.normalizedOrbitMeasure (latticeArea basis) = torusOrbitArea G basis := by
    rw [normalizedOrbitMeasure, torusOrbitArea, ENNReal.ofReal_inv_of_pos hCard, ENNReal.ofReal_natCast]
  have hReg : ∀ᵐ y ∂torusOrbitArea G basis, y ∈ A.regularOrbitLocus := by
    apply ae_iff.mpr
    change torusOrbitArea G basis A.regularOrbitLocusᶜ = 0
    rw [← hNorm, A.normalizedOrbitMeasure_apply _ _ A.isOpen_regularOrbitLocus.measurableSet.compl,
      preimage_compl, A.latticeArea_preimage_regularOrbitLocus_compl hEffective, div_eq_mul_inv, zero_mul]
  refine ⟨hqm, ?_⟩
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply hqm hE, Measure.restrict_apply (hE.preimage hqm)]
  have hEInt : q ⁻¹' (E ∩ A.regularOrbitLocus) ∩ F = q ⁻¹' E ∩ F := by
    ext z
    constructor
    · rintro ⟨⟨hz, _⟩, hzF⟩
      exact ⟨hz, hzF⟩
    · rintro ⟨hz, hzF⟩
      exact ⟨⟨hz, hImage ▸ mem_image_of_mem q hzF⟩, hzF⟩
  rw [← hEInt, ← A.normalizedOrbitMeasure_apply_eq_regularSheet (latticeArea basis)
    (fun g => (A.measurePreserving_flatArea_torusMulAction g).map_eq) F hF hInj hImage
    (E ∩ A.regularOrbitLocus) (hE.inter A.isOpen_regularOrbitLocus.measurableSet) inter_subset_right, hNorm,
    inter_comm E A.regularOrbitLocus, Measure.measure_inter_eq_of_ae hReg]

/-- Every integrable signed density measured directly by quotient area
has a torus lift on the regular sheet with exactly its quotient `L¹` norm.
The lift preserves integer multiplicities. -/
theorem exists_regularSheet_lift_quotientAreaDensity
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (F : Set (Torus basis)) (hF : MeasurableSet F)
    (hInj : letI := A.torusMulAction; Set.InjOn (torusOrbitProjection G basis) F)
    (hImage : letI := A.torusMulAction; torusOrbitProjection G basis '' F = A.regularOrbitLocus) :
    letI := A.torusMulAction
    ∀ u : Lp ℝ 1 (torusOrbitArea G basis),
      ∃ v : Lp ℝ 1 (latticeArea basis),
        (v : Torus basis → ℝ) =ᵐ[latticeArea basis] F.indicator (u ∘ torusOrbitProjection G basis) ∧
        ‖v‖ = ‖u‖ ∧
        ((∀ᵐ q ∂torusOrbitArea G basis, ∃ k : ℤ, u q = k) →
          ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, v x = k) := by
  let _ := A.torusMulAction
  intro u
  let q := torusOrbitProjection G basis
  let μ := latticeArea basis
  have hmp := A.measurePreserving_orbitProjection_restrict_sheet hEffective F hF hInj hImage
  have hInt : Integrable (F.indicator (u ∘ q)) μ :=
    (integrable_indicator_iff hF).mpr (hmp.integrable_comp_of_integrable (L1.integrable_coeFn u))
  let hLp : MemLp (F.indicator (u ∘ q)) 1 μ := memLp_one_iff_integrable.mpr hInt
  let v := hLp.toLp (F.indicator (u ∘ q))
  have hv : (v : Torus basis → ℝ) =ᵐ[μ] F.indicator (u ∘ q) := hLp.coeFn_toLp
  refine ⟨v, hv, ?_, ?_⟩
  · rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hv, eLpNorm_indicator_eq_eLpNorm_restrict hF,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u) hmp]
  · intro hIntU
    have hOn : ∀ᵐ x ∂μ, x ∈ F → ∃ k : ℤ, u (q x) = k :=
      (ae_restrict_iff' hF).mp (hmp.quasiMeasurePreserving.ae hIntU)
    filter_upwards [hv, hOn] with x hx hOnx
    by_cases hmem : x ∈ F
    · rw [hx, indicator_of_mem hmem]
      exact hOnx hmem
    · exact ⟨0, by rw [hx, indicator_of_notMem hmem, Int.cast_zero]⟩

end MinMax.FlatTorus.AffineTorusAction
