import MinMax.FlatTorus.TorusRectifiableCountableCover
import MinMax.FlatTorus.TorusRectifiableCarrierNullSets
import MinMax.FlatTorus.TorusRectifiableOrientation
import MinMax.FlatTorus.TorusRectifiableSegmentCompatibility
import MinMax.FlatTorus.TorusWeightedCarrierMeasures

/-! # Presentations of integer rectifiable one-dimensional torus measures -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal symmDiff

/-- An oriented presentation by a finite-length rectifiable carrier, an
integer coefficient and a unit tangent field. The vector measure is obtained
by integrating the signed tangent with respect to length. -/
structure TorusIntegerRectifiableOne (basis : LatticeBasis) where
  carrier : Set (Torus basis)
  measurableSet_carrier : MeasurableSet carrier
  length_lt_top : (μH[1] : Measure (Torus basis)) carrier < ∞
  rectifiable : TorusArcRectifiableCarrier carrier
  multiplicity : Torus basis → ℤ
  measurable_multiplicity : Measurable multiplicity
  tangent : Torus basis → Plane
  orientation : IsTorusRectifiableOrientation carrier tangent
  integrable : Integrable (fun q => (multiplicity q : ℝ) • tangent q)
    ((μH[1] : Measure (Torus basis)).restrict carrier)

namespace TorusIntegerRectifiableOne

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The oriented vector measure defined by a presentation. -/
noncomputable def toVectorMeasure (R : TorusIntegerRectifiableOne basis) : VectorMeasure (Torus basis) Plane :=
  ((μH[1] : Measure (Torus basis)).restrict R.carrier).withDensityᵥ fun q => (R.multiplicity q : ℝ) • R.tangent q

theorem variation_toVectorMeasure (R : TorusIntegerRectifiableOne basis) :
    R.toVectorMeasure.variation = ((μH[1] : Measure (Torus basis)).restrict R.carrier).withDensity
      (fun q => ((R.multiplicity q).natAbs : ℝ≥0∞)) :=
  variation_withDensityᵥ_integerMultiplicity _ (Eventually.of_forall R.orientation.unit) R.integrable

instance (R : TorusIntegerRectifiableOne basis) : IsFiniteMeasure R.toVectorMeasure.variation := by
  rw [toVectorMeasure, Measure.variation_withDensityᵥ R.integrable]
  exact isFiniteMeasure_withDensity (hasFiniteIntegral_iff_enorm.mp R.integrable.2).ne

/-- The odd-multiplicity set after reducing coefficients modulo two. -/
def oddCarrier (R : TorusIntegerRectifiableOne basis) : Set (Torus basis) :=
  oddMultiplicityCarrier R.carrier R.multiplicity

theorem measurableSet_oddCarrier (R : TorusIntegerRectifiableOne basis) : MeasurableSet R.oddCarrier :=
  measurableSet_oddMultiplicityCarrier R.measurableSet_carrier R.measurable_multiplicity

theorem length_oddCarrier_lt_top (R : TorusIntegerRectifiableOne basis) :
    (μH[1] : Measure (Torus basis)) R.oddCarrier < ∞ :=
  (measure_mono (show R.oddCarrier ⊆ R.carrier from fun _ h => h.1)).trans_lt R.length_lt_top

/-- The ambient class of the rectifiable presentation reduced modulo two. -/
noncomputable def modTwoClass (R : TorusIntegerRectifiableOne basis) : TorusAmbientFlatChains basis :=
  (existsUnique_hasTorusRectifiableCarrierClass_oddMultiplicity R.measurableSet_carrier
    R.measurable_multiplicity R.length_lt_top R.rectifiable).exists.choose

theorem modTwoClass_spec (R : TorusIntegerRectifiableOne basis) :
    HasTorusRectifiableCarrierClass R.oddCarrier R.modTwoClass :=
  (existsUnique_hasTorusRectifiableCarrierClass_oddMultiplicity R.measurableSet_carrier
    R.measurable_multiplicity R.length_lt_top R.rectifiable).exists.choose_spec

/-- Reduction modulo two has relaxed mass, and hence flat norm, bounded
by the variation of the oriented presentation. -/
theorem hasAmbientMassBound_modTwoClass (R : TorusIntegerRectifiableOne basis) :
    HasTorusAmbientMassBound R.modTwoClass (R.toVectorMeasure.variation.real univ) := by
  have hBound := hausdorffMeasure_oddMultiplicityCarrier_le_lintegral_abs R.carrier R.multiplicity
    R.measurable_multiplicity
  have hF (q : Torus basis) : ENNReal.ofReal |(R.multiplicity q : ℝ)| = ((R.multiplicity q).natAbs : ℝ≥0∞) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact ENNReal.ofReal_natCast _
  have hMass : R.toVectorMeasure.variation univ =
      ∫⁻ q in R.carrier, ((R.multiplicity q).natAbs : ℝ≥0∞) ∂(μH[1] : Measure (Torus basis)) := by
    rw [R.variation_toVectorMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hF] at hBound
  rw [← hMass] at hBound
  refine (R.modTwoClass_spec.hasAmbientMassBound R.measurableSet_oddCarrier R.length_oddCarrier_lt_top).mono_bound ?_
  exact ENNReal.toReal_mono (measure_ne_top _ _) hBound

theorem norm_modTwoClass_le_mass (R : TorusIntegerRectifiableOne basis) :
    ‖R.modTwoClass‖ ≤ R.toVectorMeasure.variation.real univ :=
  norm_le_of_hasTorusAmbientMassBound _ R.hasAmbientMassBound_modTwoClass

/-- Equal variation measures give the same odd carrier, independently of
the choice of tangent or finite-length support. -/
theorem oddCarrier_ae_eq_of_variation_eq (R Q : TorusIntegerRectifiableOne basis)
    (h : R.toVectorMeasure.variation = Q.toVectorMeasure.variation) :
    R.oddCarrier =ᵐ[(μH[1] : Measure (Torus basis))] Q.oddCarrier := by
  let μ := (μH[1] : Measure (Torus basis))
  let S := R.carrier ∪ Q.carrier
  let ν := μ.restrict S
  let f (q : Torus basis) : ℝ≥0∞ := (R.multiplicity q).natAbs
  let g (q : Torus basis) : ℝ≥0∞ := (Q.multiplicity q).natAbs
  have hS : MeasurableSet S := R.measurableSet_carrier.union Q.measurableSet_carrier
  let _ : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact
    (measure_union_le R.carrier Q.carrier).trans_lt (ENNReal.add_lt_top.mpr ⟨R.length_lt_top, Q.length_lt_top⟩)⟩
  have hf : Measurable f := (measurable_of_countable (fun k : ℤ => (k.natAbs : ℝ≥0∞))).comp
    R.measurable_multiplicity
  have hg : Measurable g := (measurable_of_countable (fun k : ℤ => (k.natAbs : ℝ≥0∞))).comp
    Q.measurable_multiplicity
  have hD : ν.withDensity (R.carrier.indicator f) = ν.withDensity (Q.carrier.indicator g) := by
    rw [withDensity_indicator R.measurableSet_carrier, withDensity_indicator Q.measurableSet_carrier]
    have hR : ν.restrict R.carrier = μ.restrict R.carrier := by
      rw [Measure.restrict_restrict R.measurableSet_carrier, inter_eq_left.mpr subset_union_left]
    have hQ : ν.restrict Q.carrier = μ.restrict Q.carrier := by
      rw [Measure.restrict_restrict Q.measurableSet_carrier, inter_eq_left.mpr subset_union_right]
    rw [hR, hQ, ← R.variation_toVectorMeasure, ← Q.variation_toVectorMeasure]
    exact h
  have hEq := (withDensity_eq_iff_of_sigmaFinite (hf.indicator R.measurableSet_carrier).aemeasurable
    (hg.indicator Q.measurableSet_carrier).aemeasurable).mp hD
  have hParity (C : TorusIntegerRectifiableOne basis) (q : Torus basis) :
      q ∈ C.oddCarrier ↔ Odd (C.carrier.indicator (fun q => (C.multiplicity q).natAbs) q) := by
    by_cases hq : q ∈ C.carrier <;> simp [oddCarrier, oddMultiplicityCarrier, hq, Int.natAbs_odd]
  have hLocal : ∀ᵐ q ∂ν, q ∈ R.oddCarrier ↔ q ∈ Q.oddCarrier := by
    filter_upwards [hEq] with q hq
    rw [hParity R, hParity Q]
    have hc : ((R.carrier.indicator (fun q => (R.multiplicity q).natAbs) q : ℕ) : ℝ≥0∞) =
        ((Q.carrier.indicator (fun q => (Q.multiplicity q).natAbs) q : ℕ) : ℝ≥0∞) := by
      simpa only [Set.indicator, apply_ite (fun n : ℕ => (n : ℝ≥0∞)), Nat.cast_zero, f, g] using hq
    rw [show R.carrier.indicator (fun q => (R.multiplicity q).natAbs) q =
      Q.carrier.indicator (fun q => (Q.multiplicity q).natAbs) q by exact_mod_cast hc]
  rw [ae_restrict_iff' hS] at hLocal
  filter_upwards [hLocal] with q hq
  apply propext
  by_cases hqS : q ∈ S
  · exact hq hqS
  · exact iff_of_false (fun h => hqS (Or.inl h.1)) (fun h => hqS (Or.inr h.1))

theorem modTwoClass_eq_of_toVectorMeasure_eq (R Q : TorusIntegerRectifiableOne basis)
    (h : R.toVectorMeasure = Q.toVectorMeasure) : R.modTwoClass = Q.modTwoClass :=
  (R.modTwoClass_spec.of_ae_eq Q.measurableSet_oddCarrier
    (R.oddCarrier_ae_eq_of_variation_eq Q (congrArg VectorMeasure.variation h))).unique
    Q.length_oddCarrier_lt_top Q.modTwoClass_spec

/-- Extend the signed coefficient by zero to a larger carrier and express it
in the orientation chosen on that carrier. -/
theorem exists_integerMultiplicity_on_superset (R : TorusIntegerRectifiableOne basis)
    {S : Set (Torus basis)} (hRS : R.carrier ⊆ S)
    {v : Torus basis → Plane} (hv : IsTorusRectifiableOrientation S v) :
    let μ := (μH[1] : Measure (Torus basis)).restrict S
    ∃ k : Torus basis → ℤ, Measurable k ∧ Integrable (fun q => (k q : ℝ) • v q) μ ∧
      μ.withDensityᵥ (fun q => (k q : ℝ) • v q) = R.toVectorMeasure ∧
      oddMultiplicityCarrier S k = R.oddCarrier := by
  classical
  intro μ
  let ρ := (μH[1] : Measure (Torus basis)).restrict R.carrier
  let m (q : Torus basis) := if R.tangent q = v q then R.multiplicity q else -R.multiplicity q
  let k := R.carrier.indicator m
  let f (q : Torus basis) := (m q : ℝ) • v q
  have hCarrier : μ.restrict R.carrier = ρ := by
    rw [Measure.restrict_restrict R.measurableSet_carrier, inter_eq_left.mpr hRS]
  have hAligned := (hv.mono hRS).ae_eq_or_eq_neg R.measurableSet_carrier R.measurableSet_carrier
    R.rectifiable R.orientation
  have hAligned' : ∀ᵐ q ∂ρ, R.tangent q = v q ∨ R.tangent q = -v q := by
    simpa only [inter_self] using hAligned
  have hEq : (fun q => (R.multiplicity q : ℝ) • R.tangent q) =ᵐ[ρ] f := by
    filter_upwards [hAligned'] with q hq
    by_cases h : R.tangent q = v q
    · rw [h]
      simp only [f, m, ite_eq_left h]
    · rw [hq.resolve_left h]
      simp only [f, m, ite_eq_right h, Int.cast_neg, smul_neg, neg_smul]
  have hI : Integrable f ρ := R.integrable.congr hEq
  have hExt : (fun q => (k q : ℝ) • v q) = R.carrier.indicator f := by
    funext q
    by_cases hq : q ∈ R.carrier <;> simp [k, f, hq]
  have hK : Integrable (fun q => (k q : ℝ) • v q) μ := by
    rw [hExt, integrable_indicator_iff R.measurableSet_carrier]
    change Integrable f (μ.restrict R.carrier)
    rw [hCarrier]
    exact hI
  have hm : Measurable m := Measurable.ite (measurableSet_eq_fun R.orientation.measurable hv.measurable)
    R.measurable_multiplicity R.measurable_multiplicity.neg
  refine ⟨k, hm.indicator R.measurableSet_carrier, hK, ?_, ?_⟩
  · have hDense : μ.withDensityᵥ (fun q => (k q : ℝ) • v q) = ρ.withDensityᵥ f := by
      apply VectorMeasure.ext
      intro T hT
      rw [withDensityᵥ_apply hK hT, withDensityᵥ_apply hI hT, hExt,
        setIntegral_indicator R.measurableSet_carrier, ← hCarrier, Measure.restrict_restrict hT]
    exact hDense.trans (WithDensityᵥEq.congr_ae hEq).symm
  · ext q
    by_cases hq : q ∈ R.carrier
    · have hq' := hRS hq
      by_cases he : R.tangent q = v q <;> simp [k, m, oddCarrier, oddMultiplicityCarrier, hq, hq', he]
    · simp [k, oddCarrier, oddMultiplicityCarrier, hq]

/-- Integer rectifiable presentations are closed under addition, and their
ambient mod-two reductions add even when their carriers overlap. -/
theorem exists_add (R Q : TorusIntegerRectifiableOne basis) :
    ∃ U : TorusIntegerRectifiableOne basis, U.toVectorMeasure = R.toVectorMeasure + Q.toVectorMeasure ∧
      U.oddCarrier = R.oddCarrier ∆ Q.oddCarrier ∧ U.modTwoClass = R.modTwoClass + Q.modTwoClass := by
  let S := R.carrier ∪ Q.carrier
  have hS : MeasurableSet S := R.measurableSet_carrier.union Q.measurableSet_carrier
  have hLen : (μH[1] : Measure (Torus basis)) S < ∞ :=
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨R.length_lt_top, Q.length_lt_top⟩)
  have hRect : TorusArcRectifiableCarrier S := by
    let E (n : ℕ) := if n = 0 then R.carrier else Q.carrier
    apply TorusArcRectifiableCarrier.of_ae_countable_cover E
    · intro n
      by_cases hn : n = 0
      · simpa only [E, ite_eq_left hn] using R.rectifiable
      · simpa only [E, ite_eq_right hn] using Q.rectifiable
    · apply measure_mono_null (t := ∅) _ measure_empty
      rw [subset_empty_iff, sdiff_eq_empty]
      exact union_subset (fun _ hx => mem_iUnion.mpr ⟨0, by simpa only [E, ite_eq_left rfl] using hx⟩)
        (fun _ hx => mem_iUnion.mpr ⟨1, by simpa only [E, ite_eq_right (one_ne_zero : (1 : ℕ) ≠ 0)] using hx⟩)
  obtain ⟨v, hv⟩ := hRect.exists_rectifiableOrientation hS
  obtain ⟨k, hk, hkI, hkD, hkParity⟩ := R.exists_integerMultiplicity_on_superset subset_union_left hv
  obtain ⟨l, hl, hlI, hlD, hlParity⟩ := Q.exists_integerMultiplicity_on_superset subset_union_right hv
  obtain ⟨m, hm, hmI, hmD, hmParity⟩ := exists_integerMultiplicity_add_of_ae_aligned_orientations
    S hk hl hv.measurable hv.measurable hkI hlI (Eventually.of_forall fun _ => Or.inl rfl)
  let U : TorusIntegerRectifiableOne basis := ⟨S, hS, hLen, hRect, m, hm, v, hv, hmI⟩
  have hParity : U.oddCarrier = R.oddCarrier ∆ Q.oddCarrier := by rwa [hkParity, hlParity] at hmParity
  refine ⟨U, hmD.trans (congrArg₂ (· + ·) hkD hlD), hParity, ?_⟩
  have h := R.modTwoClass_spec.symmDiff R.measurableSet_oddCarrier Q.measurableSet_oddCarrier
    R.length_oddCarrier_lt_top Q.length_oddCarrier_lt_top Q.modTwoClass_spec
  exact U.modTwoClass_spec.unique U.length_oddCarrier_lt_top (hParity.symm ▸ h)

/-- The rectifiable presentation of an embedded arc has the original
oriented vector measure and the original ambient arc class. -/
theorem exists_of_embeddedArc (γ : EmbeddedTorusArc basis)
    (W : torusArcGeneratedOneChains basis)
    (hW : W.val = torusPathVectorMeasure γ.initialLift γ.path γ.projects) :
    ∃ R : TorusIntegerRectifiableOne basis, R.toVectorMeasure = W.val ∧
      R.modTwoClass = torusArcGeneratedInAmbientCompletion basis W := by
  let V := torusPathVectorMeasure γ.initialLift γ.path γ.projects
  let μ := (μH[1] : Measure (Torus basis))
  let S := range γ.path
  have hS : MeasurableSet S := (isCompact_range γ.path.continuous).isClosed.measurableSet
  have hVar : V.variation = μ.restrict S := variation_torusPathVectorMeasure_eq_hausdorffMeasure
    γ.initialLift γ.path γ.projects γ.lipschitz γ.injective.injOn
  let _ := isFiniteMeasure_variation_torusPathVectorMeasure γ.initialLift γ.path γ.projects γ.lipschitz
  have hLen : μ S < ∞ := by rw [← Measure.restrict_apply_univ, ← hVar]; exact measure_lt_top _ _
  have hRect : TorusArcRectifiableCarrier S := ⟨fun _ => γ, by
    change μ (S \ ⋃ _ : ℕ, S) = 0
    rw [sdiff_eq_empty.mpr (subset_iUnion (fun _ : ℕ => S) 0), measure_empty]⟩
  obtain ⟨v, hV, hI, hD, hUnit⟩ := exists_unit_torusArc_polar γ
  have hI' : Integrable (fun q => ((1 : ℤ) : ℝ) • v q) (μ.restrict S) := by
    rw [← hVar]
    simpa only [Int.cast_one, one_smul] using hI
  let R : TorusIntegerRectifiableOne basis := ⟨S, hS, hLen, hRect, fun _ => 1, measurable_const,
    v, γ.isTorusRectifiableOrientation_of_polar hV hUnit hI hD, hI'⟩
  have hOdd : R.oddCarrier = S := by
    ext q
    simp [R, oddCarrier, oddMultiplicityCarrier]
  refine ⟨R, ?_, ?_⟩
  · change (μ.restrict S).withDensityᵥ (fun q => ((1 : ℤ) : ℝ) • v q) = W.val
    simpa only [Int.cast_one, one_smul, ← hVar, hW] using hD
  · exact R.modTwoClass_spec.unique R.length_oddCarrier_lt_top
      (hOdd.symm ▸ γ.hasCarrierClass_range_of_arcGenerated W hW)

end TorusIntegerRectifiableOne

end MinMax.FlatTorus
