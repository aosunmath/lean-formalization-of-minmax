import MinMax.FlatTorus.TorusIndicatorLoopDecomposition
import MinMax.FlatTorus.TorusIntegerLayerCake

/-!
# Mass-additive decomposition of integral torus density boundaries

The boundary of the centered layer-cake expansion is a mass-additive
series of indicator boundaries. Concatenating their simple-loop
representations gives a mass-additive representation of the original
integer density boundary.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {basis : LatticeBasis}

/-- The integer threshold boundaries sum setwise and with exact total mass. -/
theorem integerDensity_thresholdBoundary_series
    (u : Lp ℝ 1 (latticeProbability basis)) (hu : ∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, u x = k)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val)
    (W : ℤ → VectorMeasure (Torus basis) Plane) [∀ k, IsFiniteMeasure (W k).variation]
    (hW : ∀ k : ℤ, ∀ ω : SmoothTorusOneForm basis,
      densityBoundaryTrace basis (densityThresholdFilling u k).val ω = vectorMeasureOneFormEval (W k) ω.val) :
    (∑' k, (W k).variation univ) = U.variation univ ∧ ∀ A, HasSum (fun k => W k A) (U A) := by
  have hB := integerDensity_tsum_thresholdBoundaryMass_le u hu U hU W hW
  have hFin := hB.trans_lt (measure_lt_top U.variation univ)
  obtain ⟨X, hX, hXVar⟩ := exists_vectorMeasure_hasSum_of_variation_summable W hFin
  have he : X = U := by
    apply torusVectorMeasure_ext_of_smooth_tests
    intro ω hω
    let o : SmoothTorusOneForm basis := ⟨ω, hω⟩
    let ψ : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
      LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
    let L := integralAgainstBoundedTest (latticeProbability basis) ψ
      ψ.continuous.aestronglyMeasurable (Eventually.of_forall ψ.norm_coe_le_norm)
    have hTrace (v : Lp ℝ 1 (latticeProbability basis)) : L v = densityBoundaryTrace basis v o := rfl
    have hY := L.hasSum (hasSum_centeredDensityThreshold u hu)
    simp only [hTrace, densityBoundaryTrace_centeredDensityThreshold, hW, hU] at hY
    have hPair := hasSum_vectorMeasureOneFormEval W X (fun k => measure_lt_top (W k).variation univ)
      (ENNReal.summable_toReal hFin.ne) (fun A _ => hX A) ω.continuous.measurable ω.norm_coe_le_norm
    exact hPair.unique hY
  subst X
  have hLe : U.variation univ ≤ ∑' k, (W k).variation univ := by
    simpa only [Measure.sum_apply _ MeasurableSet.univ] using hXVar univ
  exact ⟨hB.antisymm hLe, hX⟩

set_option maxHeartbeats 1000000 in
/-- The finite boundary of an integer-valued torus density admits a mass-additive simple-loop representation. -/
theorem exists_mass_additive_simpleLoopFamily_of_integerDensityBoundary
    (u : Lp ℝ 1 (latticeProbability basis)) (hu : ∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, u x = k)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val) :
    let Z := |signedLatticeArea basis| • U
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents Z ∧ D.totalLength = Z.variation.real univ := by
  let a := |signedLatticeArea basis|
  let Z := a • U
  choose W hFin hW using fun (k : ℤ) => exists_densityThresholdBoundary_of_integerDensity u hu k U hU
  let _ : ∀ k, IsFiniteMeasure (W k).variation := hFin
  obtain ⟨hMassW, hSumW⟩ := integerDensity_thresholdBoundary_series u hu U hU W hW
  let V (k : ℤ) := a • W k
  have hMassV : (∑' k, (V k).variation univ) = Z.variation univ := by
    change (∑' k, (a • W k).variation univ) = (a • U).variation univ
    simp only [VectorMeasure.variation_smul, Measure.smul_apply]
    change (∑' k, (↑‖a‖₊ : ℝ≥0∞) * (W k).variation univ) = (↑‖a‖₊ : ℝ≥0∞) * U.variation univ
    rw [ENNReal.tsum_mul_left, hMassW]
  have hZFin : Z.variation univ < ⊤ := by
    change (a • U).variation univ < ⊤
    rw [VectorMeasure.variation_smul, Measure.smul_apply]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  have hSumV (A : Set (Torus basis)) : HasSum (fun k => V k A) (Z A) := by
    have h := (hSumW A).const_smul a
    simpa only [V, Z, smul_apply] using h
  choose D hRep hLen using fun (k : ℤ) => exists_mass_additive_simpleLoopFamily_of_indicatorBoundary
    (densityThresholdFilling u k) (W k) (hW k)
  let J := Σ k : ℤ, (D k).Index
  let m (j : J) := (D j.1).loopMeasure j.2
  have hOne (k : ℤ) : (∑' j, ((D k).loopMeasure j).variation univ) = (V k).variation univ := by
    calc
      _ = ENNReal.ofReal (D k).totalLength := by
        rw [SupportedLoopFamily.totalLength, ENNReal.ofReal_tsum_of_nonneg (D k).length_nonneg (D k).summableLength]
        exact tsum_congr fun j => by rw [SupportedLoopFamily.length, ← (D k).variation_loopMeasure_univ,
          ENNReal.ofReal_toReal ((D k).variation_loopMeasure_lt_top j).ne]
      _ = _ := by
        rw [hLen k, Measure.real_def, ENNReal.ofReal_toReal]
        exact ((ENNReal.le_tsum (f := fun k => (V k).variation univ) k).trans_lt
          (hMassV.symm ▸ hZFin)).ne
  have hMass : (∑' j, (m j).variation univ) = Z.variation univ := by
    rw [ENNReal.tsum_sigma']
    simpa only [m, hOne] using hMassV
  have hMassFin : (∑' j, (m j).variation univ) < ⊤ := hMass ▸ hZFin
  obtain ⟨Y, hY, _⟩ := exists_vectorMeasure_hasSum_of_variation_summable m hMassFin
  have hTotal (A : Set (Torus basis)) (hA : MeasurableSet A) : Y A = Z A :=
    ((hY A).sigma (fun k => hRep k A hA)).unique (hSumV A)
  have hLength : Summable (fun j : J => (eVariationOn ((D j.1).loop j.2) univ).toReal) := by
    simpa only [m, SupportedLoopFamily.variation_loopMeasure_univ] using ENNReal.summable_toReal hMassFin.ne
  let E : SupportedLoopFamily (univ : Set (Torus basis)) :=
    ⟨J, inferInstance, fun j => (D j.1).base j.2, fun j => (D j.1).loop j.2,
      fun j => (D j.1).lipschitzBound j.2, fun j => (D j.1).lipschitz j.2,
      fun j => (D j.1).simple j.2, fun j => (D j.1).supported j.2, hLength⟩
  have hLoop (j : J) : E.loopMeasure j = m j := rfl
  refine ⟨E, ?_, ?_⟩
  · intro A hA
    simpa only [hLoop, hTotal A hA] using hY A
  · change (∑' j : J, (eVariationOn ((D j.1).loop j.2) univ).toReal) = Z.variation.real univ
    simp_rw [← SupportedLoopFamily.variation_loopMeasure_univ]
    rw [← ENNReal.tsum_toReal_eq (fun j : J => ((D j.1).variation_loopMeasure_lt_top j.2).ne)]
    exact congrArg ENNReal.toReal hMass

/-- A finite boundary of an integral density in flat area is a mass-additive countable sum of simple loops. -/
theorem exists_mass_additive_simpleLoopFamily_of_areaIntegerDensityBoundary
    (u : Lp ℝ 1 (latticeArea basis)) (hu : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, u x = k)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val) :
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents U ∧
      D.totalLength = U.variation.real univ := by
  let a := |signedLatticeArea basis|
  have ha : a ≠ 0 := abs_ne_zero.mpr (signedLatticeArea_ne_zero basis)
  let v := areaProbabilityDensity basis u
  have hv : ∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, v x = k := by
    filter_upwards [coeFn_areaProbabilityDensity u, hu.filter_mono (ae_latticeArea_eq_probability basis).ge]
      with x he hx
    change v x = u x at he
    rwa [he]
  let V := a⁻¹ • U
  let _ : IsFiniteMeasure V.variation := by
    change IsFiniteMeasure (a⁻¹ • U).variation
    rw [VectorMeasure.variation_smul]
    infer_instance
  have h := exists_mass_additive_simpleLoopFamily_of_integerDensityBoundary v hv V
    (densityBoundaryTrace_of_flatArea u U hU)
  change ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents (a • V) ∧
    D.totalLength = (a • V).variation.real univ at h
  have he : a • V = U := by dsimp [V]; rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  rwa [he] at h

end MinMax.FlatTorus
