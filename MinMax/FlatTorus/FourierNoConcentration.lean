import MinMax.FlatTorus.FourierPerimeter
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Local perimeter bounds for Fourier fillings

The variation of a derivative along a lattice basis vector has a uniformly
bounded transverse marginal. Two independent directions then bound the
perimeter in each small ball.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private theorem measure_le_of_integral_le_nonneg {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ ψ : C(X, ℝ), 0 ≤ ψ → ∫ x, ψ x ∂μ ≤ ∫ x, ψ x ∂ν) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isCompact μ]
  refine iSup_le fun k => iSup_le fun hks => iSup_le fun hk => ?_
  trans ν k
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨u, hku, hu, hνu⟩ := exists_isOpen_le_add k ν
      (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
    obtain ⟨ψ, hψk, _, hψu, hψ01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hk hu hku
    have hint (m : Measure X) [IsFiniteMeasure m] : Integrable ψ m :=
      ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlo (x : X) : k.indicator (fun _ => (1 : ℝ)) x ≤ ψ x := by
      by_cases hx : x ∈ k
      · simp [hx, hψk hx]
      · simp [hx, (hψ01 x).1]
    have hhi (x : X) : ψ x ≤ u.indicator (fun _ => (1 : ℝ)) x := by
      by_cases hx : x ∈ tsupport ψ
      · simp [hψu hx, (hψ01 x).2]
      · simp [image_eq_zero_of_notMem_tsupport hx, Set.indicator_nonneg]
    have hreal : μ.real k ≤ ν.real u := by
      rw [← integral_indicator_one hk.measurableSet, ← integral_indicator_one hu.measurableSet]
      exact (integral_mono ((integrable_const _).indicator hk.measurableSet) (hint μ) hlo).trans
        ((h ψ fun x => (hψ01 x).1).trans
          (integral_mono (hint ν) ((integrable_const _).indicator hu.measurableSet) hhi))
    exact ((ENNReal.toReal_le_toReal (measure_ne_top μ k) (measure_ne_top ν u)).mp hreal).trans hνu
  · exact measure_mono hks

variable (basis : LatticeBasis)

private theorem torusPhase_latticeLine_self (w : lattice basis) (t : UnitAddCircle) :
    torusPhase basis w (latticeLine basis w t) = 0 := by
  let a : ℝ := AddCircle.equivIco (1 : ℝ) 0 t
  rw [show t = (a : UnitAddCircle) from AddCircle.coe_equivIco.symm,
    latticeLine_coe, torusPhase_coe]
  simp [detInBasis_apply, mul_comm]

private theorem measurePreserving_basisPhase (i : Fin 2) :
    MeasurePreserving (torusPhase basis (latticeBasisVector basis i))
      (latticeProbability basis) (volume : Measure UnitAddCircle) := by
  let v := (volume : Measure UnitAddCircle)
  let : IsProbabilityMeasure v := ⟨by simp [v, AddCircle.measure_univ]⟩
  let : v.IsNegInvariant := by
    let : v.IsAddHaarMeasure := by dsimp [v]; infer_instance
    infer_instance
  have hm := (continuous_torusPhase basis (latticeBasisVector basis i)).measurable
  refine ⟨hm, ?_⟩
  rw [latticeProbability, Measure.map_map hm (continuous_latticeCoordinates basis).measurable]
  change (v.prod v).map (torusPhase basis (latticeBasisVector basis i) ∘ latticeCoordinates basis) = v
  fin_cases i
  · have hp : torusPhase basis (latticeBasisVector basis 0) ∘ latticeCoordinates basis =
        (Prod.snd : UnitAddCircle × UnitAddCircle → UnitAddCircle) := by
      ext ⟨s, t⟩
      exact torusPhase_latticeCoordinates_zero s t
    change (v.prod v).map (torusPhase basis (latticeBasisVector basis 0) ∘
      latticeCoordinates basis) = v
    rw [hp]
    exact (measurePreserving_snd (μ := v) (ν := v)).map_eq
  · have hp : torusPhase basis (latticeBasisVector basis 1) ∘ latticeCoordinates basis =
        (fun t : UnitAddCircle => -t) ∘ Prod.fst := by
      ext ⟨s, t⟩
      exact torusPhase_latticeCoordinates_one s t
    change (v.prod v).map (torusPhase basis (latticeBasisVector basis 1) ∘
      latticeCoordinates basis) = v
    rw [hp]
    exact ((Measure.measurePreserving_neg v).comp
      (measurePreserving_fst (μ := v) (ν := v))).map_eq

private theorem dist_torusPhase_le (w : lattice basis) (x y : Torus basis) :
    dist (torusPhase basis w x) (torusPhase basis w y) ≤
      ‖(detInBasis basis w).toContinuousLinearMap‖ * dist x y := by
  let D := (detInBasis basis w).toContinuousLinearMap
  let q : NormedAddGroupHom Plane UnitAddCircle :=
    { __ := (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
        D.toLinearMap.toAddMonoidHom
      bound' := ⟨‖D‖, fun z => QuotientAddGroup.norm_mk_le_norm.trans (D.le_opNorm z)⟩ }
  have hk (z : Plane) (hz : z ∈ (lattice basis).toAddSubgroup) : q z = 0 := by
    change (((detInBasis basis w) z : ℝ) : UnitAddCircle) = 0
    rw [← torusPhase_coe, (QuotientAddGroup.eq_zero_iff _).mpr hz, map_zero]
  have hnorm : ‖q‖ ≤ ‖D‖ :=
    NormedAddGroupHom.opNorm_le_bound _ (norm_nonneg _)
      (fun z => QuotientAddGroup.norm_mk_le_norm.trans (D.le_opNorm z))
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  have h := QuotientAddGroup.norm_lift_apply_le q hk (x - y)
  exact h.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

namespace LatticePolygon

variable {basis} (P : LatticePolygon basis)

/-- The transverse marginal of a directional variation measure is bounded
by circle length times the rotated directional width. -/
theorem map_fourierSignedDerivative_variation_le (f : P.continuousRealFourierSpace) (i : Fin 2) :
    ((P.fourierSignedDerivative f (basis i)).variation.map
        (torusPhase basis (latticeBasisVector basis i))) ≤
      ENNReal.ofReal (P.directionalWidth (clockwiseQuarterTurn (basis i))) •
        (volume : Measure UnitAddCircle) := by
  let w := latticeBasisVector basis i
  let q := torusPhase basis w
  let μ := (P.fourierSignedDerivative f (basis i)).variation
  let W := P.directionalWidth (clockwiseQuarterTurn (basis i))
  let : IsFiniteMeasure μ := by
    dsimp [μ]
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hq := continuous_torusPhase basis w
  have hW : 0 ≤ W := mul_nonneg (by norm_num) (P.support_nonneg _)
  let : IsFiniteMeasure (ENNReal.ofReal W • (volume : Measure UnitAddCircle)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  apply measure_le_of_integral_le_nonneg
  intro ψ hψ
  rw [integral_map hq.measurable.aemeasurable ψ.continuous.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal hW, smul_eq_mul]
  let B : C(Torus basis, ℝ) := ⟨ψ ∘ q, ψ.continuous.comp hq⟩
  have hB : 0 ≤ B := fun x => hψ (q x)
  have hinv (x : Torus basis) (t : UnitAddCircle) : B (x + latticeLine basis w t) = B x := by
    change ψ (q (x + latticeLine basis w t)) = ψ (q x)
    rw [map_add, torusPhase_latticeLine_self, add_zero]
  have hm := P.integral_fourierSignedDerivative_variation_le_weighted f w B hB hinv
  have hmap : ∫ x, B x ∂latticeProbability basis = ∫ t : UnitAddCircle, ψ t := by
    change ∫ x, ψ (q x) ∂latticeProbability basis = _
    rw [← integral_map hq.measurable.aemeasurable ψ.continuous.aestronglyMeasurable,
      (measurePreserving_basisPhase basis i).map_eq]
  rwa [hmap] at hm

private theorem fourierSignedDerivative_variation_real_closedBall_le
    (f : P.continuousRealFourierSpace) (i : Fin 2) (x : Torus basis)
    {r : ℝ} (hr : 0 ≤ r) :
    (P.fourierSignedDerivative f (basis i)).variation.real (Metric.closedBall x r) ≤
      (2 * P.directionalWidth (clockwiseQuarterTurn (basis i)) *
        ‖(detInBasis basis (basis i)).toContinuousLinearMap‖) * r := by
  let w := latticeBasisVector basis i
  let q := torusPhase basis w
  let μ := (P.fourierSignedDerivative f (basis i)).variation
  let W := P.directionalWidth (clockwiseQuarterTurn (basis i))
  let D := (detInBasis basis (basis i)).toContinuousLinearMap
  let k := Metric.closedBall (q x) (‖D‖ * r)
  have hW : 0 ≤ W := mul_nonneg (by norm_num) (P.support_nonneg _)
  have hk : Metric.closedBall x r ⊆ q ⁻¹' k := by
    intro y hy
    exact (dist_torusPhase_le basis w y x).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) (norm_nonneg D))
  have hmap := (Measure.le_iff'.mp (P.map_fourierSignedDerivative_variation_le f i)) k
  change μ.map q k ≤ (ENNReal.ofReal W • (volume : Measure UnitAddCircle)) k at hmap
  rw [Measure.map_apply (continuous_torusPhase basis w).measurable
    Metric.isClosed_closedBall.measurableSet] at hmap
  have h := (measure_mono (μ := μ) hk).trans hmap
  change μ (Metric.closedBall x r) ≤ (ENNReal.ofReal W • (volume : Measure UnitAddCircle)) k at h
  have hfinite : (ENNReal.ofReal W • (volume : Measure UnitAddCircle)) k ≠ ∞ := by
    let : IsFiniteMeasure (ENNReal.ofReal W • (volume : Measure UnitAddCircle)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    exact measure_ne_top _ _
  have hreal := ENNReal.toReal_mono hfinite h
  change μ.real (Metric.closedBall x r) ≤
    (ENNReal.ofReal W • (volume : Measure UnitAddCircle)).real k at hreal
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hW] at hreal
  change _ ≤ W * (volume (Metric.closedBall (q x) (‖D‖ * r))).toReal at hreal
  rw [AddCircle.volume_closedBall, ENNReal.toReal_ofReal
    (le_min zero_le_one (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg D) hr)))] at hreal
  calc
    _ ≤ W * min 1 (2 * (‖D‖ * r)) := hreal
    _ ≤ W * (2 * (‖D‖ * r)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hW
    _ = _ := by dsimp [W, D]; ring

/-- The Fourier perimeter measures satisfy a uniform linear bound on balls
for the quotient metric. The constant depends only on the frequency polygon
and the lattice basis. -/
theorem exists_fourierPerimeterMeasure_closedBall_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : P.continuousRealFourierSpace) (x : Torus basis) {r : ℝ}, 0 ≤ r →
      P.fourierPerimeterMeasure f (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨A, hA, hbound⟩ := P.exists_fourierPerimeterMeasure_real_le_add_variations
  let K (i : Fin 2) : ℝ := 2 * P.directionalWidth (clockwiseQuarterTurn (basis i)) *
    ‖(detInBasis basis (basis i)).toContinuousLinearMap‖
  have hK (i : Fin 2) : 0 ≤ K i :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (P.support_nonneg _)))
      (norm_nonneg _)
  refine ⟨A * (K 0 + K 1), mul_nonneg hA (add_nonneg (hK 0) (hK 1)), fun f x r hr => ?_⟩
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hA (add_nonneg (hK 0) (hK 1))) hr)]
  change (P.fourierPerimeterMeasure f).real (Metric.closedBall x r) ≤ _
  refine (hbound f _ Metric.isClosed_closedBall.measurableSet).trans ?_
  calc
    _ ≤ A * (K 0 * r + K 1 * r) := mul_le_mul_of_nonneg_left
      (add_le_add (P.fourierSignedDerivative_variation_real_closedBall_le f 0 x hr)
        (P.fourierSignedDerivative_variation_real_closedBall_le f 1 x hr)) hA
    _ = _ := by ring

/-- In particular, no point has positive Fourier perimeter measure. -/
instance instNullSingletonClass_fourierPerimeterMeasure (f : P.continuousRealFourierSpace) :
    NullSingletonClass (P.fourierPerimeterMeasure f) where
  measure_singleton x := by
    obtain ⟨C, _, hbound⟩ := P.exists_fourierPerimeterMeasure_closedBall_le
    simpa using hbound f x (r := 0) le_rfl

/-- The family of Fourier perimeter measures has no concentration of mass. -/
theorem fourierPerimeterMeasure_noConcentration {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (f : P.continuousRealFourierSpace) (x : Torus basis),
      P.fourierPerimeterMeasure f (Metric.ball x r) < ENNReal.ofReal ε := by
  obtain ⟨C, hC, hbound⟩ := P.exists_fourierPerimeterMeasure_closedBall_le
  let r := ε / (C + 1)
  have hd : 0 < C + 1 := by linarith
  have hr : 0 < r := div_pos hε hd
  refine ⟨r, hr, fun f x => ?_⟩
  refine ((measure_mono Metric.ball_subset_closedBall).trans (hbound f x hr.le)).trans_lt ?_
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  have h : r * (C + 1) = ε := (div_mul_cancel₀ ε hd.ne')
  nlinarith

end LatticePolygon
end MinMax.FlatTorus
