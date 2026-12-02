import MinMax.FlatTorus.TorusPolyhedralDensities
import Mathlib.Analysis.Convex.PathConnected

/-! # Oriented straight segments as torus vector measures -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set unitInterval
open scoped ENNReal NNReal Interval Topology

variable {basis : LatticeBasis}

/-- The path obtained by projecting a straight segment from the covering plane. -/
noncomputable def torusSegmentPath (basis : LatticeBasis) (a b : Plane) :
    Path (a : Torus basis) (b : Torus basis) :=
  (Path.segment a b).map (lipschitzWith_torusProjection basis).continuous

private theorem lipschitzWith_planeSegment (a b : Plane) : LipschitzWith ‖b - a‖₊ (Path.segment a b) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module', coe_nnnorm]
  rw [show (s : ℝ) • (b - a) + a - ((t : ℝ) • (b - a) + a) =
      ((s : ℝ) - (t : ℝ)) • (b - a) by rw [sub_smul]; abel,
    norm_smul, Real.norm_eq_abs, mul_comm]

theorem lipschitzWith_torusSegmentPath (a b : Plane) :
    LipschitzWith ‖b - a‖₊ (torusSegmentPath basis a b) := by
  change LipschitzWith ‖b - a‖₊ ((fun x : Plane => (x : Torus basis)) ∘ (Path.segment a b))
  simpa only [one_mul] using (lipschitzWith_torusProjection basis).comp (lipschitzWith_planeSegment a b)

private theorem liftTorusPath_torusSegmentPath (a b : Plane) :
    liftTorusPath basis a (torusSegmentPath basis a b) rfl = (Path.segment a b).toContinuousMap := by
  symm
  apply ((torusProjection_isAddQuotientCoveringMap basis).isCoveringMap.eq_liftPath_iff' _).mpr
  exact ⟨rfl, (Path.segment a b).source⟩

/-- The oriented vector measure of a straight torus segment. -/
noncomputable def torusSegmentVectorMeasure (basis : LatticeBasis) (a b : Plane) :
    VectorMeasure (Torus basis) Plane :=
  torusPathVectorMeasure a (torusSegmentPath basis a b) rfl

instance (a b : Plane) : IsFiniteMeasure (torusSegmentVectorMeasure basis a b).variation := by
  rw [torusSegmentVectorMeasure, ← map_planePathVectorMeasure_liftTorusPath, liftTorusPath_torusSegmentPath]
  have hF : LipschitzWith ‖b - a‖₊ (Path.segment a b).toContinuousMap := lipschitzWith_planeSegment a b
  let _ : IsFiniteMeasure (planePathVectorMeasure (Path.segment a b).toContinuousMap).variation :=
    ⟨lt_of_le_of_lt (variation_planePathVectorMeasure_univ_le_length hF) (by
      rw [← ofReal_integral_planePathVelocity_norm_eq_length hF]
      exact ENNReal.ofReal_lt_top)⟩
  exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le

private theorem planeSegment_velocity (a b : Plane) :
    (fun t => planePathVelocity (Path.segment a b).toContinuousMap t) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun _ => b - a := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  have hLip : LipschitzWith ‖b - a‖₊ (Path.segment a b).toContinuousMap := lipschitzWith_planeSegment a b
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo,
    ae_restrict_of_ae (ae_hasDerivAt_planePathVelocity hLip)] with t ht hVelocity
  have hDeriv : HasDerivAt (fun s : ℝ => s • (b - a) + a) (b - a) t := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id t).smul_const (b - a)).add_const a)
  have he : (fun s : ℝ => s • (b - a) + a) =ᶠ[𝓝 t]
      pathExtension (Path.segment a b).toContinuousMap := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    change s • (b - a) + a = Path.segment a b (projIcc 0 1 zero_le_one s)
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs), Path.segment_apply, AffineMap.lineMap_apply_module']
  exact hVelocity.unique (hDeriv.congr_of_eventuallyEq he.symm)

/-- The segment measure evaluates a one-form by its ordinary line integral. -/
theorem vectorMeasureOneFormEval_torusSegment (a b : Plane) (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (torusSegmentVectorMeasure basis a b) ω = torusSegmentEval a b ω := by
  let γ := torusSegmentPath basis a b
  rw [torusSegmentVectorMeasure, vectorMeasureOneFormEval_torusPath a γ rfl (lipschitzWith_torusSegmentPath a b) ω,
    liftTorusPath_torusSegmentPath, torusSegmentEval, planeSegmentEval, intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  have hVel := planeSegment_velocity a b
  filter_upwards [hVel, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t hv ht
  have hγ : γ.extend t = ((a + t • (b - a) : Plane) : Torus basis) := by
    change ((Path.segment a b (projIcc 0 1 zero_le_one t) : Plane) : Torus basis) = _
    rw [projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht), Path.segment_apply,
      AffineMap.lineMap_apply_module', add_comm]
  simp only [hv, hγ]

/-- Segments shorter than the systole, with distinct endpoints in the
covering plane, project injectively. -/
theorem injective_torusSegmentPath_of_length_lt_systole (a b : Plane) (hne : a ≠ b)
    (h : ENNReal.ofReal ‖b - a‖ < latticeSystole basis) : Injective (torusSegmentPath basis a b) := by
  intro s t he
  let F := Path.segment a b
  change (F s : Torus basis) = (F t : Torus basis) at he
  let z : lattice basis := ⟨F s - F t, QuotientAddGroup.eq_iff_sub_mem.mp he⟩
  have hst : dist s t ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [s.property.1, t.property.2], by linarith [s.property.2, t.property.1]⟩
  have hNorm : ‖(z : Plane)‖ ≤ ‖b - a‖ := by
    change ‖F s - F t‖ ≤ ‖b - a‖
    rw [← dist_eq_norm]
    exact ((lipschitzWith_planeSegment a b).dist_le_mul s t).trans
      (mul_le_of_le_one_right (norm_nonneg _) hst)
  have hz : z = 0 := by
    by_contra hz
    exact (not_le_of_gt h) ((latticeSystole_le_norm hz).trans (ENNReal.ofReal_le_ofReal hNorm))
  exact Path.segment_injective_of_ne hne (sub_eq_zero.mp (congrArg Subtype.val hz))

/-- The variation of a short embedded torus segment is its
one-dimensional Hausdorff measure. -/
theorem variation_torusSegmentVectorMeasure_of_length_lt_systole (a b : Plane) (hne : a ≠ b)
    (h : ENNReal.ofReal ‖b - a‖ < latticeSystole basis) :
    (torusSegmentVectorMeasure basis a b).variation =
      (μH[1] : Measure (Torus basis)).restrict (range (torusSegmentPath basis a b)) :=
  variation_torusPathVectorMeasure_eq_hausdorffMeasure a _ rfl (lipschitzWith_torusSegmentPath a b)
    (injective_torusSegmentPath_of_length_lt_systole a b hne h).injOn

/-- Evaluating an exact form on an oriented segment gives its endpoint difference. -/
theorem vectorMeasureOneFormEval_torusSegment_exact (a b : Plane) (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) :
    vectorMeasureOneFormEval (torusSegmentVectorMeasure basis a b) (testDerivative ψ) =
      ψ (b : Torus basis) - ψ (a : Torus basis) :=
  vectorMeasureOneFormEval_torusPath_exact a _ rfl (lipschitzWith_torusSegmentPath a b) ψ hψ

/-- The total vector of a segment is its lifted endpoint displacement. -/
theorem torusSegmentVectorMeasure_univ (a b : Plane) :
    torusSegmentVectorMeasure basis a b univ = b - a := by
  rw [torusSegmentVectorMeasure, torusPathVectorMeasure_univ _ _ _ (lipschitzWith_torusSegmentPath a b),
    liftTorusPath_torusSegmentPath]
  exact congrArg (· - a) (Path.segment a b).target

/-- The vector measure of a projected segment has constant density
equal to its displacement with respect to pushed-forward parameter measure. -/
theorem torusSegmentVectorMeasure_eq_withDensity_const (a b : Plane) :
    torusSegmentVectorMeasure basis a b =
      (Measure.map (torusSegmentPath basis a b).extend ((volume : Measure ℝ).restrict (Ioc 0 1))).withDensityᵥ
        (fun _ => b - a) := by
  let γ := torusSegmentPath basis a b
  have hγ : Measurable γ.extend := γ.extend.continuous.measurable
  let ρ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let ν := Measure.map γ.extend ρ
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map ρ γ.extend
  change torusSegmentVectorMeasure basis a b = ν.withDensityᵥ (fun _ => b - a)
  rw [torusSegmentVectorMeasure, torusPathVectorMeasure, liftTorusPath_torusSegmentPath,
    WithDensityᵥEq.congr_ae (planeSegment_velocity a b)]
  apply VectorMeasure.ext
  intro s hs
  rw [VectorMeasure.map_apply _ hγ hs, withDensityᵥ_apply (integrable_const _) (hγ hs),
    withDensityᵥ_apply (integrable_const _) hs]
  simp only [integral_const, Measure.restrict_apply_univ, Measure.real_def, ν, ρ, Measure.map_apply hγ hs]

/-- On a short nonconstant projected segment, the vector measure of a
measurable subset is its length times the segment's oriented unit tangent. -/
theorem torusSegmentVectorMeasure_apply_unitTangent (a b : Plane) (hne : a ≠ b)
    (hshort : ENNReal.ofReal ‖b - a‖ < latticeSystole basis) {s : Set (Torus basis)} (hs : MeasurableSet s) :
    torusSegmentVectorMeasure basis a b s =
      ((μH[1] : Measure (Torus basis)).restrict (range (torusSegmentPath basis a b))).real s •
        (‖b - a‖⁻¹ • (b - a)) := by
  rw [← variation_torusSegmentVectorMeasure_of_length_lt_systole a b hne hshort,
    torusSegmentVectorMeasure_eq_withDensity_const]
  let ρ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let ν := Measure.map (torusSegmentPath basis a b).extend ρ
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map ρ (torusSegmentPath basis a b).extend
  let v := b - a
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  change (ν.withDensityᵥ fun _ => v) s = (ν.withDensityᵥ fun _ => v).variation.real s • (‖v‖⁻¹ • v)
  rw [withDensityᵥ_apply (integrable_const _) hs, integral_const, ν.variation_withDensityᵥ (integrable_const _),
    withDensity_const]
  simp only [Measure.restrict_apply_univ, Measure.real_def, Measure.smul_apply, smul_smul]
  congr 1
  rw [smul_eq_mul, ENNReal.toReal_mul, toReal_enorm, mul_comm ‖v‖, mul_assoc, mul_inv_cancel₀ hv, mul_one]

namespace TorusPolygonalLoop

/-- The sum of the oriented segment measures of a projected polygonal loop. -/
noncomputable def vectorMeasure (P : TorusPolygonalLoop basis) : VectorMeasure (Torus basis) Plane :=
  ∑ j ∈ Finset.range P.edges, torusSegmentVectorMeasure basis (P.vertex j) (P.vertex (j + 1))

private theorem isFiniteMeasure_variation_segmentSum {ι : Type*} (s : Finset ι) (a b : ι → Plane) :
    IsFiniteMeasure (∑ j ∈ s, torusSegmentVectorMeasure basis (a j) (b j)).variation := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; infer_instance
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    let _ := ih
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le

instance (P : TorusPolygonalLoop basis) : IsFiniteMeasure P.vectorMeasure.variation :=
  isFiniteMeasure_variation_segmentSum (Finset.range P.edges) P.vertex (fun j => P.vertex (j + 1))

private theorem vectorMeasureOneFormEval_segmentSum {ι : Type*} (s : Finset ι) (a b : ι → Plane)
    (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (∑ j ∈ s, torusSegmentVectorMeasure basis (a j) (b j)) ω =
      ∑ j ∈ s, torusSegmentEval (a j) (b j) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    let _ := isFiniteMeasure_variation_segmentSum (basis := basis) s a b
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm,
      vectorMeasureOneFormEval_torusSegment, ih]

/-- The polygonal loop's vector measure has its prescribed line integrals. -/
theorem vectorMeasureOneFormEval_eq_eval (P : TorusPolygonalLoop basis) (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval P.vectorMeasure ω = P.eval ω :=
  vectorMeasureOneFormEval_segmentSum _ _ _ ω

/-- Every projected polygonal loop vanishes on exact one-forms. -/
theorem vectorMeasureOneFormEval_exact (P : TorusPolygonalLoop basis) (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) :
    vectorMeasureOneFormEval P.vectorMeasure (testDerivative ψ) = 0 := by
  let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
  change vectorMeasureOneFormEval P.vectorMeasure ω = 0
  rw [P.vectorMeasureOneFormEval_eq_eval]
  have h (j : ℕ) : torusSegmentEval (P.vertex j) (P.vertex (j + 1)) ω =
      ψ (P.vertex (j + 1) : Torus basis) - ψ (P.vertex j : Torus basis) :=
    (vectorMeasureOneFormEval_torusSegment _ _ ω).symm.trans
      (vectorMeasureOneFormEval_torusSegment_exact _ _ ψ hψ)
  change (∑ j ∈ Finset.range P.edges, torusSegmentEval (P.vertex j) (P.vertex (j + 1)) ω) = 0
  simp only [h]
  have hTel := Finset.sum_range_sub (fun j => ψ (P.vertex j : Torus basis)) P.edges
  rwa [P.closed_projection, sub_self] at hTel

end TorusPolygonalLoop

end MinMax.FlatTorus
