import MinMax.FlatTorus.TorusPathSheetOverlap
import MinMax.FlatTorus.TorusResidualLoopRestrictions
import MinMax.FlatTorus.IndicatorBoundaryCarrier

/-!
# Multiplicity one for finite torus indicator boundaries

The simple loops in a mass-additive representation share a direction.
On each covering sheet, the planar graph bound rules out overlap between
distinct components. Countably many lattice lifts and finitely many
covering sheets suffice to transfer this conclusion to the torus.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis} {H : Set (Torus basis)}

private theorem exists_measurable_unit_interval_representative
    (u : IndicatorFilling (latticeArea basis)) :
    ∃ f : Torus basis → ℝ, Measurable f ∧ (∀ q, 0 ≤ f q) ∧ (∀ q, f q ≤ 1) ∧
      u.val =ᵐ[latticeArea basis] f := by
  classical
  let h := Lp.aestronglyMeasurable u.val
  let R := h.mk u.val
  let f (q : Torus basis) : ℝ := if R q = 1 then 1 else 0
  have hR : Measurable R := h.measurable_mk
  refine ⟨f, Measurable.ite (measurableSet_eq_fun hR measurable_const) measurable_const measurable_const,
    ?_, ?_, ?_⟩
  · intro q
    dsimp only [f]
    split <;> simp
  · intro q
    dsimp only [f]
    split <;> simp
  · filter_upwards [h.ae_eq_mk, u.property] with q hq hu
    rcases hu with hu | hu
    · have hz : R q = 0 := hq.symm.trans hu
      simp [f, hz, hu]
    · have hz : R q = 1 := hq.symm.trans hu
      simp [f, hz, hu]

set_option maxHeartbeats 2600000 in
/-- In a mass-additive simple-loop representation of an indicator boundary,
distinct component loops have length-null overlap. -/
theorem SupportedLoopFamily.aeDisjoint_of_represents_areaIndicatorBoundary
    {D : SupportedLoopFamily H} (u : IndicatorFilling (latticeArea basis))
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval U ω.val)
    (hD : D.Represents U) (hMass : D.totalLength = U.variation.real univ) :
    Pairwise (AEDisjoint (μH[1] : Measure (Torus basis)) on fun j => range (D.loop j)) := by
  classical
  let ν : Measure (Torus basis) := μH[1]
  let μ : Measure Plane := μH[1]
  let π (p : Plane) := (p : Torus basis)
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  let _ : Countable (lattice basis) := (basis.restrictScalars ℤ).repr.injective.countable
  obtain ⟨f, hf, hLo, hHi, hu⟩ := exists_measurable_unit_interval_representative u
  have hBound (q : Torus basis) : ‖f q‖ ≤ 1 := by rw [Real.norm_of_nonneg (hLo q)]; exact hHi q
  obtain ⟨v, hv, _, hPol, hvUnit, hLoopPol⟩ := D.exists_common_unitDensity_of_mass_additive hD hMass
  let x (j : D.Index) (z : lattice basis) := D.initialLift j + (z : Plane)
  have hx (j : D.Index) (z : lattice basis) : (x j z : Torus basis) = D.base j := by
    change ((D.initialLift j + (z : Plane) : Plane) : Torus basis) = _
    rw [QuotientAddGroup.mk_add, D.initialLift_coe j,
      (QuotientAddGroup.eq_zero_iff (z : Plane)).mpr z.property, add_zero]
  let F (j : D.Index) (z : lattice basis) := liftTorusPath basis (x j z) (D.loop j) (hx j z)
  have hTranslate (j : D.Index) (z : lattice basis) (t : I) :
      F j z t = liftTorusPath basis (D.initialLift j) (D.loop j) (D.initialLift_coe j) t + (z : Plane) := by
    have h := liftTorusPath_add_of_same_source basis (D.initialLift j) (x j z)
      (D.loop j) (D.initialLift_coe j) (hx j z) t
    simpa only [x, add_sub_cancel_left] using h
  have hCover (j : D.Index) :
      π ⁻¹' range (D.loop j) = ⋃ z : lattice basis, range (F j z) := by
    rw [preimage_range_torusPath_eq_iUnion (D.loop j) (D.initialLift j) (D.initialLift_coe j)]
    congr 1
    funext z
    exact congrArg range (funext fun t => (hTranslate j z t).symm)
  have hCurrent (j : D.Index) (z : lattice basis) :
      torusPathVectorMeasure (x j z) (D.loop j) (hx j z) = D.loopMeasure j :=
    torusPathVectorMeasure_eq_of_same_source (x j z) (D.initialLift j) (D.loop j) (hx j z) (D.initialLift_coe j)
  have hRangeMeas (j : D.Index) (z : lattice basis) : MeasurableSet (range (F j z)) :=
    (isCompact_range (F j z).continuous).isClosed.measurableSet
  have hInside (j : D.Index) (z : lattice basis) {p : Plane} (hp : p ∈ range (F j z))
      (hEnd : π p ≠ D.base j) : p ∈ pathExtension (F j z) '' Ioo (0 : ℝ) 1 := by
    obtain ⟨t, rfl⟩ := hp
    have ht₀ : t ≠ 0 := by
      intro h
      subst t
      apply hEnd
      exact (congrFun (liftTorusPath_lifts basis (x j z) (D.loop j) (hx j z)) 0).trans (D.loop j).source
    have ht₁ : t ≠ 1 := by
      intro h
      subst t
      apply hEnd
      exact (congrFun (liftTorusPath_lifts basis (x j z) (D.loop j) (hx j z)) 1).trans (D.loop j).target
    have ht₀' : (t.val : ℝ) ≠ 0 := fun h => ht₀ (Subtype.ext h)
    have ht₁' : (t.val : ℝ) ≠ 1 := fun h => ht₁ (Subtype.ext h)
    refine ⟨t.val, ⟨lt_of_le_of_ne t.property.1 ht₀'.symm, lt_of_le_of_ne t.property.2 ht₁'⟩, ?_⟩
    change F j z (projIcc 0 1 zero_le_one t.val) = F j z t
    rw [projIcc_of_mem zero_le_one t.property]
  intro i j hij
  let P := range (D.loop i) ∩ range (D.loop j)
  let E : Set (Torus basis) := {D.base i, D.base j}
  let S := P \ E
  have hLe : (D.loopMeasure i).variation + (D.loopMeasure j).variation ≤ U.variation := by
    apply Measure.le_iff.mpr
    intro B hB
    rw [Measure.add_apply, D.variation_eq_sum_of_mass_additive hD hMass, Measure.sum_apply _ hB]
    simpa only [Finset.sum_pair hij] using
      (ENNReal.sum_le_tsum (f := fun k => (D.loopMeasure k).variation B) {i, j})
  have hSm : MeasurableSet S := by
    have hP : MeasurableSet P :=
      (isCompact_range (D.loop i).continuous).isClosed.measurableSet.inter
        (isCompact_range (D.loop j).continuous).isClosed.measurableSet
    exact hP.diff ((Set.finite_singleton (D.base j)).insert (D.base i)).measurableSet
  have hLocal (q : Torus basis) : ∃ V : Set (Torus basis), IsOpen V ∧ q ∈ V ∧ ν (S ∩ V) = 0 := by
    obtain ⟨p, hp⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨r, χ, w, W, hr, _, hInj, hWf, hFinite, hW, hEq⟩ :=
      exists_exact_local_planar_boundary_of_torus_density u.val f hf hBound hu U hU p
    let _ := hFinite
    let O := ball p r
    let V := π '' O
    have hV : IsOpen V := QuotientAddGroup.isOpenMap_coe O isOpen_ball
    refine ⟨V, hV, ⟨p, mem_ball_self hr, hp⟩, ?_⟩
    let fw (y : Plane) := χ y * f (π y)
    have hfw : Measurable fw := χ.continuous.measurable.mul (hf.comp hπ)
    have hfwLo (y : Plane) : 0 ≤ fw y := mul_nonneg χ.nonneg (hLo (π y))
    have hfwHi (y : Plane) : fw y ≤ 1 := (mul_le_mul χ.le_one (hHi (π y)) (hLo (π y)) zero_le_one).trans_eq (one_mul 1)
    let B := π ⁻¹' S ∩ O
    have hBM : MeasurableSet B := (hSm.preimage hπ).inter measurableSet_ball
    let A (z z' : lattice basis) := B ∩ (range (F i z) ∩ range (F j z'))
    have hA0 (z z' : lattice basis) : μ (A z z') = 0 := by
      have hA : MeasurableSet (A z z') := hBM.inter ((hRangeMeas i z).inter (hRangeMeas j z'))
      have hAO : A z z' ⊆ O := fun _ h => h.1.2
      have hA₁ : A z z' ⊆ pathExtension (F i z) '' Ioo (0 : ℝ) 1 := by
        intro y hy
        exact hInside i z hy.2.1 (fun h => hy.1.1.2 (by simp [E, h]))
      have hA₂ : A z z' ⊆ pathExtension (F j z') '' Ioo (0 : ℝ) 1 := by
        intro y hy
        exact hInside j z' hy.2.2 (fun h => hy.1.1.2 (by simp [E, h]))
      apply hausdorffMeasure_eq_zero_of_torus_path_overlap_on_sheet w W hW fw hfw hfwLo hfwHi hWf
        U O measurableSet_ball hInj hEq (D.loop i) (D.loop j) (x i z) (x j z') (hx i z) (hx j z')
        (D.lipschitz i) (D.lipschitz j) (D.simple i) (D.simple j) ?_ v hv (fun q => (hvUnit q).le)
        hPol ?_ ?_ (A z z') hA hAO hA₁ hA₂
      · rw [hCurrent, hCurrent]
        exact hLe
      · rw [hCurrent]
        exact hLoopPol i
      · rw [hCurrent]
        exact hLoopPol j
    have hB0 : μ B = 0 := by
      apply measure_mono_null ?_ (measure_iUnion_null fun z => measure_iUnion_null (hA0 z))
      intro y hy
      have hi : y ∈ π ⁻¹' range (D.loop i) := hy.1.1.1
      have hj : y ∈ π ⁻¹' range (D.loop j) := hy.1.1.2
      rw [hCover i] at hi
      rw [hCover j] at hj
      obtain ⟨z, hz⟩ := mem_iUnion.mp hi
      obtain ⟨z', hz'⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨z', hy, hz, hz'⟩⟩
    have hImage : π '' B = S ∩ V := image_preimage_inter π O S
    have h := (lipschitzWith_torusProjection basis).hausdorffMeasure_image_le (d := 1) zero_le_one B
    change ν (π '' B) ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * μ B at h
    rw [hImage, hB0, mul_zero] at h
    exact le_antisymm h bot_le
  choose V hV hMem hZero using hLocal
  have hCoverV : (univ : Set (Torus basis)) ⊆ ⋃ q, V q := fun q _ => mem_iUnion.mpr ⟨q, hMem q⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover V hV hCoverV
  have hS0 : ν S = 0 := by
    apply measure_mono_null ?_ ((measure_biUnion_null_iff T.countable_toSet).mpr fun q _ => hZero q)
    intro q hq
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hT (mem_univ q))
    obtain ⟨hyT, hyq⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hyT, hq, hyq⟩⟩
  let _ : NullSingletonClass ν := Measure.nullSingletonClass_hausdorff _ (by norm_num)
  have hE0 : ν E = 0 := (((Set.finite_singleton (D.base j)).insert (D.base i)).countable).measure_zero _
  change ν P = 0
  apply measure_mono_null ?_ (measure_union_null hS0 hE0)
  intro q hq
  by_cases he : q ∈ E
  · exact Or.inr he
  · exact Or.inl ⟨hq, he⟩

/-- Every finite distributional boundary of a torus indicator has a
measurable multiplicity-one length carrier. -/
theorem exists_multiplicityOne_carrier_of_areaIndicatorBoundary
    (u : IndicatorFilling (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval U ω.val) :
    ∃ S : Set (Torus basis), MeasurableSet S ∧
      (μH[1] : Measure (Torus basis)) S < ∞ ∧
      U.variation = (μH[1] : Measure (Torus basis)).restrict S := by
  obtain ⟨D, hD, hMass⟩ := exists_mass_additive_simpleLoopFamily_of_areaIndicatorBoundary u U hU
  obtain ⟨hS, hF, _, _⟩ := D.variation_carrier_data hD hMass
  exact ⟨_, hS, hF, D.variation_eq_hausdorff_restrict_iUnion_of_aeDisjoint hD hMass
    (D.aeDisjoint_of_represents_areaIndicatorBoundary u U hU hD hMass)⟩

end MinMax.FlatTorus
