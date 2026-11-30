import MinMax.FlatTorus.CellReplacementOrder
import MinMax.FlatTorus.SpliceParity
import MinMax.FlatTorus.TorusDensityMassDistance
import MinMax.FlatTorus.TorusSpliceCutoffs

/-!
# Finite interpolation by cell replacements

For a measurable partition with controlled cutoffs, replace the cells
in the order that first lowers perimeter. The jumps are controlled by
the regional boundary mass and the cost of the cell interface.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A finite partition with controlled interfaces gives a chain of
indicator fillings. The chain stays below the larger endpoint perimeter
plus the total interface cost. Each jump has bounded symmetric-difference
perimeter and agrees almost everywhere outside a single cell. If all
partial splices preserve a property, every stage has it. -/
theorem indicatorCellSpliceChain_of_preserved_localized
    {I : Type*} [DecidableEq I] (s : Finset I) (A : I → Set (Torus basis))
    (hMeas : ∀ i, MeasurableSet (A i)) (hDisj : Set.PairwiseDisjoint (↑s : Set I) A)
    (hCover : (⋃ i ∈ s, A i) = univ)
    (f g : IndicatorFilling (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
      vectorMeasureOneFormEval V ω.val)
    (J : I → ℝ) (hJ : ∀ i ∈ s, 0 ≤ J i)
    (hCut : ∀ i ∈ s, HasTorusSpliceCutoffs (fun x => |g.val x - f.val x|) (A i) (J i))
    {δ : ℝ} (hLocal : ∀ i ∈ s, U.variation.real (A i) + V.variation.real (A i) ≤ δ)
    (P : IndicatorFilling (latticeArea basis) → Prop)
    (hPreserved : ∀ (T : Finset I), T ⊆ s →
      ∀ (hT : MeasurableSet (⋃ i ∈ T, A i)) (p : IndicatorFilling (latticeArea basis)),
        p.val = densitySplice (⋃ i ∈ T, A i) hT f.val g.val → P p) :
    let m := ENNReal.ofReal (max (U.variation.real univ) (V.variation.real univ) + 2 * ∑ i ∈ s, J i)
    let e := ENNReal.ofReal (δ + 2 * ∑ i ∈ s, J i)
    Relation.ReflTransGen (fun p q : IndicatorFilling (latticeArea basis) =>
      torusAreaDensityPerimeter p.val ≤ m ∧ torusAreaDensityPerimeter q.val ≤ m ∧
        torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ e ∧
        ‖p.val - f.val‖ ≤ ‖g.val - f.val‖ ∧ ‖q.val - f.val‖ ≤ ‖g.val - f.val‖ ∧ P p ∧ P q ∧
        ∃ i ∈ s, ∀ᵐ x ∂latticeArea basis, x ∉ A i → p.val x = q.val x) f g := by
  classical
  dsimp only
  let μ := latticeArea basis
  let w (x : Torus basis) := |g.val x - f.val x|
  let d (i : I) := V.variation.real (A i) - U.variation.real (A i)
  let cut (T : Finset I) := ⋃ i ∈ T, A i
  have hCutMeas (T : Finset I) : MeasurableSet (cut T) :=
    MeasurableSet.biUnion T.countable_toSet (fun i _ => hMeas i)
  let sp (T : Finset I) : IndicatorFilling μ :=
    ⟨densitySplice (cut T) (hCutMeas T) f.val g.val,
      ae_densitySplice_eq_zero_or_one (cut T) (hCutMeas T) f.val g.val f.property g.property⟩
  have hEmpty : cut ∅ = ∅ := by simp [cut]
  have hFull : cut s = univ := hCover
  have hSpEmpty : sp ∅ = f := by
    apply Subtype.ext
    exact (densitySplice_congr_set hEmpty (hCutMeas ∅) MeasurableSet.empty f.val g.val).trans (by simp)
  have hSpFull : sp s = g := by
    apply Subtype.ext
    exact (densitySplice_congr_set hFull (hCutMeas s) MeasurableSet.univ f.val g.val).trans (by simp)
  have hSum (ν : Measure (Torus basis)) [IsFiniteMeasure ν] (T : Finset I) (hT : T ⊆ s) :
      ν.real (cut T) = ∑ i ∈ T, ν.real (A i) :=
    measureReal_biUnion_finset (fun _ hi _ hj hij => hDisj (hT hi) (hT hj) hij) (fun i _ => hMeas i)
  have hDiff : (∑ i ∈ s, d i) = V.variation.real univ - U.variation.real univ := by
    dsimp only [d]
    rw [Finset.sum_sub_distrib, ← hSum V.variation s (Finset.Subset.refl _),
      ← hSum U.variation s (Finset.Subset.refl _), hFull]
  have hMax : U.variation.real univ +
      max 0 (V.variation.real univ - U.variation.real univ) =
      max (U.variation.real univ) (V.variation.real univ) := by
    rcases le_total (U.variation.real univ) (V.variation.real univ) with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h), add_sub_cancel]
    · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
  have hw : Integrable w μ := ((L1.integrable_coeFn g.val).sub (L1.integrable_coeFn f.val)).abs
  have hSpMass (T : Finset I) (hT : T ⊆ s) (hPartial : (∑ i ∈ T, d i) ≤ max 0 (∑ i ∈ s, d i)) :
      torusAreaDensityPerimeter (sp T).val ≤
        ENNReal.ofReal (max (U.variation.real univ) (V.variation.real univ) + 2 * ∑ i ∈ s, J i) := by
    have hC : HasTorusSpliceCutoffs w (cut T) (∑ i ∈ T, J i) :=
      HasTorusSpliceCutoffs.finset_union T A J hw (fun _ => abs_nonneg _) fun i hi => hCut i (hT hi)
    refine (hC.perimeter_le f.val g.val U V hU hV (hCutMeas T)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hRegional : U.variation.real (cut T)ᶜ + V.variation.real (cut T) =
        U.variation.real univ + ∑ i ∈ T, d i := by
      dsimp only [d]
      rw [measureReal_compl (hCutMeas T), hSum V.variation T hT, hSum U.variation T hT, Finset.sum_sub_distrib]
      ring
    have hCost := Finset.sum_le_sum_of_subset_of_nonneg hT fun i hi _ => hJ i hi
    rw [hDiff] at hPartial
    rw [hRegional, ← hMax]
    linarith only [hPartial, hCost]
  obtain ⟨D, hDfin, hD, hDle⟩ := exists_torusAreaIndicator_symmetricDifferenceBoundary g f V U hV hU
  let _ := hDfin
  have hDlocal (i : I) (hi : i ∈ s) : D.variation.real (A i) ≤ δ := by
    have hDom : D.variation ≤ V.variation + U.variation := hDle.trans VectorMeasure.variation_sub_le
    have h := ENNReal.toReal_mono (measure_ne_top (V.variation + U.variation) (A i))
      (Measure.le_iff'.mp hDom (A i))
    rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    have hi' := hLocal i hi
    change D.variation.real (A i) ≤ V.variation.real (A i) + U.variation.real (A i) at h
    linarith
  let Z : VectorMeasure (Torus basis) Plane := 0
  let : IsFiniteMeasure Z.variation := by
    change IsFiniteMeasure (0 : VectorMeasure (Torus basis) Plane).variation
    rw [VectorMeasure.variation_zero]
    infer_instance
  have hZ (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property (0 : Lp ℝ 1 μ) = vectorMeasureOneFormEval Z ω.val := by
    simp [Z]
  have hZvar : Z.variation = 0 := VectorMeasure.variation_zero
  have hSmall (i : I) (hi : i ∈ s) :
      torusAreaDensityPerimeter (densitySplice (A i) (hMeas i) 0 (densityParity (g.val - f.val))) ≤
        ENNReal.ofReal (δ + 2 * ∑ j ∈ s, J j) := by
    obtain ⟨χ, hχ, hRange, hLim, hGrad⟩ := hCut i hi
    have hWeight : (fun x => |densityParity (g.val - f.val) x - (0 : Lp ℝ 1 μ) x|) =ᵐ[μ] w := by
      filter_upwards [ae_densityParity_sub_eq_abs_sub f.val g.val f.property g.property,
        Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ)] with x hx h0
      rw [h0, Pi.zero_apply, sub_zero, hx, abs_abs]
    have hCost : HasTorusSpliceCutoffs
        (fun x => |densityParity (g.val - f.val) x - (0 : Lp ℝ 1 μ) x|) (A i) (J i) := by
      refine ⟨χ, hχ, hRange, hLim, fun n => ?_⟩
      rw [integral_congr_ae (hWeight.mono fun x hx => by rw [hx])]
      exact hGrad n
    refine (hCost.perimeter_le 0 _ Z D hZ hD (hMeas i)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hJi := Finset.single_le_sum (fun j hj => hJ j hj) hi
    have hZero : Z.variation.real (A i)ᶜ = 0 := by
      rw [hZvar, measureReal_zero_apply]
    rw [hZero, zero_add]
    linarith only [hDlocal i hi, hJi]
  let admissible (p q : IndicatorFilling μ) : Prop :=
    torusAreaDensityPerimeter p.val ≤
      ENNReal.ofReal (max (U.variation.real univ) (V.variation.real univ) + 2 * ∑ i ∈ s, J i) ∧
    torusAreaDensityPerimeter q.val ≤
      ENNReal.ofReal (max (U.variation.real univ) (V.variation.real univ) + 2 * ∑ i ∈ s, J i) ∧
    torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ ENNReal.ofReal (δ + 2 * ∑ j ∈ s, J j) ∧
    ‖p.val - f.val‖ ≤ ‖g.val - f.val‖ ∧ ‖q.val - f.val‖ ≤ ‖g.val - f.val‖ ∧ P p ∧ P q ∧
    ∃ i ∈ s, ∀ᵐ x ∂latticeArea basis, x ∉ A i → p.val x = q.val x
  have hOneStep : CellInsertion s (fun T => (∑ i ∈ T, d i) ≤ max 0 (∑ i ∈ s, d i)) ≤
      (admissible on sp) := by
    intro T T' h
    obtain ⟨i, hi, hiT, rfl, hT, hT', hp, hp'⟩ := h
    have hIns : cut (insert i T) = cut T ∪ A i := by simp [cut, Finset.set_biUnion_insert, union_comm]
    have hDis : Disjoint (cut T) (A i) := by
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨hjT, hxj⟩ := mem_iUnion.mp hj
      exact disjoint_left.mp (hDisj (hT hjT) hi (fun he => hiT (he ▸ hjT))) hxj hx'
    have hDifference : (sp (insert i T)).val - (sp T).val =
        densitySplice (A i) (hMeas i) 0 (g.val - f.val) := by
      rw [show (sp (insert i T)).val = densitySplice (cut T ∪ A i)
        ((hCutMeas T).union (hMeas i)) f.val g.val from
          densitySplice_congr_set hIns (hCutMeas (insert i T)) _ f.val g.val]
      exact densitySplice_union_sub_of_disjoint (cut T) (A i) (hCutMeas T) (hMeas i) hDis f.val g.val
    refine ⟨hSpMass T hT hp, hSpMass (insert i T) hT' hp', ?_,
      norm_densitySplice_sub_left_le (cut T) (hCutMeas T) f.val g.val,
      norm_densitySplice_sub_left_le (cut (insert i T)) (hCutMeas (insert i T)) f.val g.val,
      hPreserved T hT (hCutMeas T) (sp T) rfl,
      hPreserved (insert i T) hT' (hCutMeas (insert i T)) (sp (insert i T)) rfl, i, hi, ?_⟩
    · rw [hDifference, densityParity_densitySplice, densityParity_zero]
      exact hSmall i hi
    · have hAe := Lp.coeFn_sub (sp (insert i T)).val (sp T).val
      rw [hDifference] at hAe
      filter_upwards [hAe, ae_densitySplice_zero_eq_indicator (A i) (hMeas i) (g.val - f.val)] with x hx hd hOut
      rw [Pi.sub_apply, hd, indicator_of_notMem hOut] at hx
      exact (sub_eq_zero.mp hx.symm).symm
  have h := Relation.ReflTransGen.lift sp hOneStep ∅ s (cellInsertion_partialSum_le s d)
  change Relation.ReflTransGen admissible (sp ∅) (sp s) at h
  rwa [hSpEmpty, hSpFull] at h

/-- Forgetting the cell witness retains the perimeter, distance, and
preservation estimates for a finite splice chain. -/
theorem indicatorCellSpliceChain_of_preserved
    {I : Type*} [DecidableEq I] (s : Finset I) (A : I → Set (Torus basis))
    (hMeas : ∀ i, MeasurableSet (A i)) (hDisj : Set.PairwiseDisjoint (↑s : Set I) A)
    (hCover : (⋃ i ∈ s, A i) = univ)
    (f g : IndicatorFilling (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
      vectorMeasureOneFormEval V ω.val)
    (J : I → ℝ) (hJ : ∀ i ∈ s, 0 ≤ J i)
    (hCut : ∀ i ∈ s, HasTorusSpliceCutoffs (fun x => |g.val x - f.val x|) (A i) (J i))
    {δ : ℝ} (hLocal : ∀ i ∈ s, U.variation.real (A i) + V.variation.real (A i) ≤ δ)
    (P : IndicatorFilling (latticeArea basis) → Prop)
    (hPreserved : ∀ (T : Finset I), T ⊆ s →
      ∀ (hT : MeasurableSet (⋃ i ∈ T, A i)) (p : IndicatorFilling (latticeArea basis)),
        p.val = densitySplice (⋃ i ∈ T, A i) hT f.val g.val → P p) :
    let m := ENNReal.ofReal (max (U.variation.real univ) (V.variation.real univ) + 2 * ∑ i ∈ s, J i)
    let e := ENNReal.ofReal (δ + 2 * ∑ i ∈ s, J i)
    Relation.ReflTransGen (fun p q : IndicatorFilling (latticeArea basis) =>
      torusAreaDensityPerimeter p.val ≤ m ∧ torusAreaDensityPerimeter q.val ≤ m ∧
        torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ e ∧
        ‖p.val - f.val‖ ≤ ‖g.val - f.val‖ ∧ ‖q.val - f.val‖ ≤ ‖g.val - f.val‖ ∧ P p ∧ P q) f g := by
  exact Relation.ReflTransGen.mono
    (fun _ _ ⟨hp, hq, hJump, hNear, hNear', hpP, hqP, _⟩ => ⟨hp, hq, hJump, hNear, hNear', hpP, hqP⟩) f g
    (indicatorCellSpliceChain_of_preserved_localized s A hMeas hDisj hCover f g U V hU hV J hJ hCut
      hLocal P hPreserved)

/-- A finite partition with controlled interfaces gives a chain of
indicator fillings. The chain stays below the larger endpoint perimeter
plus the total interface cost. Each jump has bounded symmetric-difference
perimeter. -/
theorem indicatorCellSpliceChain
    {I : Type*} [DecidableEq I] (s : Finset I) (A : I → Set (Torus basis))
    (hMeas : ∀ i, MeasurableSet (A i)) (hDisj : Set.PairwiseDisjoint (↑s : Set I) A)
    (hCover : (⋃ i ∈ s, A i) = univ)
    (f g : IndicatorFilling (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
      vectorMeasureOneFormEval V ω.val)
    (J : I → ℝ) (hJ : ∀ i ∈ s, 0 ≤ J i)
    (hCut : ∀ i ∈ s, HasTorusSpliceCutoffs (fun x => |g.val x - f.val x|) (A i) (J i))
    {δ : ℝ} (hLocal : ∀ i ∈ s, U.variation.real (A i) + V.variation.real (A i) ≤ δ) :
    let m := ENNReal.ofReal (max (U.variation.real univ) (V.variation.real univ) + 2 * ∑ i ∈ s, J i)
    let e := ENNReal.ofReal (δ + 2 * ∑ i ∈ s, J i)
    Relation.ReflTransGen (fun p q : IndicatorFilling (latticeArea basis) =>
      torusAreaDensityPerimeter p.val ≤ m ∧ torusAreaDensityPerimeter q.val ≤ m ∧
        torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ e ∧
        ‖p.val - f.val‖ ≤ ‖g.val - f.val‖ ∧ ‖q.val - f.val‖ ≤ ‖g.val - f.val‖) f g := by
  exact Relation.ReflTransGen.mono
    (fun _ _ ⟨hp, hq, hJump, hNear, hNear', _, _⟩ => ⟨hp, hq, hJump, hNear, hNear'⟩) f g
    (indicatorCellSpliceChain_of_preserved s A hMeas hDisj hCover f g U V hU hV J hJ hCut hLocal
      (fun _ => True) (fun _ _ _ _ _ => True.intro))

end MinMax.FlatTorus
