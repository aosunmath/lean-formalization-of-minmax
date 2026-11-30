import MinMax.FlatTorus.IndicatorMassMetric
import MinMax.FlatTorus.TorusCellSplice

/-!
# Using a common cut across filling labels

Replacing all indicators by the same anchor inside a cut leaves each
pairwise disagreement only on the complement of that cut.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

variable {basis : LatticeBasis}

/-- Replace the first indicator by the second on a measurable torus cut. -/
noncomputable def torusIndicatorSplice (S : Set (Torus basis)) (hS : MeasurableSet S)
    (f g : IndicatorFilling (latticeArea basis)) : IndicatorFilling (latticeArea basis) :=
  ⟨densitySplice S hS f.val g.val, ae_densitySplice_eq_zero_or_one S hS f.val g.val f.property g.property⟩

/-- A common cutoff weight controlling every mismatch among the labels
and the anchor. -/
noncomputable def torusFillingFamilyMismatch {J : Type*} [Fintype J]
    (f : J → IndicatorFilling (latticeArea basis)) (a : IndicatorFilling (latticeArea basis))
    (x : Torus basis) : ℝ :=
  2 * ∑ j : J, |(f j).val x - a.val x|

theorem torusFillingFamilyMismatch_nonneg {J : Type*} [Fintype J]
    (f : J → IndicatorFilling (latticeArea basis)) (a : IndicatorFilling (latticeArea basis))
    (x : Torus basis) : 0 ≤ torusFillingFamilyMismatch f a x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem integrable_torusFillingFamilyMismatch {J : Type*} [Fintype J]
    (f : J → IndicatorFilling (latticeArea basis)) (a : IndicatorFilling (latticeArea basis)) :
    Integrable (torusFillingFamilyMismatch f a) (latticeArea basis) :=
  (integrable_finsetSum Finset.univ (fun j _ =>
    ((L1.integrable_coeFn (f j).val).sub (L1.integrable_coeFn a.val)).abs)).const_mul 2

theorem integral_torusFillingFamilyMismatch {J : Type*} [Fintype J]
    (f : J → IndicatorFilling (latticeArea basis)) (a : IndicatorFilling (latticeArea basis)) :
    (∫ x, torusFillingFamilyMismatch f a x ∂latticeArea basis) = 2 * ∑ j : J, ‖(f j).val - a.val‖ := by
  unfold torusFillingFamilyMismatch
  rw [integral_const_mul, integral_finsetSum Finset.univ (f := fun j x => |(f j).val x - a.val x|) (fun j _ =>
    ((L1.integrable_coeFn (f j).val).sub (L1.integrable_coeFn a.val)).abs)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (f j).val a.val] with x hx
  rw [hx, Pi.sub_apply, Real.norm_eq_abs]

theorem abs_sub_torusFilling_le_familyMismatch {J : Type*} [Fintype J]
    (f : J → IndicatorFilling (latticeArea basis)) (a : IndicatorFilling (latticeArea basis))
    (j : J) (x : Torus basis) : |a.val x - (f j).val x| ≤ torusFillingFamilyMismatch f a x := by
  rw [abs_sub_comm]
  change |(f j).val x - a.val x| ≤ 2 * ∑ k : J, |(f k).val x - a.val x|
  have h := Finset.single_le_sum (f := fun k : J => |(f k).val x - a.val x|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  linarith only [h, abs_nonneg ((f j).val x - a.val x)]

/-- A common replacement increases the mass distance between two labels
by at most the interface term for their original disagreement. -/
theorem torusFillingMassCost_splice_common_target_le
    (f g a : IndicatorFilling (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
      vectorMeasureOneFormEval V ω.val)
    (S : Set (Torus basis)) (hS : MeasurableSet S) {C : ℝ}
    (hCut : HasTorusSpliceCutoffs (fun x => |f.val x - g.val x|) S C) :
    torusFillingMassCost (torusIndicatorSplice S hS f a) (torusIndicatorSplice S hS g a) ≤
      ENNReal.ofReal ((torusFillingMassCost f g).toReal + 2 * C) := by
  let μ := latticeArea basis
  let d := densityParity (f.val - g.val)
  obtain ⟨D, hDfin, hD, _⟩ := exists_torusAreaIndicator_symmetricDifferenceBoundary f g U V hU hV
  let _ := hDfin
  let Z : VectorMeasure (Torus basis) Plane := 0
  let : IsFiniteMeasure Z.variation := by
    change IsFiniteMeasure (0 : VectorMeasure (Torus basis) Plane).variation
    rw [VectorMeasure.variation_zero]
    infer_instance
  have hZ (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property (0 : Lp ℝ 1 μ) = vectorMeasureOneFormEval Z ω.val := by
    simp [Z]
  have hWeight : (fun x => |(0 : Lp ℝ 1 μ) x - d x|) =ᵐ[μ] fun x => |f.val x - g.val x| := by
    filter_upwards [ae_densityParity_sub_eq_abs_sub g.val f.val g.property f.property,
      Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ)] with x hx h0
    change d x = _ at hx
    simp only [h0, Pi.zero_apply, zero_sub, abs_neg, hx, abs_abs]
  have hC' : HasTorusSpliceCutoffs (fun x => |(0 : Lp ℝ 1 μ) x - d x|) S C := by
    obtain ⟨χ, hχ, hRange, hLim, hGrad⟩ := hCut
    refine ⟨χ, hχ, hRange, hLim, fun n => ?_⟩
    rw [integral_congr_ae (hWeight.mono fun x hx => by rw [hx])]
    exact hGrad n
  change torusAreaDensityPerimeter
    (densityParity (densitySplice S hS f.val a.val - densitySplice S hS g.val a.val)) ≤ _
  rw [densitySplice_sub_densitySplice, sub_self, densityParity_densitySplice, densityParity_zero]
  refine (hC'.perimeter_le d 0 D Z hD hZ hS).trans (ENNReal.ofReal_le_ofReal ?_)
  have hZero : Z.variation.real S = 0 := by
    rw [show Z.variation = 0 from VectorMeasure.variation_zero, measureReal_zero_apply]
  have hPer : (torusFillingMassCost f g).toReal = D.variation.real univ := by
    change (torusAreaDensityPerimeter d).toReal = _
    rw [torusAreaDensityPerimeter_eq_variation_univ d D hD]
    rfl
  rw [hZero, add_zero, hPer]
  exact add_le_add (measureReal_mono (subset_univ _) (measure_ne_top D.variation univ)) le_rfl

set_option maxHeartbeats 1500000 in
/-- Common cutoffs for a finite set of labels control both directions of
the splice grid. Every label is spliced to the same anchor in the same
order. The regional perimeter excess is supplied separately for each cell. -/
theorem exists_torusSimultaneousSpliceStages
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (A : I → Set (Torus basis)) (hA : ∀ i, MeasurableSet (A i))
    (hDisjoint : Pairwise (fun i k => Disjoint (A i) (A k))) (hCover : (⋃ i, A i) = univ)
    (f : J → IndicatorFilling (latticeArea basis)) (a : IndicatorFilling (latticeArea basis))
    (U : J → VectorMeasure (Torus basis) Plane) (V : VectorMeasure (Torus basis) Plane)
    [∀ j, IsFiniteMeasure (U j).variation] [IsFiniteMeasure V.variation]
    (hU : ∀ j (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f j).val =
      vectorMeasureOneFormEval (U j) ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property a.val =
      vectorMeasureOneFormEval V ω.val)
    (C D : I → ℝ) (hC : ∀ i, 0 ≤ C i) (hD : ∀ i, 0 ≤ D i)
    (hCut : ∀ i, HasTorusSpliceCutoffs (torusFillingFamilyMismatch f a) (A i) (C i))
    {ε : ℝ} (hLocal : ∀ i j, (U j).variation.real (A i) + V.variation.real (A i) ≤ ε)
    (hRegional : ∀ i j, V.variation.real (A i) ≤ (U j).variation.real (A i) + D i) :
    ∃ p : Finset I → J → IndicatorFilling (latticeArea basis),
      (∀ j, p ∅ j = f j ∧ p Finset.univ j = a) ∧
      (∀ T j, (p T j).val = densitySplice (⋃ i ∈ T, A i)
        (MeasurableSet.biUnion T.countable_toSet fun i _ => hA i) (f j).val a.val) ∧
      (∀ T j, torusAreaDensityPerimeter (p T j).val ≤
        ENNReal.ofReal ((U j).variation.real univ + (∑ i, D i) + 2 * ∑ i, C i)) ∧
      (∀ T i, i ∉ T → ∀ j, torusFillingMassCost (p T j) (p (insert i T) j) ≤
        ENNReal.ofReal (ε + 2 * ∑ i, C i)) ∧
      (∀ T j k, torusFillingMassCost (p T j) (p T k) ≤
        ENNReal.ofReal ((torusFillingMassCost (f j) (f k)).toReal + 2 * ∑ i, C i)) ∧
      ∀ T j, ‖(p T j).val - a.val‖ ≤ ‖(f j).val - a.val‖ := by
  classical
  let μ := latticeArea basis
  let w := torusFillingFamilyMismatch f a
  let S (T : Finset I) := ⋃ i ∈ T, A i
  have hS (T : Finset I) : MeasurableSet (S T) :=
    MeasurableSet.biUnion T.countable_toSet (fun i _ => hA i)
  let p (T : Finset I) (j : J) := torusIndicatorSplice (S T) (hS T) (f j) a
  have hInt (u v : IndicatorFilling μ) : Integrable (fun x => |u.val x - v.val x|) μ :=
    ((L1.integrable_coeFn u.val).sub (L1.integrable_coeFn v.val)).abs
  have hw : Integrable w μ := integrable_torusFillingFamilyMismatch f a
  have hw₀ (x : Torus basis) : 0 ≤ w x := torusFillingFamilyMismatch_nonneg f a x
  have hTerm (j : J) (x : Torus basis) : |(f j).val x - a.val x| ≤ ∑ k : J, |(f k).val x - a.val x| :=
    Finset.single_le_sum (f := fun k : J => |(f k).val x - a.val x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hWeight₁ (j : J) (x : Torus basis) : |a.val x - (f j).val x| ≤ w x :=
    abs_sub_torusFilling_le_familyMismatch f a j x
  have hWeight₂ (j k : J) (x : Torus basis) : |(f j).val x - (f k).val x| ≤ w x := by
    have h := abs_sub_le ((f j).val x) (a.val x) ((f k).val x)
    rw [abs_sub_comm (a.val x)] at h
    change |(f j).val x - (f k).val x| ≤ 2 * ∑ l : J, |(f l).val x - a.val x|
    linarith only [h, hTerm j x, hTerm k x]
  have hCost (T : Finset I) : HasTorusSpliceCutoffs w (S T) (∑ i ∈ T, C i) :=
    HasTorusSpliceCutoffs.finset_union T A C hw hw₀ (fun i _ => hCut i)
  have hCostSum (T : Finset I) : ∑ i ∈ T, C i ≤ ∑ i, C i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hC i)
  have hRegionSum (ν : Measure (Torus basis)) [IsFiniteMeasure ν] (T : Finset I) :
      ν.real (S T) = ∑ i ∈ T, ν.real (A i) :=
    measureReal_biUnion_finset (fun _ _ _ _ hij => hDisjoint hij) (fun i _ => hA i)
  refine ⟨p, fun j => ⟨?_, ?_⟩, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change densitySplice (S ∅) (hS ∅) (f j).val a.val = (f j).val
    rw [densitySplice_congr_set (show S ∅ = ∅ by simp [S]) _ MeasurableSet.empty, densitySplice_empty]
  · apply Subtype.ext
    change densitySplice (S Finset.univ) (hS Finset.univ) (f j).val a.val = a.val
    rw [densitySplice_congr_set (show S Finset.univ = univ by simpa [S] using hCover)
      _ MeasurableSet.univ, densitySplice_univ]
  · intro T j
    have hC' := (hCost T).mono_weight (hInt a (f j)) hw (Eventually.of_forall (hWeight₁ j))
    change torusAreaDensityPerimeter (densitySplice (S T) (hS T) (f j).val a.val) ≤ _
    refine (hC'.perimeter_le (f j).val a.val (U j) V (hU j) hV (hS T)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hDom : ∑ i ∈ T, (V.variation.real (A i) - (U j).variation.real (A i)) ≤ ∑ i, D i :=
      (Finset.sum_le_sum fun i _ => (sub_le_iff_le_add).mpr (by
        rw [add_comm]; exact hRegional i j)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hD i))
    rw [Finset.sum_sub_distrib, ← hRegionSum V.variation T, ← hRegionSum (U j).variation T] at hDom
    rw [measureReal_compl (hS T)]
    linarith only [hDom, hCostSum T]
  · intro T i hi j
    have hDis : Disjoint (S T) (A i) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      obtain ⟨hkT, hxk⟩ := mem_iUnion.mp hk
      have hne : k ≠ i := fun he => hi (he ▸ hkT)
      exact disjoint_left.mp (hDisjoint hne) hxk hy
    have hIns : S (insert i T) = S T ∪ A i := by simp [S, Finset.set_biUnion_insert, union_comm]
    have hDiff : (p (insert i T) j).val - (p T j).val = densitySplice (A i) (hA i) 0 (a.val - (f j).val) := by
      change densitySplice (S (insert i T)) (hS (insert i T)) (f j).val a.val -
        densitySplice (S T) (hS T) (f j).val a.val = _
      rw [densitySplice_congr_set hIns _ ((hS T).union (hA i))]
      exact densitySplice_union_sub_of_disjoint (S T) (A i) (hS T) (hA i) hDis (f j).val a.val
    rw [torusFillingMassCost_comm]
    unfold torusFillingMassCost
    rw [hDiff, densityParity_densitySplice, densityParity_zero]
    let d := densityParity (a.val - (f j).val)
    obtain ⟨W, hWfin, hW, hWdom⟩ := exists_torusAreaIndicator_symmetricDifferenceBoundary a (f j) V (U j) hV (hU j)
    let _ := hWfin
    let Z : VectorMeasure (Torus basis) Plane := 0
    let : IsFiniteMeasure Z.variation := by
      change IsFiniteMeasure (0 : VectorMeasure (Torus basis) Plane).variation
      rw [VectorMeasure.variation_zero]
      infer_instance
    have hZ (ω : SmoothTorusOneForm basis) :
        areaDensityBoundary ω.val ω.property (0 : Lp ℝ 1 μ) = vectorMeasureOneFormEval Z ω.val := by simp [Z]
    have hC' := (hCut i).mono_weight (hInt a (f j)) hw (Eventually.of_forall (hWeight₁ j))
    have hEq : (fun x => |d x - (0 : Lp ℝ 1 μ) x|) =ᵐ[μ] (fun x => |a.val x - (f j).val x|) := by
      filter_upwards [ae_densityParity_sub_eq_abs_sub (f j).val a.val (f j).property a.property,
        Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ)] with x hx hz
      change d x = _ at hx
      simp only [hz, Pi.zero_apply, sub_zero, hx, abs_abs]
    have hCut' : HasTorusSpliceCutoffs (fun x => |d x - (0 : Lp ℝ 1 μ) x|) (A i) (C i) := by
      obtain ⟨χ, hχ, hχR, hχL, hχB⟩ := hC'
      refine ⟨χ, hχ, hχR, hχL, fun n => ?_⟩
      rw [integral_congr_ae (hEq.mono fun x hx => by rw [hx])]
      exact hχB n
    refine (hCut'.perimeter_le 0 d Z W hZ hW (hA i)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hVar := ENNReal.toReal_mono (measure_ne_top (V.variation + (U j).variation) (A i))
      (Measure.le_iff'.mp (hWdom.trans VectorMeasure.variation_sub_le) (A i))
    rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hVar
    change W.variation.real (A i) ≤ V.variation.real (A i) + (U j).variation.real (A i) at hVar
    rw [show Z.variation = 0 from VectorMeasure.variation_zero, measureReal_zero_apply, zero_add]
    linarith only [hVar, hLocal i j, Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ i)]
  · intro T j k
    have hC' := (hCost T).mono_weight (hInt (f j) (f k)) hw (Eventually.of_forall (hWeight₂ j k))
    exact (torusFillingMassCost_splice_common_target_le (f j) (f k) a (U j) (U k)
      (hU j) (hU k) (S T) (hS T) hC').trans
      (ENNReal.ofReal_le_ofReal (by linarith only [hCostSum T]))
  · intro T j
    change ‖densitySplice (S T) (hS T) (f j).val a.val - a.val‖ ≤ _
    rw [← densitySplice_compl (S T) (hS T)]
    exact norm_densitySplice_sub_left_le (S T)ᶜ (hS T).compl a.val (f j).val

end MinMax.FlatTorus
