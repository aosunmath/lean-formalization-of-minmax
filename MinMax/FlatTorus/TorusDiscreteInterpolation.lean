import Mathlib.Order.Disjointed
import MinMax.FlatTorus.TorusCellSplice
import MinMax.FlatTorus.TorusCutCover

/-!
# Discrete interpolation between nearby indicator fillings

A finite torus cover at a no-concentration scale produces disjoint
cells. Close fillings can be joined by replacing those cells, with
small symmetric-difference perimeter at each step.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A cut cover with uniformly controlled interface costs gives small
splice steps and preserves any property shared by its partial splices. -/
theorem exists_indicatorSpliceChain_of_small_mismatch_of_cutCover_localized
    (R : Torus basis → Set (Torus basis)) (Inv : Set (Torus basis) → Prop)
    (hDiff : ∀ S T, Inv S → Inv T → Inv (S \ T))
    (hUnion : ∀ {I : Type} (T : Finset I) (A : I → Set (Torus basis)),
      (∀ i ∈ T, Inv (A i)) → Inv (⋃ i ∈ T, A i))
    (hCutCover : ∃ (s : Finset (Torus basis)) (C : Torus basis → ℝ),
      (∀ x ∈ s, 0 ≤ C x) ∧
      ∀ (w : Torus basis → ℝ) (_ : Integrable w (latticeArea basis)) (_ : ∀ x, 0 ≤ w x)
        (B : ℝ) (_ : 0 < B) (_ : (∫ x, w x ∂latticeArea basis) < B / 2),
      ∃ A : Torus basis → Set (Torus basis),
        (∀ x ∈ s, A x ⊆ R x ∧ MeasurableSet (A x) ∧ HasTorusSpliceCutoffs w (A x) (C x * B) ∧
          Inv (A x)) ∧ (⋃ x ∈ s, A x) = univ)
    (P : IndicatorFilling (latticeArea basis) → Prop) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
      ∀ (f g : IndicatorFilling (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
        vectorMeasureOneFormEval U ω.val) →
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
        vectorMeasureOneFormEval V ω.val) →
      (∀ S (hS : MeasurableSet S), Inv S → ∀ p : IndicatorFilling (latticeArea basis),
        p.val = densitySplice S hS f.val g.val → P p) →
      (∀ x, U.variation (R x) ≤ ENNReal.ofReal (ε / 4)) →
      (∀ x, V.variation (R x) ≤ ENNReal.ofReal (ε / 4)) →
      (∫ x, |g.val x - f.val x| ∂latticeArea basis) < η →
      Relation.ReflTransGen (fun p q : IndicatorFilling (latticeArea basis) =>
        torusAreaDensityPerimeter p.val ≤ ENNReal.ofReal
          (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
        torusAreaDensityPerimeter q.val ≤ ENNReal.ofReal
          (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
        torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ ENNReal.ofReal ε ∧
        ‖p.val - f.val‖ < η ∧ ‖q.val - f.val‖ < η ∧ P p ∧ P q ∧
        ∃ x, ∀ᵐ y ∂latticeArea basis, y ∉ R x → p.val y = q.val y) f g := by
  classical
  obtain ⟨s, C, hC, hSelect⟩ := hCutCover
  let d := s.equivFin.symm
  let x (i : Fin s.card) : Torus basis := (d i).val
  have hx (i : Fin s.card) : x i ∈ s := (d i).property
  let c (i : Fin s.card) : ℝ := C (x i)
  have hc (i : Fin s.card) : 0 ≤ c i := hC (x i) (hx i)
  let k (i : Fin s.card) : ℝ := c i + ∑ j ∈ Finset.Iio i, c j
  have hk (i : Fin s.card) : 0 ≤ k i := add_nonneg (hc i) (Finset.sum_nonneg fun j _ => hc j)
  let K : ℝ := ∑ i : Fin s.card, k i
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => hk i
  let B := ε / (4 * (1 + K))
  have hB : 0 < B := div_pos hε (by linarith)
  have hBK : 2 * (K * B) ≤ ε / 2 := by
    have hp : 0 < 4 * (1 + K) := by linarith
    calc
      _ = (2 * K * ε) / (4 * (1 + K)) := by dsimp [B]; ring
      _ ≤ _ := (div_le_iff₀ hp).mpr (by nlinarith only [hε])
  have hBLe : B ≤ ε := div_le_self hε.le (by linarith)
  refine ⟨B / 2, half_pos hB, (half_le_self hB.le).trans hBLe, ?_⟩
  intro f g U V hUfin hVfin hU hV hPreserved hUBall hVBall hMismatch
  let μ := latticeArea basis
  let w (y : Torus basis) := |g.val y - f.val y|
  have hw : Integrable w μ := ((L1.integrable_coeFn g.val).sub (L1.integrable_coeFn f.val)).abs
  have hw₀ (y : Torus basis) : 0 ≤ w y := abs_nonneg _
  obtain ⟨A, hA, hCover⟩ := hSelect w hw hw₀ B hB hMismatch
  let F (i : Fin s.card) := A (x i)
  let S := disjointed F
  let J (i : Fin s.card) := k i * B
  have hF (i : Fin s.card) : MeasurableSet (F i) := (hA (x i) (hx i)).2.1
  have hFCut (i : Fin s.card) : HasTorusSpliceCutoffs w (F i) (c i * B) :=
    (hA (x i) (hx i)).2.2.1
  have hCell (i : Fin s.card) : S i = F i \ (⋃ j ∈ Finset.Iio i, F j) := by
    change disjointed F i = _
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
  have hSInv (i : Fin s.card) : Inv (S i) := by
    rw [hCell]
    exact hDiff _ _ (hA (x i) (hx i)).2.2.2
      (hUnion (Finset.Iio i) F (fun j _ => (hA (x j) (hx j)).2.2.2))
  have hS (i : Fin s.card) : MeasurableSet (S i) := by
    rw [hCell]
    exact (hF i).diff (MeasurableSet.biUnion (Finset.Iio i).countable_toSet (fun j _ => hF j))
  have hSCut (i : Fin s.card) : HasTorusSpliceCutoffs w (S i) (J i) := by
    have hPrev := HasTorusSpliceCutoffs.finset_union (Finset.Iio i) F (fun j => c j * B) hw hw₀
      fun j _ => hFCut j
    rw [hCell, Set.sdiff_eq]
    simpa only [J, k, add_mul, Finset.sum_mul] using (hFCut i).inter hw hw₀ hPrev.compl
  have hAll : (⋃ i ∈ (Finset.univ : Finset (Fin s.card)), S i) = univ := by
    simp only [Finset.mem_univ, iUnion_true]
    rw [iUnion_disjointed, ← hCover]
    ext q
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨x i, mem_iUnion.mpr ⟨hx i, hi⟩⟩
    · intro h
      obtain ⟨z, hz⟩ := mem_iUnion.mp h
      obtain ⟨hzs, hzq⟩ := mem_iUnion.mp hz
      obtain ⟨i, hi⟩ := d.surjective ⟨z, hzs⟩
      refine mem_iUnion.mpr ⟨i, ?_⟩
      exact Eq.mpr (congrArg (fun z : ↥s => q ∈ A z.val) hi) hzq
  have hSubset (i : Fin s.card) : S i ⊆ R (x i) :=
    (disjointed_subset F i).trans (hA (x i) (hx i)).1
  have hLocal (i : Fin s.card) : U.variation.real (S i) + V.variation.real (S i) ≤ ε / 2 := by
    have hU := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (hSubset i)).trans (hUBall (x i)))
    have hV := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (hSubset i)).trans (hVBall (x i)))
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 4)] at hU hV
    change U.variation.real (S i) ≤ ε / 4 at hU
    change V.variation.real (S i) ≤ ε / 4 at hV
    linarith only [hU, hV]
  have hPath := indicatorCellSpliceChain_of_preserved_localized Finset.univ S hS
    (fun i _ j _ hij => disjoint_disjointed F hij) hAll f g U V hU hV J
    (fun i _ => mul_nonneg (hk i) hB.le) (fun i _ => hSCut i)
    (fun i _ => hLocal i) P (fun T _ hT p hp => hPreserved _ hT
      (hUnion T S (fun i _ => hSInv i)) p hp)
  have hCost : 2 * (∑ i : Fin s.card, J i) ≤ ε / 2 := by
    simpa only [J, ← Finset.sum_mul, K] using hBK
  have hNorm : ‖g.val - f.val‖ < B / 2 := by
    rw [L1.norm_eq_integral_norm, integral_congr_ae ((Lp.coeFn_sub g.val f.val).mono fun x hx => by
      rw [hx, Pi.sub_apply, Real.norm_eq_abs])]
    exact hMismatch
  refine Relation.ReflTransGen.mono (fun p q ⟨hp, hq, hpq, hpNear, hqNear, hpP, hqP, i, _, hi⟩ => ?_) f g hPath
  have hM := ENNReal.ofReal_le_ofReal (show
      max (U.variation.real univ) (V.variation.real univ) + 2 * ∑ i : Fin s.card, J i ≤
        max (U.variation.real univ) (V.variation.real univ) + ε by linarith)
  exact ⟨hp.trans hM, hq.trans hM, hpq.trans (ENNReal.ofReal_le_ofReal (by linarith)),
    hpNear.trans_lt hNorm, hqNear.trans_lt hNorm, hpP, hqP, x i,
    hi.mono fun _ hy hOut => hy (fun hm => hOut (hSubset i hm))⟩

/-- At a fixed no-concentration scale, sufficient `L¹` closeness gives
a finite chain of small jumps whose perimeters exceed the larger
endpoint perimeter by at most the prescribed tolerance. -/
theorem exists_indicatorSpliceChain_of_small_mismatch_localized {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
      ∀ (f g : IndicatorFilling (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
        vectorMeasureOneFormEval U ω.val) →
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
        vectorMeasureOneFormEval V ω.val) →
      (∀ x, U.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
      (∀ x, V.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
      (∫ x, |g.val x - f.val x| ∂latticeArea basis) < η →
      Relation.ReflTransGen (fun p q : IndicatorFilling (latticeArea basis) =>
        torusAreaDensityPerimeter p.val ≤ ENNReal.ofReal
          (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
        torusAreaDensityPerimeter q.val ≤ ENNReal.ofReal
          (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
        torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ ENNReal.ofReal ε ∧
        ‖p.val - f.val‖ < η ∧ ‖q.val - f.val‖ < η ∧
        ∃ x, ∀ᵐ y ∂latticeArea basis, y ∉ ball x r → p.val y = q.val y) f g := by
  have hCover : ∃ (s : Finset (Torus basis)) (C : Torus basis → ℝ),
      (∀ x ∈ s, 0 ≤ C x) ∧
      ∀ (w : Torus basis → ℝ) (_ : Integrable w (latticeArea basis)) (_ : ∀ x, 0 ≤ w x)
        (B : ℝ) (_ : 0 < B) (_ : (∫ x, w x ∂latticeArea basis) < B / 2),
      ∃ A : Torus basis → Set (Torus basis),
        (∀ x ∈ s, A x ⊆ ball x r ∧ MeasurableSet (A x) ∧ HasTorusSpliceCutoffs w (A x) (C x * B) ∧
          True) ∧ (⋃ x ∈ s, A x) = univ := by
    obtain ⟨s, C, hC, hChoose⟩ := exists_finite_torusCutCover (basis := basis) hr
    refine ⟨s, C, hC, fun w hw hw₀ B hB hMass => ?_⟩
    obtain ⟨A, hA, hAll⟩ := hChoose w hw hw₀ B hB hMass
    exact ⟨A, fun x hx => ⟨(hA x hx).2.1, (hA x hx).2.2.1, (hA x hx).2.2.2, trivial⟩, hAll⟩
  obtain ⟨η, hη, hηLe, h⟩ := exists_indicatorSpliceChain_of_small_mismatch_of_cutCover_localized
    (fun x => ball x r) (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
    hCover (fun _ => True) hε
  refine ⟨η, hη, hηLe, fun f g U V hUfin hVfin hU hV hUBall hVBall hMismatch => ?_⟩
  exact Relation.ReflTransGen.mono
    (fun _ _ ⟨hp, hq, hJump, hNear, hNear', _, _, hSupport⟩ => ⟨hp, hq, hJump, hNear, hNear', hSupport⟩) f g
    (h f g U V hU hV (fun _ _ _ _ _ => trivial) hUBall hVBall hMismatch)

/-- The perimeter and proximity estimates from a controlled cut cover. -/
theorem exists_indicatorSpliceChain_of_small_mismatch_of_cutCover
    (R : Torus basis → Set (Torus basis)) (Inv : Set (Torus basis) → Prop)
    (hDiff : ∀ S T, Inv S → Inv T → Inv (S \ T))
    (hUnion : ∀ {I : Type} (T : Finset I) (A : I → Set (Torus basis)),
      (∀ i ∈ T, Inv (A i)) → Inv (⋃ i ∈ T, A i))
    (hCutCover : ∃ (s : Finset (Torus basis)) (C : Torus basis → ℝ),
      (∀ x ∈ s, 0 ≤ C x) ∧
      ∀ (w : Torus basis → ℝ) (_ : Integrable w (latticeArea basis)) (_ : ∀ x, 0 ≤ w x)
        (B : ℝ) (_ : 0 < B) (_ : (∫ x, w x ∂latticeArea basis) < B / 2),
      ∃ A : Torus basis → Set (Torus basis),
        (∀ x ∈ s, A x ⊆ R x ∧ MeasurableSet (A x) ∧ HasTorusSpliceCutoffs w (A x) (C x * B) ∧
          Inv (A x)) ∧ (⋃ x ∈ s, A x) = univ)
    (P : IndicatorFilling (latticeArea basis) → Prop) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (f g : IndicatorFilling (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
        vectorMeasureOneFormEval U ω.val) →
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
        vectorMeasureOneFormEval V ω.val) →
      (∀ S (hS : MeasurableSet S), Inv S → ∀ p : IndicatorFilling (latticeArea basis),
        p.val = densitySplice S hS f.val g.val → P p) →
      (∀ x, U.variation (R x) ≤ ENNReal.ofReal (ε / 4)) →
      (∀ x, V.variation (R x) ≤ ENNReal.ofReal (ε / 4)) →
      (∫ x, |g.val x - f.val x| ∂latticeArea basis) < η →
      Relation.ReflTransGen (fun p q : IndicatorFilling (latticeArea basis) =>
        torusAreaDensityPerimeter p.val ≤ ENNReal.ofReal
          (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
        torusAreaDensityPerimeter q.val ≤ ENNReal.ofReal
          (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
        torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ ENNReal.ofReal ε ∧
        ‖p.val - f.val‖ < η ∧ ‖q.val - f.val‖ < η ∧ P p ∧ P q) f g := by
  obtain ⟨η, hη, _, h⟩ := exists_indicatorSpliceChain_of_small_mismatch_of_cutCover_localized
    R Inv hDiff hUnion hCutCover P hε
  refine ⟨η, hη, fun f g U V hUfin hVfin hU hV hP hUBall hVBall hMismatch => ?_⟩
  exact Relation.ReflTransGen.mono
    (fun _ _ ⟨hp, hq, hJump, hNear, hNear', hpP, hqP, _⟩ => ⟨hp, hq, hJump, hNear, hNear', hpP, hqP⟩) f g
    (h f g U V hU hV hP hUBall hVBall hMismatch)

/-- At a fixed no-concentration scale, nearby fillings have a discrete chain
with controlled perimeter and `L¹` distance. -/
theorem exists_indicatorSpliceChain_of_small_mismatch {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (f g : IndicatorFilling (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
        vectorMeasureOneFormEval U ω.val) →
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
        vectorMeasureOneFormEval V ω.val) →
      (∀ x, U.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
      (∀ x, V.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
      (∫ x, |g.val x - f.val x| ∂latticeArea basis) < η →
      Relation.ReflTransGen (fun p q : IndicatorFilling (latticeArea basis) =>
        torusAreaDensityPerimeter p.val ≤ ENNReal.ofReal
          (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
        torusAreaDensityPerimeter q.val ≤ ENNReal.ofReal
          (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
        torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ ENNReal.ofReal ε ∧
        ‖p.val - f.val‖ < η ∧ ‖q.val - f.val‖ < η) f g := by
  obtain ⟨η, hη, _, h⟩ := exists_indicatorSpliceChain_of_small_mismatch_localized (basis := basis) hr hε
  refine ⟨η, hη, fun f g U V hUfin hVfin hU hV hUBall hVBall hMismatch => ?_⟩
  exact Relation.ReflTransGen.mono
    (fun _ _ ⟨hp, hq, hJump, hNear, hNear', _⟩ => ⟨hp, hq, hJump, hNear, hNear'⟩) f g
    (h f g U V hU hV hUBall hVBall hMismatch)

end MinMax.FlatTorus
