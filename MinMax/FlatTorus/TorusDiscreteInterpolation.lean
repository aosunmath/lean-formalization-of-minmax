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

open MeasureTheory Metric Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- At a fixed no-concentration scale, sufficient `L¹` closeness gives
a finite chain of small jumps whose perimeters exceed the larger
endpoint perimeter by at most the prescribed tolerance. -/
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
  classical
  obtain ⟨s, C, hC, hCutCover⟩ := exists_finite_torusCutCover (basis := basis) hr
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
  refine ⟨B / 2, half_pos hB, ?_⟩
  intro f g U V hUfin hVfin hU hV hUBall hVBall hMismatch
  let μ := latticeArea basis
  let w (y : Torus basis) := |g.val y - f.val y|
  have hw : Integrable w μ := ((L1.integrable_coeFn g.val).sub (L1.integrable_coeFn f.val)).abs
  have hw₀ (y : Torus basis) : 0 ≤ w y := abs_nonneg _
  obtain ⟨A, hA, hCover⟩ := hCutCover w hw hw₀ B hB hMismatch
  let F (i : Fin s.card) := A (x i)
  let S := disjointed F
  let J (i : Fin s.card) := k i * B
  have hF (i : Fin s.card) : MeasurableSet (F i) := (hA (x i) (hx i)).2.2.1
  have hFCut (i : Fin s.card) : HasTorusSpliceCutoffs w (F i) (c i * B) :=
    (hA (x i) (hx i)).2.2.2
  have hCell (i : Fin s.card) : S i = F i \ (⋃ j ∈ Finset.Iio i, F j) := by
    change disjointed F i = _
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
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
  have hSubset (i : Fin s.card) : S i ⊆ ball (x i) r :=
    (disjointed_subset F i).trans (hA (x i) (hx i)).2.1
  have hLocal (i : Fin s.card) : U.variation.real (S i) + V.variation.real (S i) ≤ ε / 2 := by
    have hU := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (hSubset i)).trans (hUBall (x i)))
    have hV := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (hSubset i)).trans (hVBall (x i)))
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 4)] at hU hV
    change U.variation.real (S i) ≤ ε / 4 at hU
    change V.variation.real (S i) ≤ ε / 4 at hV
    linarith only [hU, hV]
  have hPath := indicatorCellSpliceChain Finset.univ S hS
    (fun i _ j _ hij => disjoint_disjointed F hij) hAll f g U V hU hV J
    (fun i _ => mul_nonneg (hk i) hB.le) (fun i _ => hSCut i)
    (fun i _ => hLocal i)
  have hCost : 2 * (∑ i : Fin s.card, J i) ≤ ε / 2 := by
    simpa only [J, ← Finset.sum_mul, K] using hBK
  have hNorm : ‖g.val - f.val‖ < B / 2 := by
    rw [L1.norm_eq_integral_norm, integral_congr_ae ((Lp.coeFn_sub g.val f.val).mono fun x hx => by
      rw [hx, Pi.sub_apply, Real.norm_eq_abs])]
    exact hMismatch
  refine Relation.ReflTransGen.mono (fun p q ⟨hp, hq, hpq, hpNear, hqNear⟩ => ?_) f g hPath
  have hM := ENNReal.ofReal_le_ofReal (show
      max (U.variation.real univ) (V.variation.real univ) + 2 * ∑ i : Fin s.card, J i ≤
        max (U.variation.real univ) (V.variation.real univ) + ε by linarith)
  exact ⟨hp.trans hM, hq.trans hM, hpq.trans (ENNReal.ofReal_le_ofReal (by linarith)),
    hpNear.trans_lt hNorm, hqNear.trans_lt hNorm⟩

end MinMax.FlatTorus
