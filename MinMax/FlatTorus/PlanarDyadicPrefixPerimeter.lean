import MinMax.FlatTorus.PlanarDisjointRestrictions
import MinMax.FlatTorus.PlanarDyadicCells
import MinMax.FlatTorus.SpliceParity

/-!
# Perimeter bounds for restrictions to a dyadic prefix

For the digit-selected squares, the interior variation is counted once,
while the added interface costs are bounded by the geometric side-length
sum.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

abbrev PlanarDyadicPrefixDigitIndex (n k : ℕ) :=
  Σ j : Fin n, Fin (quaternaryPrefixDigit k j.val)

def planarDyadicPrefixDigitCell (o : Plane) (r : ℝ) (n k : ℕ)
    (i : PlanarDyadicPrefixDigitIndex n k) : Set Plane :=
  planarDyadicCell o r (n - i.1.val) (4 * (k / 4 ^ (i.1.val + 1)) + i.2.val)

theorem measurableSet_planarDyadicCell (o : Plane) (r : ℝ) (n k : ℕ) :
    MeasurableSet (planarDyadicCell o r n k) :=
  measurableSet_planarDyadicSquare _ _

theorem measurableSet_planarDyadicPrefix (o : Plane) (r : ℝ) (n k : ℕ) :
    MeasurableSet (planarDyadicPrefix o r n k) :=
  MeasurableSet.iUnion fun _ => measurableSet_planarDyadicCell _ _ _ _

private theorem prefixDigitIndex_ext {n k : ℕ} {i j : PlanarDyadicPrefixDigitIndex n k}
    (h : (i.1.val, i.2.val) = (j.1.val, j.2.val)) : i = j := by
  rcases i with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases j with ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  have h₁ : a = c := congrArg Prod.fst h
  have h₂ : b = d := congrArg Prod.snd h
  subst c
  subst d
  rfl

/-- Summable side-length costs on the selected squares give a perimeter
bound for the whole prefix with coefficient one on its original variation. -/
theorem exists_planarDyadicPrefix_boundary_mass_le
    (o : Plane) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (n k : ℕ) (hk : k < 4 ^ n)
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    (hCut : ∀ i : PlanarDyadicPrefixDigitIndex n k,
      ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧
        HasPlanarDensityBoundary (densitySplice (planarDyadicPrefixDigitCell o r n k i)
          (measurableSet_planarDyadicCell _ _ _ _) 0 u) W ∧
        W.variation univ ≤ U.variation (planarDyadicPrefixDigitCell o r n k i) +
          ENNReal.ofReal (C * (r / (2 : ℝ) ^ (n - i.1.val)))) :
    ∃ V : VectorMeasure Plane Plane, IsFiniteMeasure V.variation ∧
      HasPlanarDensityBoundary (densitySplice (planarDyadicPrefix o r n k)
        (measurableSet_planarDyadicPrefix _ _ _ _) 0 u) V ∧
      V.variation univ ≤ U.variation (planarDyadicPrefix o r n k) +
        ENNReal.ofReal (C * (3 * r)) := by
  classical
  let I := PlanarDyadicPrefixDigitIndex n k
  let A := planarDyadicPrefixDigitCell o r n k
  let s : Finset I := Finset.univ
  have hA (i : I) : MeasurableSet (A i) := measurableSet_planarDyadicCell _ _ _ _
  have hPair : (s : Set I).PairwiseDisjoint A := by
    intro i _ j _ hij
    exact disjoint_planarDyadicPrefix_digitCells o hr n k hk i.1.isLt j.1.isLt
      i.2.isLt j.2.isLt (fun he => hij (prefixDigitIndex_ext he))
  have hCover : planarDyadicPrefix o r n k = ⋃ i ∈ s, A i := by
    ext p
    rw [mem_planarDyadicPrefix_iff_digitCells o hr n k hk p]
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj, d, hd, hp⟩
      exact ⟨⟨⟨j, hj⟩, ⟨d, hd⟩⟩, Finset.mem_univ _, hp⟩
    · rintro ⟨i, _, hp⟩
      exact ⟨i.1.val, i.1.isLt, i.2.val, i.2.isLt, hp⟩
  choose W hFin hW hBound using hCut
  obtain ⟨V, hVfin, hV, hVariation⟩ :=
    exists_planarBoundary_of_disjoint_restrictions s A hA hPair u W
      (fun i _ => hFin i) (fun i _ => hW i)
  refine ⟨V, hVfin, ?_, ?_⟩
  · rw [densitySplice_congr_set hCover _ _ 0 u]
    exact hV
  · have hSumU : (∑ i ∈ s, U.variation (A i)) = U.variation (planarDyadicPrefix o r n k) :=
      (measure_biUnion_finset hPair (fun i _ => hA i)).symm.trans (congrArg U.variation hCover.symm)
    calc
      V.variation univ ≤ ∑ i ∈ s, (W i).variation univ := by
        simpa only [Measure.finsetSum_apply] using hVariation univ
      _ ≤ ∑ i ∈ s, (U.variation (A i) + ENNReal.ofReal (C * (r / (2 : ℝ) ^ (n - i.1.val)))) :=
        Finset.sum_le_sum fun i _ => hBound i
      _ = U.variation (planarDyadicPrefix o r n k) +
          ENNReal.ofReal (C * ∑ i ∈ s, r / (2 : ℝ) ^ (n - i.1.val)) := by
        rw [Finset.sum_add_distrib, hSumU, ← ENNReal.ofReal_sum_of_nonneg
          (fun _ _ => mul_nonneg hC (div_nonneg hr (by positivity))), Finset.mul_sum]
      _ ≤ _ := by
        dsimp only [s, I]
        gcongr
        exact sum_quaternaryPrefix_digitSideLengths_le n k hr

end MinMax.FlatTorus
