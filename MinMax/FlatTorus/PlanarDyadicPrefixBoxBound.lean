import MinMax.FlatTorus.PlanarBoxRestriction
import MinMax.FlatTorus.PlanarDyadicPrefixPerimeter

/-!
# A uniform perimeter bound for dyadic prefixes

An open rectangle and its half-open version cut out the same area density.
The rectangle estimate and the disjoint prefix decomposition give one
interface bound valid at every depth.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

private theorem mem_planarOpenBox_square_iff (o : Plane) (r : ℝ) (p : Plane) :
    p ∈ planarOpenBox (o 0) (o 0 + r) (o 1) (o 1 + r) ↔
      ∀ i : Fin 2, p i ∈ Ioo (o i) (o i + r) := by
  change (o 0 < p 0 ∧ p 0 < o 0 + r ∧ o 1 < p 1 ∧ p 1 < o 1 + r) ↔ _
  constructor
  · intro h i
    fin_cases i
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.2.2.1, h.2.2.2⟩
  · intro h
    exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩

/-- Open and half-open versions of a square give the same density restriction. -/
theorem densitySplice_planarDyadicSquare_eq_planarOpenBox (o : Plane) (r : ℝ)
    (u : Lp ℝ 1 (volume : Measure Plane)) :
    densitySplice (planarDyadicSquare o r) (measurableSet_planarDyadicSquare _ _) 0 u =
      densitySplice (planarOpenBox (o 0) (o 0 + r) (o 1) (o 1 + r))
        (measurableSet_planarOpenBox _ _ _ _) 0 u := by
  let O := planarOpenBox (o 0) (o 0 + r) (o 1) (o 1 + r)
  let S := planarDyadicSquare o r
  have hO : MeasurableSet O := measurableSet_planarOpenBox _ _ _ _
  have hS : MeasurableSet S := measurableSet_planarDyadicSquare _ _
  apply Lp.ext
  filter_upwards [ae_densitySplice_zero_eq_indicator S hS u,
    ae_densitySplice_zero_eq_indicator O hO u, ae_mem_planarDyadicSquare_iff_open o r]
      with p hsp hop hp
  have hMem : p ∈ S ↔ p ∈ O := hp.trans (mem_planarOpenBox_square_iff o r p).symm
  rw [hsp, hop]
  by_cases h : p ∈ S
  · rw [indicator_of_mem h, indicator_of_mem (hMem.mp h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun ho => h (hMem.mpr ho))]

/-- The planar box estimate also applies to a half-open square. -/
theorem exists_planarDyadicSquare_boundary_mass_le (o : Plane) {r : ℝ} (hr : 0 < r)
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), |u x| ≤ 1) :
    ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧
      HasPlanarDensityBoundary (densitySplice (planarDyadicSquare o r)
        (measurableSet_planarDyadicSquare _ _) 0 u) W ∧
      W.variation univ ≤ U.variation (planarDyadicSquare o r) +
        ENNReal.ofReal ((2 * planarBoxRestrictionConstant) * r) := by
  let O := planarOpenBox (o 0) (o 0 + r) (o 1) (o 1 + r)
  let S := planarDyadicSquare o r
  have hO : MeasurableSet O := measurableSet_planarOpenBox _ _ _ _
  have hS : MeasurableSet S := measurableSet_planarDyadicSquare _ _
  have hOS : O ⊆ S := by
    intro p hp i
    have h := (mem_planarOpenBox_square_iff o r p).mp hp i
    exact ⟨h.1.le, h.2⟩
  have hEq : densitySplice S hS 0 u = densitySplice O hO 0 u :=
    densitySplice_planarDyadicSquare_eq_planarOpenBox o r u
  obtain ⟨W, hWfin, hW, hMass⟩ := exists_planarBoxRestrict_boundary_mass_le u U hU
    (lt_add_of_pos_right (o 0) hr) (lt_add_of_pos_right (o 1) hr) hu
  let _ := hWfin
  refine ⟨W, hWfin, ?_, ?_⟩
  · rw [show densitySplice (planarDyadicSquare o r) (measurableSet_planarDyadicSquare _ _) 0 u =
      densitySplice O hO 0 u from hEq]
    exact hW
  · have hMass' : W.variation.real univ ≤
        U.variation.real S + (2 * planarBoxRestrictionConstant) * r := by
      refine hMass.trans ?_
      change U.variation.real O + planarBoxRestrictionConstant * ((o 0 + r - o 0) + (o 1 + r - o 1)) ≤ _
      have hSide : planarBoxRestrictionConstant * ((o 0 + r - o 0) + (o 1 + r - o 1)) =
          (2 * planarBoxRestrictionConstant) * r := by ring
      rw [hSide]
      exact add_le_add (measureReal_mono hOS (measure_ne_top U.variation S)) le_rfl
    rw [← ENNReal.ofReal_toReal (measure_ne_top W.variation univ)]
    refine (ENNReal.ofReal_le_ofReal hMass').trans_eq ?_
    rw [ENNReal.ofReal_add (measureReal_nonneg (μ := U.variation) (s := S))
      (mul_nonneg (mul_nonneg two_pos.le planarBoxRestrictionConstant_nonneg) hr.le),
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top U.variation S)]

/-- Restricting a bounded density to any dyadic prefix costs at most its
original variation there plus a universal multiple of the parent side. -/
theorem exists_planarDyadicPrefix_boundary_mass_le_of_bounded
    (o : Plane) {r : ℝ} (hr : 0 < r) (n k : ℕ) (hk : k ≤ 4 ^ n)
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), |u x| ≤ 1) :
    ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧
      HasPlanarDensityBoundary (densitySplice (planarDyadicPrefix o r n k)
        (measurableSet_planarDyadicPrefix _ _ _ _) 0 u) W ∧
      W.variation univ ≤ U.variation (planarDyadicPrefix o r n k) +
        ENNReal.ofReal ((2 * planarBoxRestrictionConstant) * (3 * r)) := by
  rcases lt_or_eq_of_le hk with hk' | rfl
  · apply exists_planarDyadicPrefix_boundary_mass_le o hr.le
      (mul_nonneg two_pos.le planarBoxRestrictionConstant_nonneg) n k hk' u U
    intro i
    exact exists_planarDyadicSquare_boundary_mass_le _
      (div_pos hr (by positivity)) u U hU hu
  · obtain ⟨W, hWfin, hW, hMass⟩ := exists_planarDyadicSquare_boundary_mass_le o hr u U hU hu
    have hFull := planarDyadicPrefix_full o hr.le n
    refine ⟨W, hWfin, ?_, ?_⟩
    · rw [densitySplice_congr_set hFull _ _ 0 u]
      exact hW
    · rw [hFull]
      refine hMass.trans ?_
      have hConstant := planarBoxRestrictionConstant_nonneg
      gcongr
      linarith only [hr]

end MinMax.FlatTorus
