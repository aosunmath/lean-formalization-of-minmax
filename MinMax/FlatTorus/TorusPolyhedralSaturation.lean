import MinMax.FlatTorus.TorusFundamentalRefinement
import MinMax.FlatTorus.TorusFundamentalTriangleDensities
import MinMax.FlatTorus.TorusPolyhedralHalfspaces

/-! # Integer operations on projected polyhedral densities -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

private theorem ae_projected_triangle_scaled_orientation (a b c : Plane) (k : ℤ)
    (hSub : planarTriangleHull a b c ⊆ parallelepiped basis) :
    ((k * triangleOrientation a b c) • torusTriangleDensity basis a b c : Lp ℝ 1 (latticeArea basis)) =ᵐ[latticeArea basis]
      fun q => (k : ℝ) * (planarTriangleHull a b c).indicator (1 : Plane → ℝ) (torusFractionalLift basis q) := by
  let s := triangleOrientation a b c
  let D := torusTriangleDensity basis a b c
  have hScaled := Lp.coeFn_smul ((k * s : ℤ) : ℝ) D
  rw [Int.cast_smul_eq_zsmul] at hScaled
  have hProjected := ae_torusTriangleDensity_eq_indicator_fractionalLift a b c hSub
  by_cases hd : parallelogramDet (b - a) (c - b) = 0
  · have hNull : ∀ᵐ x ∂(volume : Measure Plane), x ∉ planarTriangleHull a b c := by
      apply ae_iff.mpr
      rw [show {x | ¬ x ∉ planarTriangleHull a b c} = planarTriangleHull a b c by ext x; simp]
      exact volume_planarTriangleHull_eq_zero_of_det_eq_zero hd
    have hNull' := ae_torusFractionalLift_all_lattice_translates basis hNull
    filter_upwards [hScaled, hProjected, hNull'] with q hq hProjected' hNull''
    have hx : torusFractionalLift basis q ∉ planarTriangleHull a b c := by
      simpa only [ZeroMemClass.coe_zero, zero_add] using hNull'' 0
    rw [hq, Pi.smul_apply, smul_eq_mul, show D q = _ from hProjected',
      indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, mul_zero]
  · have hSign : (s : ℝ) * (s : ℝ) = 1 := by
      simp only [s, triangleOrientation, ite_eq_right hd]
      split_ifs <;> norm_num
    filter_upwards [hScaled, hProjected] with q hq hProjected'
    rw [hq, Pi.smul_apply, smul_eq_mul, show D q = _ from hProjected', Int.cast_mul]
    by_cases hx : torusFractionalLift basis q ∈ planarTriangleHull a b c
    · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, mul_one, mul_assoc]
      change (k : ℝ) * ((s : ℝ) * (s : ℝ)) = (k : ℝ)
      rw [hSign, mul_one]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, mul_zero]

/-- A finite halfspace sum on the fundamental lift defines a projected
polyhedral density, also after a pointwise integer operation. -/
theorem exists_torusPolyhedralDensity_integerHalfspaces_eval {ι : Type*}
    (s : Finset ι) (T : ι → IntegerHalfspaces) (φ : ℤ → ℤ) :
    ∃ w : torusPolyhedralDensities basis, ∀ᵐ q ∂latticeArea basis,
      w.val q = (φ ⌊∑ j ∈ s, (T j).eval (torusFractionalLift basis q)⌋ : ℝ) := by
  classical
  let f (q : Torus basis) := ∑ j ∈ s, (T j).eval (torusFractionalLift basis q)
  let lines := s.toList.flatMap fun j => (T j).bounds
  obtain ⟨ts, hSub, hSide, hSum⟩ := exists_fundamentalParallelogram_refinement basis lines
  let t (j : Fin ts.length) := ts.get j
  let S (j : Fin ts.length) := planarTriangleHull (t j).1 (t j).2.1 (t j).2.2
  let I (j : Fin ts.length) := (S j).indicator (1 : Plane → ℝ)
  have hLocal (j : Fin ts.length) := exists_int_ae_eq_integerHalfspaces_sum_on s T (S j)
    (fun i hi l hl => hSide (t j) (List.get_mem ts j) l (List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr hi, hl⟩))
  choose k hk using hLocal
  have hAE := ae_all_iff.mpr hk
  have hAE' := ae_torusFractionalLift_all_lattice_translates basis hAE
  have hSum' := ae_torusFractionalLift_all_lattice_translates basis hSum
  let V (j : Fin ts.length) : torusPolyhedralDensities basis :=
    ⟨(φ (k j) * triangleOrientation (t j).1 (t j).2.1 (t j).2.2) •
      torusTriangleDensity basis (t j).1 (t j).2.1 (t j).2.2,
      (torusPolyhedralDensities basis).zsmul_mem (torusTriangleDensity_mem_polyhedral _ _ _) _⟩
  have hEval : ∀ᵐ q ∂latticeArea basis, ∀ j, (V j).val q = (φ (k j) : ℝ) * I j (torusFractionalLift basis q) :=
    ae_all_iff.mpr fun j => ae_projected_triangle_scaled_orientation _ _ _ _ (hSub (t j) (List.get_mem ts j))
  refine ⟨∑ j, V j, ?_⟩
  have hUnderlying : (∑ j, V j).val = ∑ j, (V j).val :=
    map_sum (torusPolyhedralDensities basis).subtype V Finset.univ
  rw [hUnderlying]
  filter_upwards [hAE', hSum', hEval, Lp.coeFn_finsetSum Finset.univ (fun j => (V j).val)] with q hLocalq hSumq hEvalq hLp
  let x := torusFractionalLift basis q
  have hx : x ∈ parallelepiped basis :=
    ZSpan.fundamentalDomain_subset_parallelepiped basis (torusFractionalLift_mem_fundamentalDomain basis q)
  have hCover := hSumq 0
  simp only [ZeroMemClass.coe_zero, zero_add] at hCover
  rw [indicator_of_mem hx, Pi.one_apply] at hCover
  have hTotal : ∑ j, I j x = 1 := by
    exact (Fin.sum_univ_fun_getElem ts fun v =>
      (planarTriangleHull v.1 v.2.1 v.2.2).indicator (1 : Plane → ℝ) x).trans hCover.symm
  have hLocalx : ∀ j, x ∈ S j → f q = (k j : ℝ) := by
    intro j hj
    have h := hLocalq 0 j
    simp only [ZeroMemClass.coe_zero, zero_add] at h
    exact h hj
  change (∑ j, (V j).val) q = _ at hLp
  rw [hLp, Finset.sum_apply]
  calc
    ∑ j, (V j).val q = ∑ j, (φ (k j) : ℝ) * I j x := Finset.sum_congr rfl fun j _ => hEvalq j
    _ = ∑ j, (φ ⌊f q⌋ : ℝ) * I j x := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : x ∈ S j
      · rw [hLocalx j hj, Int.floor_intCast]
      · simp only [I, indicator_of_notMem hj, mul_zero]
    _ = (φ ⌊f q⌋ : ℝ) := by rw [← Finset.mul_sum, hTotal, mul_one]

/-- An integer operation applied pointwise to a projected polyhedral
density still gives a projected polyhedral density. -/
theorem exists_torusPolyhedralDensity_int_map (u : torusPolyhedralDensities basis) (φ : ℤ → ℤ) :
    ∃ w : torusPolyhedralDensities basis, ∀ᵐ q ∂latticeArea basis, w.val q = (φ ⌊u.val q⌋ : ℝ) := by
  obtain ⟨s, T, hu⟩ := exists_integerHalfspaces_sum_torusPolyhedralDensity u
  obtain ⟨w, hw⟩ := exists_torusPolyhedralDensity_integerHalfspaces_eval (basis := basis) s T φ
  refine ⟨w, ?_⟩
  filter_upwards [hu, hw] with q hU hW
  rw [hU, hW]

/-- If twice an integer-valued torus density is polyhedral, then the density
itself is polyhedral. -/
theorem mem_torusPolyhedralDensities_of_two_smul_mem {u : Lp ℝ 1 (latticeArea basis)}
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (hTwo : (2 : ℝ) • u ∈ torusPolyhedralDensities basis) : u ∈ torusPolyhedralDensities basis := by
  obtain ⟨w, hw⟩ := exists_torusPolyhedralDensity_int_map ⟨(2 : ℝ) • u, hTwo⟩ (fun k => k / 2)
  have hEq : u = w.val := by
    apply Lp.ext
    filter_upwards [hu, hw, Lp.coeFn_smul (2 : ℝ) u] with q hq hW hU
    obtain ⟨k, hk⟩ := hq
    change w.val q = (⌊((2 : ℝ) • u) q⌋ / 2 : ℤ) at hW
    have hCast : (2 : ℝ) * (k : ℝ) = ((2 * k : ℤ) : ℝ) := by norm_num [Int.cast_mul]
    rw [hW, hU, Pi.smul_apply, smul_eq_mul, hk, hCast,
      Int.floor_intCast, Int.mul_ediv_cancel_left k (by decide : (2 : ℤ) ≠ 0)]
  rw [hEq]
  exact w.property

/-- An integer-valued density whose doubled boundary equals that of a
polyhedral density is itself polyhedral. -/
theorem mem_torusPolyhedralDensities_of_double_boundary_eq (u : torusPolyhedralDensities basis)
    {w : Lp ℝ 1 (latticeArea basis)} (hw : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, w q = k)
    (h : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
      2 * areaDensityBoundary ω.val ω.property w) : w ∈ torusPolyhedralDensities basis := by
  obtain ⟨k, hk, _⟩ := exists_integerConstant_of_same_areaDensityBoundary
    (ae_integer_of_mem_torusPolyhedralDensities u.property) (ae_integerDensity_add hw hw)
    (fun ω => by rw [map_add, h, two_mul])
  apply mem_torusPolyhedralDensities_of_two_smul_mem hw
  have he : (2 : ℝ) • w = u.val - Lp.const 1 (latticeArea basis) (k : ℝ) := by
    rw [two_smul, ← hk]
    abel
  rw [he]
  exact sub_mem u.property (torusPolyhedralDensities_const_int k)

end MinMax.FlatTorus
