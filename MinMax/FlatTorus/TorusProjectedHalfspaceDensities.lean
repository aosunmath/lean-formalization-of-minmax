import MinMax.FlatTorus.TorusPolyhedralSaturation

/-! # Polyhedral indicators of bounded planar halfspace intersections -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

variable {basis : LatticeBasis}

private theorem exists_latticeFinset_of_bounded_lift (E : Set Plane) (hE : Bornology.IsBounded E) :
    ∃ s : Finset (lattice basis), ∀ q : Torus basis, ∀ z : lattice basis,
      (z : Plane) + torusFractionalLift basis q ∈ E → z ∈ s := by
  classical
  obtain ⟨R, hR⟩ := (ZSpan.fundamentalDomain_isBounded basis).subset_closedBall 0
  obtain ⟨S, hS⟩ := hE.subset_closedBall 0
  let hFinite := finite_lattice_inter basis (Metric.isBounded_closedBall (x := (0 : Plane)) (r := S + R))
  refine ⟨hFinite.toFinset, fun q z hz => ?_⟩
  let x := torusFractionalLift basis q
  have hx : ‖x‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR (torusFractionalLift_mem_fundamentalDomain basis q)
  have hzx : ‖(z : Plane) + x‖ ≤ S := by simpa only [Metric.mem_closedBall, dist_zero_right] using hS hz
  have hZ := norm_sub_le ((z : Plane) + x) x
  rw [add_sub_cancel_right] at hZ
  apply hFinite.mem_toFinset.mpr
  change (z : Plane) ∈ Metric.closedBall 0 (S + R)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hZ.trans (add_le_add hzx hx)

/-- The image on the torus of a bounded intersection of finitely many strict
affine halfspaces has a polyhedral indicator. -/
theorem exists_polyhedralDensity_indicator_projected_inter_lt
    (lines : List ((Plane →L[ℝ] ℝ) × ℝ)) (hNormal : ∀ l ∈ lines, l.1 ≠ 0)
    (hBound : Bornology.IsBounded {x : Plane | ∀ l ∈ lines, l.1 x < l.2}) :
    ∃ w : torusPolyhedralDensities basis, ∀ᵐ q ∂latticeArea basis,
      w.val q = ((fun x : Plane => (x : Torus basis)) '' {x : Plane | ∀ l ∈ lines, l.1 x < l.2}).indicator
        (1 : Torus basis → ℝ) q := by
  classical
  let E : Set Plane := {x | ∀ l ∈ lines, l.1 x < l.2}
  let π (x : Plane) := (x : Torus basis)
  obtain ⟨s, hs⟩ := exists_latticeFinset_of_bounded_lift E hBound (basis := basis)
  let hit (q : Torus basis) (z : lattice basis) : Prop := (z : Plane) + torusFractionalLift basis q ∈ E
  let coefficient (q : Torus basis) (z : lattice basis) : ℤ := if hit q z then 1 else 0
  let translate (z : lattice basis) : IntegerHalfspaces := ⟨1,
    lines.map fun l => (l.1, l.2 - l.1 (z : Plane)), by
      intro l hl
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
      exact hNormal m hm⟩
  have hAE : ∀ᵐ x ∂(volume : Measure Plane), ∀ l ∈ lines, l.1 x ≠ l.2 := by
    simpa only [List.mem_toFinset] using
      (Filter.eventually_all_finset lines.toFinset).mpr (fun l hl =>
        ae_iff.mpr (by simpa only [not_ne_iff] using
          volume_planar_linearLevel_eq_zero l.1 (hNormal l (List.mem_toFinset.mp hl)) l.2))
  have hAvoid := ae_torusFractionalLift_all_lattice_translates basis hAE
  have hImage (q : Torus basis) : q ∈ π '' E ↔ ∃ z ∈ s, hit q z := by
    constructor
    · rintro ⟨a, ha, haq⟩
      let x := torusFractionalLift basis q
      have hax : π a = π x := haq.trans (coe_torusFractionalLift basis q).symm
      let z : lattice basis := ⟨a - x, QuotientAddGroup.eq_iff_sub_mem.mp hax⟩
      have heq : (z : Plane) + x = a := sub_add_cancel _ _
      have hz : hit q z := by
        change (z : Plane) + x ∈ E
        rwa [heq]
      exact ⟨z, hs q z hz, hz⟩
    · rintro ⟨z, _, hz⟩
      refine ⟨(z : Plane) + torusFractionalLift basis q, hz, ?_⟩
      change (((z : Plane) + torusFractionalLift basis q : Plane) : Torus basis) = q
      have hz0 : ((z : Plane) : Torus basis) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr z.property
      rw [QuotientAddGroup.mk_add, hz0, coe_torusFractionalLift, zero_add]
  let φ (k : ℤ) : ℤ := if 0 < k then 1 else 0
  obtain ⟨w, hw⟩ := exists_torusPolyhedralDensity_integerHalfspaces_eval s translate φ
  refine ⟨w, ?_⟩
  filter_upwards [hw, hAvoid] with q hq hAvoidq
  have hTerm (z : lattice basis) : (translate z).eval (torusFractionalLift basis q) = (coefficient q z : ℝ) := by
    let C := {x : Plane | ∀ l ∈ (translate z).bounds, l.1 x ≤ l.2}
    have hC : torusFractionalLift basis q ∈ C ↔ hit q z := by
      change (∀ l ∈ (translate z).bounds, l.1 (torusFractionalLift basis q) ≤ l.2) ↔
        ∀ l ∈ lines, l.1 ((z : Plane) + torusFractionalLift basis q) < l.2
      simp only [translate, List.forall_mem_map, le_sub_iff_add_le, ← map_add, add_comm (torusFractionalLift basis q)]
      constructor
      · exact fun h l hl => lt_of_le_of_ne (h l hl) (hAvoidq z l hl)
      · exact fun h l hl => (h l hl).le
    change ((1 : ℤ) : ℝ) * C.indicator (1 : Plane → ℝ) (torusFractionalLift basis q) = _
    by_cases h : hit q z
    · simp [coefficient, h, indicator_of_mem (hC.mpr h)]
    · simp [coefficient, h, indicator_of_notMem (hC.not.mpr h)]
  have hSum : ∑ z ∈ s, (translate z).eval (torusFractionalLift basis q) =
      ((∑ z ∈ s, coefficient q z : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun z _ => hTerm z
  rw [hq, hSum, Int.floor_intCast]
  change (φ (∑ z ∈ s, coefficient q z) : ℝ) = (π '' E).indicator (1 : Torus basis → ℝ) q
  by_cases hMem : q ∈ π '' E
  · obtain ⟨z, hz, h⟩ := (hImage q).mp hMem
    have hPos : 0 < ∑ z ∈ s, coefficient q z := by
      apply Finset.sum_pos' (fun z _ => by unfold coefficient; split <;> omega)
      exact ⟨z, hz, by simp [coefficient, h]⟩
    simp [φ, hPos, indicator_of_mem hMem]
  · have hZero : ∑ z ∈ s, coefficient q z = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have h : ¬ hit q z := fun h => hMem ((hImage q).mpr ⟨z, hz, h⟩)
      simp [coefficient, h]
    simp [φ, hZero, indicator_of_notMem hMem]

end MinMax.FlatTorus
