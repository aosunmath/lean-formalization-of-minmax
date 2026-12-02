import MinMax.FlatTorus.AffinePolyhedralDensities
import MinMax.FlatTorus.AffineTorusMassIsometries
import MinMax.FlatTorus.TorusFlatAreaIntegerCoarea
import MinMax.FlatTorus.TorusPolyhedralMass

/-! # Polyhedral approximation preserving finite affine symmetry -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

omit [Fintype G] in
/-- Transporting an indicator commutes with taking an integer superlevel. -/
theorem transportIndicatorFilling_areaThreshold (g : G) (u : Lp ℝ 1 (latticeArea basis)) (k : ℤ) :
    A.transportIndicatorFilling g (torusAreaThresholdFilling u k) =
      torusAreaThresholdFilling (A.transportDensity g 1 u) k := by
  apply Subtype.ext
  apply Lp.ext
  let v := (torusAreaThresholdFilling u k).val
  let h := (A.measurePreserving_flatArea_torusMulAction g⁻¹).quasiMeasurePreserving
  filter_upwards [A.ae_transportDensity g 1 v, h.ae (coeFn_torusAreaThresholdFilling u k),
    coeFn_torusAreaThresholdFilling (A.transportDensity g 1 u) k, A.ae_transportDensity g 1 u]
    with q hv hq hR hU
  change A.transportDensity g 1 v q = (torusAreaThresholdFilling (A.transportDensity g 1 u) k).val q
  rw [hv, one_mul, hR, hU, one_mul]
  exact hq

omit [Group G] [Fintype G] in
/-- Integer superlevels of a polyhedral density are polyhedral. -/
theorem areaThreshold_mem_polyhedral (w : torusPolyhedralDensities basis) (k : ℤ) :
    (torusAreaThresholdFilling w.val k).val ∈ torusPolyhedralDensities basis := by
  obtain ⟨v, hv⟩ := exists_torusPolyhedralDensity_int_map w (fun n => if k < n then 1 else 0)
  have he : (torusAreaThresholdFilling w.val k).val = v.val := by
    apply Lp.ext
    filter_upwards [hv, coeFn_torusAreaThresholdFilling w.val k,
      ae_integer_of_mem_torusPolyhedralDensities w.property] with q hV hW hq
    obtain ⟨j, hj⟩ := hq
    rw [hV, hW, hj, Int.floor_intCast, thresholdIndicator]
    by_cases h : k < j
    · rw [ite_eq_left h, ite_eq_left (by exact_mod_cast h), Int.cast_one]
    · rw [ite_eq_right h, ite_eq_right (by exact_mod_cast h), Int.cast_zero]
  rw [he]
  exact v.property

/-- An affine-invariant indicator has arbitrarily close affine-invariant
polyhedral indicator approximations with no perimeter excess. -/
theorem exists_invariantPolyhedralIndicator_approximation (f : IndicatorFilling (latticeArea basis))
    (hInv : ∀ g : G, A.transportIndicatorFilling g f = f) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : IndicatorFilling (latticeArea basis), v.val ∈ torusPolyhedralDensities basis ∧
      (∀ g : G, A.transportIndicatorFilling g v = v) ∧
      ‖f.val - v.val‖ < ε ∧ torusAreaDensityPerimeter v.val ≤ torusAreaDensityPerimeter f.val := by
  classical
  let N := Fintype.card G
  have hN : 0 < N := Fintype.card_pos
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hApprox : ∃ u : torusPolyhedralDensities basis, ‖f.val - densityParity u.val‖ < ε / N ∧
      torusAreaDensityPerimeter (densityParity u.val) ≤ torusAreaDensityPerimeter f.val := by
    have hR : 0 < ε / (N : ℝ) := div_pos hε hNR
    by_cases hFin : torusAreaDensityPerimeter f.val = ∞
    · obtain ⟨g, hg, hNear⟩ := exists_finitePerimeter_indicator_norm_sub_lt f (half_pos hR)
      obtain ⟨u, hu, _⟩ := exists_torusPolyhedralIndicator_approximation g hg (half_pos hR)
      refine ⟨u, ?_, hFin ▸ le_top⟩
      rw [show f.val - densityParity u.val = (f.val - g.val) + (g.val - densityParity u.val) by abel]
      rw [norm_sub_rev] at hNear
      exact (norm_add_le _ _).trans_lt (by linarith)
    · exact exists_torusPolyhedralIndicator_approximation f hFin hR
  obtain ⟨u, hClose, hPer⟩ := hApprox
  let v := densityParityFilling u.val (ae_integer_of_mem_torusPolyhedralDensities u.property)
  let V (g : G) := A.transportIndicatorFilling g v
  let w : torusPolyhedralDensities basis := ⟨∑ g, (V g).val, AddSubgroup.sum_mem _
    fun g _ => A.transportDensity_one_mem_polyhedral g (densityParity_mem_torusPolyhedralDensities u)⟩
  let T (g : G) : Lp ℝ 1 (latticeArea basis) →ₗᵢ[ℝ] Lp ℝ 1 (latticeArea basis) :=
    Lp.compMeasurePreservingₗᵢ ℝ (A.smulHomeomorph g⁻¹) (A.measurePreserving_flatArea_torusMulAction g⁻¹)
  have hT (g : G) (z : Lp ℝ 1 (latticeArea basis)) : T g z = A.transportDensity g 1 z := by
    rw [transportDensity, one_smul]
    rfl
  have hWInv (g : G) : A.transportDensity g 1 w.val = w.val := by
    change A.transportDensity g 1 (∑ h, (V h).val) = ∑ h, (V h).val
    rw [← hT, map_sum]
    calc
      ∑ h, T g (V h).val = ∑ h, (V (g * h)).val := by
        apply Finset.sum_congr rfl
        intro h _
        rw [hT, ← A.transportIndicatorFilling_val, ← A.transportIndicatorFilling_mul]
      _ = ∑ h, (V h).val := Equiv.sum_comp (Equiv.mulLeft g) (fun h => (V h).val)
  have hWP : torusAreaDensityPerimeter w.val ≤ (N : ℝ≥0∞) * torusAreaDensityPerimeter f.val := by
    change torusAreaDensityPerimeter (∑ g, (V g).val) ≤ _
    calc
      _ ≤ ∑ g, torusAreaDensityPerimeter (V g).val := torusAreaDensityPerimeter_finset_sum_le _ _
      _ = (N : ℝ≥0∞) * torusAreaDensityPerimeter v.val := by
        simp only [V, A.torusAreaDensityPerimeter_transportIndicatorFilling, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, N]
      _ ≤ _ := mul_le_mul_of_nonneg_left hPer bot_le
  have hWClose : ‖(N : ℝ) • f.val - w.val‖ < ε := by
    have he : (N : ℝ) • f.val = ∑ _ : G, f.val := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (R := ℝ)]
    rw [he, show w.val = ∑ g, (V g).val from rfl, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ?_
    have hNorm (g : G) : ‖f.val - (V g).val‖ = ‖f.val - v.val‖ := by
      have hF : T g f.val = f.val := (hT g _).trans (congrArg Subtype.val (hInv g))
      have hV : T g v.val = (V g).val := hT g _
      calc
        _ = ‖T g f.val - T g v.val‖ := congrArg norm (congrArg₂ (· - ·) hF.symm hV.symm)
        _ = _ := by rw [← map_sub, LinearIsometry.norm_map]
    simp only [hNorm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_lt_mul_of_pos_left hClose hNR).trans_eq (mul_div_cancel₀ ε hNR.ne')
  let s : Finset ℤ := (Finset.range N).map ⟨Int.ofNat, Int.ofNat_injective⟩
  have hs : s.Nonempty := ⟨0, Finset.mem_map.mpr ⟨0, Finset.mem_range.mpr hN, rfl⟩⟩
  have hWInt := ae_integer_of_mem_torusPolyhedralDensities w.property
  have hWFin : torusAreaDensityPerimeter w.val ≠ ∞ := by
    let U := torusPolyhedralBoundary basis w
    rw [torusAreaDensityPerimeter_eq_variation_univ w.val U.val (torusPolyhedralBoundary_apply w)]
    exact measure_ne_top _ _
  have hSum : ∑ k ∈ s, torusAreaDensityPerimeter (torusAreaThresholdFilling w.val k).val ≤
      ∑ _ ∈ s, torusAreaDensityPerimeter f.val := by
    rw [Finset.sum_const, show s.card = N by simp [s], nsmul_eq_mul]
    exact (ENNReal.sum_le_tsum s).trans ((tsum_torusAreaThresholdFilling_perimeter_le w.val hWInt hWFin).trans hWP)
  obtain ⟨k, hk, hKPer⟩ := ENNReal.exists_le_of_sum_le hs hSum
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
  let v' := torusAreaThresholdFilling w.val (j : ℤ)
  refine ⟨v', areaThreshold_mem_polyhedral _ _, fun g => ?_, ?_, hKPer⟩
  · rw [show v' = torusAreaThresholdFilling w.val (j : ℤ) from rfl,
      A.transportIndicatorFilling_areaThreshold, hWInv]
  · exact (norm_sub_torusAreaThresholdFilling_le f w.val hWInt N j (Int.natCast_nonneg j)
      (by exact_mod_cast Finset.mem_range.mp hj)).trans_lt hWClose

end MinMax.FlatTorus.AffineTorusAction
