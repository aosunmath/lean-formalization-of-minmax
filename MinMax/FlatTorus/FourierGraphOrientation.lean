import MinMax.FlatTorus.FourierTangentFlow
import MinMax.FlatTorus.FourierGraphMeasure
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Orientation of a regular Fourier boundary graph

The sign of the transverse derivative determines the two sides of a
regular graph. Combining that sign with the determinant of the lattice
chart gives the boundary orientation in the flat tangent coordinates.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set SignType
open scoped InnerProductSpace Topology

private theorem sides_eq_transverse_sign {F : ℝ → ℝ} {b r : ℝ} (hD : HasDerivAt F b 0)
    (hb : b ≠ 0) (h0 : F 0 = 0) (hr : 0 < r) {above below : Bool}
    (hSides : ∀ u ∈ Icc (-r) r,
      F u < 0 ↔ (0 < u ∧ above = true) ∨ (u < 0 ∧ below = true)) :
    (above = true ↔ b < 0) ∧ (below = true ↔ 0 < b) := by
  have hNear : ∀ᶠ u in 𝓝 (0 : ℝ), (0 < u → (F u < 0 ↔ b < 0)) ∧
      (u < 0 → (F u < 0 ↔ 0 < b)) := by
    rcases hb.lt_or_gt with h | h
    · have hv := eventually_nhdsWithin_sign_eq_of_deriv_neg (hD.deriv.symm ▸ h) h0
      filter_upwards [hv] with u hu
      constructor
      · intro hU
        rw [← sign_eq_neg_one_iff, hu, sign_eq_neg_one_iff]
        exact iff_of_true (by linarith) h
      · intro hU
        rw [← sign_eq_neg_one_iff, hu, sign_eq_neg_one_iff]
        exact iff_of_false (by linarith) (not_lt.mpr h.le)
    · have hv := eventually_nhdsWithin_sign_eq_of_deriv_pos (hD.deriv.symm ▸ h) h0
      filter_upwards [hv] with u hu
      constructor
      · intro hU
        rw [← sign_eq_neg_one_iff, hu, sign_eq_neg_one_iff]
        exact iff_of_false (by linarith) (not_lt.mpr h.le)
      · intro hU
        rw [← sign_eq_neg_one_iff, hu, sign_eq_neg_one_iff]
        exact iff_of_true (by linarith) h
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let t := min ε r / 2
  have ht : 0 < t := half_pos (lt_min hε hr)
  have htε : t < ε := (half_lt_self (lt_min hε hr)).trans_le (min_le_left _ _)
  have htr : t < r := (half_lt_self (lt_min hε hr)).trans_le (min_le_right _ _)
  have hMem : t ∈ Icc (-r) r := ⟨by linarith, htr.le⟩
  have hNegMem : -t ∈ Icc (-r) r := ⟨neg_le_neg htr.le, by linarith⟩
  have hPos := (hBall (show t ∈ Metric.ball 0 ε by simpa [abs_of_pos ht] using htε)).1 ht
  have hNeg := (hBall (show -t ∈ Metric.ball 0 ε by simpa [abs_of_pos ht] using htε)).2 (neg_lt_zero.mpr ht)
  constructor
  · have h := hSides t hMem
    simp only [ht, ht.not_gt, true_and, false_and, or_false] at h
    exact h.symm.trans hPos
  · have h := hSides (-t) hNegMem
    simp only [neg_pos, ht.not_gt, neg_lt_zero.mpr ht, false_and, true_and, false_or] at h
    exact h.symm.trans hNeg

private theorem clockwiseQuarterTurn_eq_det_ratio_smul {g w V : Plane} {d : ℝ}
    (hd : d ≠ 0) (hdet : w 0 * V 1 - w 1 * V 0 = d)
    (hTan : ⟪g, w⟫_ℝ = 0) :
    clockwiseQuarterTurn g = (⟪g, V⟫_ℝ / d) • w := by
  have h : g 0 * w 0 + g 1 * w 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using hTan
  have hInner : ⟪g, V⟫_ℝ = g 0 * V 0 + g 1 * V 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  ext i
  rw [PiLp.smul_apply, hInner, smul_eq_mul]
  fin_cases i
  · change g 1 = (g 0 * V 0 + g 1 * V 1) / d * w 0
    rw [div_mul_eq_mul_div, eq_div_iff hd, ← hdet]
    linear_combination - V 0 * h
  · change -g 0 = (g 0 * V 0 + g 1 * V 1) / d * w 1
    rw [div_mul_eq_mul_div, eq_div_iff hd, ← hdet]
    linear_combination - V 1 * h

variable {basis : LatticeBasis} {P : LatticePolygon basis}

/-- The signed sublevel graph orientation is the negative clockwise unit
rotation of the plane gradient, independently of how the plane function is
defined away from the chart. -/
theorem LatticeGraphPatch.smul_velocity_eq_speed_smul_negativeNormalizedRotation
    (p : LatticeGraphPatch basis) {F : Plane → ℝ} {g : Plane} {a : ℝ}
    (ha : a ∈ Ioo p.left p.right) (hDer : HasFDerivAt F (innerSL ℝ g) (p.lift a)) (hg : g ≠ 0)
    (hZero : ∀ t ∈ Icc p.left p.right, F (p.lift t) = 0) {above below : Bool}
    (hm : p.multiplicity = latticeGraphBoundaryMultiplicity basis p.swapAxes above below)
    (hSides : ∀ t ∈ Icc (-p.radius) p.radius,
      F (p.lift a + t • latticePlaneLift basis p.swapAxes (0, 1)) < 0 ↔
        (0 < t ∧ above = true) ∨ (t < 0 ∧ below = true)) :
    let w := latticeGraphVelocity basis p.swapAxes p.graph a
    (p.multiplicity = 1 ∨ p.multiplicity = -1) ∧
      (p.multiplicity : ℝ) • w = ‖w‖ • (-((‖g‖)⁻¹ • clockwiseQuarterTurn g)) := by
  let L := latticePlaneLift basis p.swapAxes
  let U : Plane := L (1, 0)
  let V : Plane := L (0, 1)
  let w := latticeGraphVelocity basis p.swapAxes p.graph a
  let d := orientedLatticeArea basis p.swapAxes
  let b := ⟪g, V⟫_ℝ
  have hVel : w = U + deriv p.graph a • V := by
    change L (1, deriv p.graph a) = L (1, 0) + deriv p.graph a • L (0, 1)
    rw [← map_smul, ← map_add]
    congr 1
    simp
  have hDet : w 0 * V 1 - w 1 * V 0 = d := by
    rw [hVel]
    cases hsw : p.swapAxes <;>
      simp [U, V, L, d, hsw, orientedLatticeArea, latticePlaneLift, signedLatticeArea,
        PiLp.add_apply, PiLp.smul_apply] <;> ring
  have hd : d ≠ 0 := by
    cases hsw : p.swapAxes <;> simp [d, hsw, orientedLatticeArea, signedLatticeArea_ne_zero]
  have hTan : ⟪g, w⟫_ℝ = 0 := by
    have h := hDer.comp_hasDerivAt a (p.hasDerivAt_lift (Ioo_subset_Icc_self ha))
    have hEq : (fun t : ℝ => F (p.lift t)) =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
      exact hZero t (Ioo_subset_Icc_self ht)
    have hc := (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hEq
    exact h.deriv.symm.trans hc.deriv
  have hJ := clockwiseQuarterTurn_eq_det_ratio_smul hd hDet hTan
  have hb : b ≠ 0 := by
    intro h
    change clockwiseQuarterTurn g = (b / d) • w at hJ
    rw [h, zero_div, zero_smul] at hJ
    apply hg
    have hn := congrArg norm hJ
    rw [LatticePolygon.norm_clockwiseQuarterTurn, norm_zero, norm_eq_zero] at hn
    exact hn
  have hAd : HasDerivAt (fun t : ℝ => F (p.lift a + t • V)) b 0 := by
    have hLine : HasDerivAt (fun t : ℝ => p.lift a + t • V) V 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const V |>.const_add (p.lift a)
    have hDer' : HasFDerivAt F (innerSL ℝ g) (p.lift a + (0 : ℝ) • V) := by
      simpa only [zero_smul, add_zero] using hDer
    exact hDer'.comp_hasDerivAt (0 : ℝ) hLine
  have hAt : F (p.lift a + (0 : ℝ) • V) = 0 := by
    simpa only [zero_smul, add_zero] using hZero a (Ioo_subset_Icc_self ha)
  have hSide := sides_eq_transverse_sign hAd hb hAt p.radius_pos hSides
  let k := -(‖g‖)⁻¹ * (b / d)
  have hk : -((‖g‖)⁻¹ • clockwiseQuarterTurn g) = k • w := by
    rw [hJ, ← neg_smul, smul_smul]
  have hgPos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hMult : p.multiplicity = (if 0 < d then 1 else -1) * ((above.toNat : ℤ) - below.toNat) := hm
  have hkCases : (0 < k ∧ p.multiplicity = 1) ∨ (k < 0 ∧ p.multiplicity = -1) := by
    have hInv : 0 < ‖g‖⁻¹ := inv_pos.mpr hgPos
    rcases hb.lt_or_gt with h | h <;> rcases hd.lt_or_gt with hd' | hd'
    · refine Or.inr ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hInv) (div_pos_of_neg_of_neg h hd'), ?_⟩
      rw [hMult]
      simp [hd'.not_gt, hSide.1.mpr h,
        show below = false from Bool.eq_false_iff.mpr (fun hb => h.not_gt (hSide.2.mp hb))]
    · refine Or.inl ⟨mul_pos_of_neg_of_neg (neg_neg_of_pos hInv) (div_neg_of_neg_of_pos h hd'), ?_⟩
      rw [hMult]
      simp [hd', hSide.1.mpr h,
        show below = false from Bool.eq_false_iff.mpr (fun hb => h.not_gt (hSide.2.mp hb))]
    · refine Or.inl ⟨mul_pos_of_neg_of_neg (neg_neg_of_pos hInv) (div_neg_of_pos_of_neg h hd'), ?_⟩
      rw [hMult]
      simp [hd'.not_gt, hSide.2.mpr h,
        show above = false from Bool.eq_false_iff.mpr (fun ha => h.not_gt (hSide.1.mp ha))]
    · refine Or.inr ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hInv) (div_pos h hd'), ?_⟩
      rw [hMult]
      simp [hd', hSide.2.mpr h,
        show above = false from Bool.eq_false_iff.mpr (fun ha => h.not_gt (hSide.1.mp ha))]
  have hNorm : |k| * ‖w‖ = 1 := by
    rw [← Real.norm_eq_abs, ← norm_smul, ← hk, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hgPos), LatticePolygon.norm_clockwiseQuarterTurn, inv_mul_cancel₀ hgPos.ne']
  have hCoeff : ‖w‖ * k = (p.multiplicity : ℝ) := by
    rcases hkCases with ⟨h, hm'⟩ | ⟨h, hm'⟩
    · simpa [hm', abs_of_pos h, mul_comm] using hNorm
    · rw [abs_of_neg h] at hNorm
      rw [hm', Int.cast_neg, Int.cast_one]
      linarith only [hNorm, mul_comm ‖w‖ k]
  exact ⟨hkCases.imp And.right And.right, by rw [hk, smul_smul, hCoeff]⟩

/-- On the interior of a regular zero graph, the signed graph velocity
is the counterclockwise unit tangent times the graph speed. -/
theorem LatticeGraphPatch.smul_velocity_eq_speed_smul_boundaryTangent
    (p : LatticeGraphPatch basis) (f : P.continuousRealFourierSpace)
    (hReg : IsRegularFourierLevel f 0) {above below : Bool}
    (hm : p.multiplicity = latticeGraphBoundaryMultiplicity basis p.swapAxes above below)
    (hSides : ∀ z ∈ Icc (p.left, -p.radius) (p.right, p.radius),
      let Q := latticeGraphChart basis p.swapAxes p.graph
      (f.val (Q z) = 0 ↔ z.2 = 0) ∧
      (f.val (Q z) < 0 ↔ (0 < z.2 ∧ above = true) ∨ (z.2 < 0 ∧ below = true)))
    {a : ℝ} (ha : a ∈ Ioo p.left p.right) :
    let w := latticeGraphVelocity basis p.swapAxes p.graph a
    (p.multiplicity = 1 ∨ p.multiplicity = -1) ∧
      (p.multiplicity : ℝ) • w = ‖w‖ • (-fourierTangentField f 0 (p.curve a)) := by
  let L := latticePlaneLift basis p.swapAxes
  let V : Plane := L (0, 1)
  let F : Plane → ℝ := fun x => f.val (x : Torus basis)
  let g := fourierGradient f (p.curve a)
  have hZero (t : ℝ) (ht : t ∈ Icc p.left p.right) : f.val (p.curve t) = 0 :=
    ((hSides (t, 0) ⟨⟨ht.1, neg_nonpos.mpr p.radius_pos.le⟩, ⟨ht.2, p.radius_pos.le⟩⟩).1).mpr rfl
  have hDer : HasFDerivAt F (innerSL ℝ g) (p.lift a) := by
    have h := hasFDerivAt_testDerivative (P.contDiff_continuousRealFourierSpace f) (p.lift a)
    rw [p.coe_lift] at h
    have he : testDerivative f.val (p.curve a) = innerSL ℝ g := by
      ext v
      exact testDerivative_eq_inner_fourierGradient f (p.curve a) v
    rw [he] at h
    exact h
  have hg : g ≠ 0 := by
    intro h
    apply hReg (p.curve a) (hZero a (Ioo_subset_Icc_self ha))
    ext v
    rw [testDerivative_eq_inner_fourierGradient]
    change ⟪g, v⟫_ℝ = 0
    rw [h, inner_zero_left]
  have hSides' (t : ℝ) (ht : t ∈ Icc (-p.radius) p.radius) :
      F (p.lift a + t • V) < 0 ↔ (0 < t ∧ above = true) ∨ (t < 0 ∧ below = true) := by
    have hCoord : p.lift a + t • V = L (a, t + p.graph a) := by
      change L (a, p.graph a) + t • L (0, 1) = L (a, t + p.graph a)
      rw [← map_smul, ← map_add]
      congr 1
      simp [add_comm]
    rw [hCoord]
    exact (hSides (a, t) ⟨⟨ha.1.le, ht.1⟩, ⟨ha.2.le, ht.2⟩⟩).2
  have h := p.smul_velocity_eq_speed_smul_negativeNormalizedRotation ha hDer hg
    (fun t ht => by change f.val (p.lift t : Torus basis) = 0; rw [p.coe_lift]; exact hZero t ht) hm hSides'
  rw [fourierTangentField_eq_normalized_rotation_of_level f (hZero a (Ioo_subset_Icc_self ha))]
  exact h

end MinMax.FlatTorus
