import MinMax.FlatTorus.PlanarRankedLoopFamilies

/-!
# Splitting a planar loop at an interior self-intersection

A one-period extension lets both complementary arcs be written with
increasing affine parameters. Their boundary actions add and the
Lipschitz bounds split in proportion to the parameter lengths.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology unitInterval
open scoped ENNReal Interval NNReal

private theorem lipschitzWith_translatedPathTwoPeriods {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) (z : Plane) (hc : F 1 = F 0 + z) :
    LipschitzWith K (fun t : ℝ => if t ≤ 1 then pathExtension F t else pathExtension F (t - 1) + z) := by
  let f := pathExtension F
  let g (t : ℝ) := if t ≤ 1 then f t else f (t - 1) + z
  have hf : LipschitzWith K f := lipschitzWith_pathExtension hF
  have hJoin : f 1 = f 0 + z := by rw [show f 1 = F 1 from pathExtension_one F,
    show f 0 = F 0 from pathExtension_zero F, hc]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (g x) (g y) ≤ (K : ℝ) * dist x y
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm (g x) (g y), dist_comm x y]
    exact this y x (le_of_not_ge hxy)
  by_cases hy : y ≤ 1
  · simpa only [g, ite_eq_left hy, ite_eq_left (hxy.trans hy)] using hf.dist_le_mul x y
  by_cases hx : x ≤ 1
  · dsimp only [g]
    rw [ite_eq_left hx, ite_eq_right hy]
    calc
      _ ≤ dist (f x) (f 1) + dist (f 1) (f (y - 1) + z) := dist_triangle _ _ _
      _ = dist (f x) (f 1) + dist (f 0) (f (y - 1)) := by rw [hJoin, dist_add_right]
      _ ≤ (K : ℝ) * dist x 1 + (K : ℝ) * dist 0 (y - 1) :=
        add_le_add (hf.dist_le_mul x 1) (hf.dist_le_mul 0 (y - 1))
      _ = _ := by
        simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx),
          abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mpr (le_of_not_ge hy))),
          abs_of_nonpos (sub_nonpos.mpr hxy)]
        ring
  · simpa only [g, ite_eq_right hx, ite_eq_right hy, dist_add_right, dist_sub_right] using hf.dist_le_mul (x - 1) (y - 1)

private theorem integral_planarForm_eq_of_eqOn_Icc {f g : ℝ → Plane} {a b : ℝ}
    (hab : a ≤ b) (he : EqOn f g (Icc a b)) (ω : Plane → Plane →L[ℝ] ℝ) :
    (∫ t in a..b, ω (f t) (deriv f t)) = ∫ t in a..b, ω (g t) (deriv g t) := by
  simp only [intervalIntegral.integral_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hEq : f =ᶠ[𝓝 t] g := by
    filter_upwards [isOpen_Ioo.eventually_mem ht] with u hu
    exact he (Ioo_subset_Icc_self hu)
  rw [hEq.eq_of_nhds, hEq.deriv_eq]

/-- Affine reparametrization gives the oriented velocity integral on the rescaled interval. -/
theorem planePathOneFormEval_affine_signed {f : ℝ → Plane} {a b : ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {G : C(I, Plane)}
    (hG : ∀ t : I, G t = f ((b - a) * t.val + a)) (ω : Plane → Plane →L[ℝ] ℝ) :
    planePathOneFormEval G ω = ∫ t in a..b, ω (f t) (deriv f t) := by
  let c := b - a
  let g (t : ℝ) := f (c * t + a)
  have hScale : LipschitzWith (|c|).toNNReal (fun t : ℝ => c * t + a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
      Real.coe_toNNReal _ (abs_nonneg c)]
  have hg : LipschitzWith (K * (|c|).toNNReal) g := hf.comp hScale
  have hGLip : LipschitzWith (K * (|c|).toNNReal) G := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [hG p, hG q]
    exact hg.dist_le_mul p.val q.val
  rw [planePathOneFormEval_eq_integral_deriv_of_restrict hGLip (g := g) hG]
  have hd (t : ℝ) : deriv g t = c • deriv f (c * t + a) := by
    have hMul := deriv_comp_mul_left c (fun u : ℝ => f (u + a)) t
    exact hMul.trans (by rw [deriv_comp_add_const])
  simp_rw [hd, map_smul]
  change (∫ t in (0 : ℝ)..1, c • ω (f (c * t + a)) (deriv f (c * t + a))) = _
  rw [intervalIntegral.integral_smul]
  simpa only [mul_zero, zero_add, mul_one, c, sub_add_cancel] using
    intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) (fun t => ω (f t) (deriv f t)) c a

private theorem planePathOneFormEval_affine {f : ℝ → Plane} {a b : ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (_hab : a ≤ b) {G : C(I, Plane)}
    (hG : ∀ t : I, G t = f ((b - a) * t.val + a)) (ω : Plane → Plane →L[ℝ] ℝ) :
    planePathOneFormEval G ω = ∫ t in a..b, ω (f t) (deriv f t) :=
  planePathOneFormEval_affine_signed hf hG ω

set_option maxHeartbeats 850000 in
/-- Splitting at an intersection modulo an additive subgroup gives two
paths with subgroup-valued endpoint displacements and unchanged total
action on forms periodic under the original displacement. -/
theorem exists_split_planarPath_of_periods {F : C(I, Plane)} {K : ℝ≥0} (hK : 0 < K) (hF : LipschitzWith K F)
    (D : AddSubgroup Plane) (hz : F 1 - F 0 ∈ D) {a b : I}
    (hb : b.val < 1) (hab : a < b) (he : F b - F a ∈ D) :
    let z := F 1 - F 0
    let S := range F ∪ ((fun p : Plane => p + z) '' range F)
    ∃ (G H : C(I, Plane)) (K₁ K₂ : ℝ≥0), 0 < K₁ ∧ 0 < K₂ ∧ K₁ + K₂ = K ∧
      LipschitzWith K₁ G ∧ LipschitzWith K₂ H ∧ G 1 - G 0 ∈ D ∧ H 1 - H 0 ∈ D ∧
      range G ⊆ S ∧ range H ⊆ S ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, Continuous ω → (∃ A, ∀ p, ‖ω p‖ ≤ A) →
        (∀ p, ω (p + z) = ω p) →
        planePathOneFormEval G ω + planePathOneFormEval H ω = planePathOneFormEval F ω := by
  let z := F 1 - F 0
  let f := pathExtension F
  let P (t : ℝ) := if t ≤ 1 then f t else f (t - 1) + z
  have hz' : F 1 = F 0 + z := by dsimp [z]; abel
  have hP : LipschitzWith K P := lipschitzWith_translatedPathTwoPeriods hF z hz'
  have hPL : EqOn P f (Icc 0 1) := fun _ ht => ite_eq_left ht.2
  have hJoin : f 1 = f 0 + z := by rw [show f 1 = F 1 from pathExtension_one F,
    show f 0 = F 0 from pathExtension_zero F, hz']
  have hPR : EqOn P (fun t : ℝ => f (t - 1) + z) (Ici 1) := by
    intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with heq | hlt
    · subst t
      simpa [P] using hJoin
    · exact ite_eq_right hlt.not_ge
  have hab' : a.val < b.val := hab
  have ha1 : a.val < 1 := hab'.trans hb
  have hba1 : b.val < a.val + 1 := hb.trans_le (le_add_of_nonneg_left a.property.1)
  let c₁ := b.val - a.val
  let c₂ := a.val + 1 - b.val
  have hc₁ : 0 < c₁ := sub_pos.mpr hab'
  have hc₂ : 0 < c₂ := sub_pos.mpr hba1
  let g (t : I) := P (c₁ * t.val + a.val)
  let h (t : I) := P (c₂ * t.val + b.val)
  have hL (c d : ℝ) (hc : 0 ≤ c) : LipschitzWith (K * c.toNNReal) (fun t : I => P (c * t.val + d)) := by
    have hl : LipschitzWith c.toNNReal (fun t : I => c * t.val + d) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
        abs_of_nonneg hc, Real.coe_toNNReal _ hc]
    exact hP.comp hl
  let G : C(I, Plane) := ⟨g, (hL c₁ a.val hc₁.le).continuous⟩
  let H : C(I, Plane) := ⟨h, (hL c₂ b.val hc₂.le).continuous⟩
  have hPab (t : I) : P t.val = F t := by
    rw [hPL t.property, show f t.val = F t from congrArg F (projIcc_of_mem zero_le_one t.property)]
  have hPa : P (a.val + 1) = F a + z := by
    rw [hPR (show a.val + 1 ∈ Ici (1 : ℝ) by exact le_add_of_nonneg_left a.property.1)]
    change f (a.val + 1 - 1) + z = F a + z
    rw [add_sub_cancel_right]
    exact congrArg (fun t => F t + z) (projIcc_of_mem zero_le_one a.property)
  have hGc : G 1 - G 0 ∈ D := by
    change P (c₁ * 1 + a.val) - P (c₁ * 0 + a.val) ∈ D
    rw [mul_zero, zero_add, mul_one, show c₁ + a.val = b.val by dsimp [c₁]; ring, hPab a, hPab b]
    exact he
  have hHc : H 1 - H 0 ∈ D := by
    change P (c₂ * 1 + b.val) - P (c₂ * 0 + b.val) ∈ D
    rw [mul_zero, zero_add, mul_one, show c₂ + b.val = a.val + 1 by dsimp [c₂]; ring, hPab b, hPa]
    rw [show F a + z - F b = z - (F b - F a) by abel]
    exact D.sub_mem hz he
  have hImage (t : ℝ) : P t ∈ range F ∪ ((fun p : Plane => p + z) '' range F) := by
    by_cases ht : t ≤ 1
    · exact Or.inl ⟨projIcc 0 1 zero_le_one t, (ite_eq_left ht).symm⟩
    · exact Or.inr ⟨f (t - 1), mem_range_self _, (ite_eq_right ht).symm⟩
  have hSum : K * c₁.toNNReal + K * c₂.toNNReal = K := by
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hc₁.le, Real.coe_toNNReal _ hc₂.le]
    dsimp [c₁, c₂]
    ring
  refine ⟨G, H, K * c₁.toNNReal, K * c₂.toNNReal, mul_pos hK (Real.toNNReal_pos.mpr hc₁),
    mul_pos hK (Real.toNNReal_pos.mpr hc₂), hSum, hL c₁ a.val hc₁.le, hL c₂ b.val hc₂.le, hGc, hHc,
    range_subset_iff.mpr (fun _ => hImage _), range_subset_iff.mpr (fun _ => hImage _), ?_⟩
  rintro ω hω ⟨M, hM⟩ hPeriod
  have hInt {l : ℝ → Plane} {C : ℝ≥0} (hl : LipschitzWith C l) (x y : ℝ) :
      IntervalIntegrable (fun t => ω (l t) (deriv l t)) volume x y :=
    intervalIntegrable_form_velocity hl.continuous hω hM (intervalIntegrable_deriv_of_lipschitz hl x y)
  rw [planePathOneFormEval_affine hP hab'.le (G := G) (fun _ => rfl),
    planePathOneFormEval_affine hP hba1.le (G := H) (fun _ => rfl),
    intervalIntegral.integral_add_adjacent_intervals (hInt hP a.val b.val) (hInt hP b.val (a.val + 1)),
    ← intervalIntegral.integral_add_adjacent_intervals (hInt hP a.val 1) (hInt hP 1 (a.val + 1)),
    integral_planarForm_eq_of_eqOn_Icc ha1.le (hPL.mono (Icc_subset_Icc a.property.1 le_rfl)),
    integral_planarForm_eq_of_eqOn_Icc (le_add_of_nonneg_left a.property.1) (hPR.mono Icc_subset_Ici_self)]
  have hShift : (∫ t in (1 : ℝ)..(a.val + 1), ω (f (t - 1) + z)
      (deriv (fun u : ℝ => f (u - 1) + z) t)) =
      ∫ t in (0 : ℝ)..a.val, ω (f t) (deriv f t) := by
    have hp (p : Plane) : ω (p + z) = ω p := hPeriod p
    simp only [hp, deriv_add_const, sub_eq_add_neg, deriv_comp_add_const]
    simpa [add_assoc] using intervalIntegral.integral_comp_add_right
      (a := 1) (b := a.val + 1) (fun t => ω (f t) (deriv f t)) (-1)
  rw [hShift, add_comm, intervalIntegral.integral_add_adjacent_intervals
    (hInt (lipschitzWith_pathExtension hF) 0 a.val) (hInt (lipschitzWith_pathExtension hF) a.val 1),
    planePathOneFormEval, ← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_hasDerivAt_planePathVelocity hF |>.filter_mono (ae_mono (Measure.restrict_le_self))] with t ht
  rw [ht.deriv]
  rfl

/-- Splitting at a repeated point before the final endpoint gives two closed loops with
the same total one-form action and positive bounds that sum to the original bound. -/
theorem exists_split_planarClosedLoop {F : C(I, Plane)} {K : ℝ≥0} (hK : 0 < K) (hF : LipschitzWith K F)
    (hc : F 0 = F 1) {a b : I} (hb : b.val < 1) (hab : a < b) (he : F a = F b) :
    ∃ (G H : C(I, Plane)) (K₁ K₂ : ℝ≥0), 0 < K₁ ∧ 0 < K₂ ∧ K₁ + K₂ = K ∧
      LipschitzWith K₁ G ∧ LipschitzWith K₂ H ∧ G 0 = G 1 ∧ H 0 = H 1 ∧
      range G ⊆ range F ∧ range H ⊆ range F ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, Continuous ω → (∃ A, ∀ p, ‖ω p‖ ≤ A) →
        planePathOneFormEval G ω + planePathOneFormEval H ω = planePathOneFormEval F ω := by
  have hz : F 1 - F 0 = 0 := sub_eq_zero.mpr hc.symm
  have hInt : F b - F a = 0 := sub_eq_zero.mpr he.symm
  obtain ⟨G, H, K₁, K₂, h₁, h₂, hKsum, hG, hH, hGz, hHz, hGs, hHs, hEval⟩ :=
    exists_split_planarPath_of_periods hK hF (⊥ : AddSubgroup Plane) (by simp [hz]) hb hab (by simp [hInt])
  have hRange : range F ∪ ((fun p : Plane => p + (F 1 - F 0)) '' range F) ⊆ range F := by
    rintro p (hp | ⟨q, hq, rfl⟩)
    · exact hp
    · simpa only [hz, add_zero] using hq
  refine ⟨G, H, K₁, K₂, h₁, h₂, hKsum, hG, hH, ?_, ?_, hGs.trans hRange, hHs.trans hRange, ?_⟩
  · exact (sub_eq_zero.mp (AddSubgroup.mem_bot.mp hGz)).symm
  · exact (sub_eq_zero.mp (AddSubgroup.mem_bot.mp hHz)).symm
  · exact fun ω hω hA => hEval ω hω hA (fun p => by rw [hz, add_zero])

end MinMax.FlatTorus
