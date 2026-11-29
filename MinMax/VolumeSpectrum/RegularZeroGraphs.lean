import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Local graphs of regular plane level sets

An equation with nonzero derivative in one coordinate has a continuously
differentiable graph over the other coordinate.
-/

namespace MinMax

open Filter Set
open scoped Topology

/-- A regular plane equation is locally a graph when its second partial derivative is nonzero. -/
theorem exists_graph_of_fderiv_snd_ne_zero {F : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {n : WithTop ENat}
    (hF : ContDiffAt ℝ n F x) (hn : n ≠ 0) (hderiv : fderiv ℝ F x (0, 1) ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ n g x.1 ∧ g x.1 = x.2 ∧
      ∀ᶠ y in 𝓝 x, F y = F x ↔ y.2 = g y.1 := by
  let d := (fderiv ℝ F x).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have hd : d 1 ≠ 0 := hderiv
  have hmul (t : ℝ) : d t = t * d 1 := by
    calc
      d t = d (t • (1 : ℝ)) := by simp
      _ = t * d 1 := d.map_smul t 1
  let inv := (ContinuousLinearMap.id ℝ ℝ).smulRight (d 1)⁻¹
  have hinv : d.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := inv) <;>
      apply ContinuousLinearMap.ext <;> intro t
    · change d (inv t) = t
      rw [hmul (inv t)]
      change t * (d 1)⁻¹ * d 1 = t
      rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
    · change inv (d t) = t
      rw [hmul t]
      change t * d 1 * (d 1)⁻¹ = t
      rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]
  exact ⟨hF.implicitFunction hn hinv, hF.contDiffAt_implicitFunction hn hinv,
    hF.implicitFunction_apply_self hn hinv,
    (hF.eventually_apply_eq_iff_implicitFunction hn hinv).mono fun _ h =>
      h.trans eq_comm⟩

/-- A regular plane equation is locally a graph over one of the two coordinate axes. -/
theorem exists_graph_of_regularEquation {F : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {n : WithTop ENat}
    (hF : ContDiffAt ℝ n F x) (hn : n ≠ 0)
    (hderiv : fderiv ℝ F x (1, 0) ≠ 0 ∨ fderiv ℝ F x (0, 1) ≠ 0) :
    (∃ g : ℝ → ℝ, ContDiffAt ℝ n g x.1 ∧ g x.1 = x.2 ∧
      ∀ᶠ y in 𝓝 x, F y = F x ↔ y.2 = g y.1) ∨
    (∃ g : ℝ → ℝ, ContDiffAt ℝ n g x.2 ∧ g x.2 = x.1 ∧
      ∀ᶠ y in 𝓝 x, F y = F x ↔ y.1 = g y.2) := by
  rcases hderiv with h₁ | h₂
  · refine Or.inr ?_
    let S := (LinearIsometryEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearEquiv
    have hG : ContDiffAt ℝ n (F ∘ S) x.swap :=
      hF.comp x.swap S.toContinuousLinearMap.contDiff.contDiffAt
    have hcalc : fderiv ℝ (F ∘ S) x.swap = (fderiv ℝ F x).comp S.toContinuousLinearMap :=
      ((hF.differentiableAt hn).hasFDerivAt.comp x.swap
        S.toContinuousLinearMap.hasFDerivAt).fderiv
    obtain ⟨g, hg, hg₀, hnear⟩ := exists_graph_of_fderiv_snd_ne_zero hG hn (by rw [hcalc]; exact h₁)
    refine ⟨g, hg, hg₀, ?_⟩
    have htend : Tendsto S (𝓝 x) (𝓝 x.swap) := S.continuous.continuousAt
    exact htend.eventually hnear
  · exact Or.inl (exists_graph_of_fderiv_snd_ne_zero hF hn h₂)

/-- In coordinates that subtract a local zero graph, a continuous function
has a constant sign on each side of the graph. -/
theorem exists_constant_signs_near_zeroGraph {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {x : ℝ}
    (hf : Continuous f) (hg : ContDiffAt ℝ 2 g x)
    (hzero : ∀ᶠ z in 𝓝 (x, g x), f z = 0 ↔ z.2 = g z.1) :
    ∃ (r s : ℝ) (above below : Bool), 0 < r ∧ 0 < s ∧ ContDiffOn ℝ 2 g (Metric.ball x r) ∧
      ∀ a ∈ Metric.ball x r, ∀ b ∈ Ioo (-s) s,
        (f (a, g a + b) = 0 ↔ b = 0) ∧
        (f (a, g a + b) < 0 ↔ (0 < b ∧ above = true) ∨ (b < 0 ∧ below = true)) := by
  classical
  let shear (z : ℝ × ℝ) : ℝ × ℝ := (z.1, g z.1 + z.2)
  have hcont : ContinuousAt shear (x, 0) :=
    continuousAt_fst.prodMk ((hg.continuousAt.comp continuousAt_fst).add continuousAt_snd)
  have ht : Tendsto shear (𝓝 (x, 0)) (𝓝 (x, g x)) := by
    simpa [ContinuousAt, shear] using hcont
  have hnear : ∀ᶠ z in 𝓝 (x, 0), f (shear z) = 0 ↔ z.2 = 0 :=
    (ht.eventually hzero).mono fun z hz => hz.trans (by simp [shear])
  obtain ⟨U, hU, V, hV, hrect⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨W, hW, hxW, hgW⟩ := hg.contDiffOn' le_rfl (by simp)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hW.mem_nhds hxW))
  obtain ⟨s, hs, hssub⟩ := Metric.mem_nhds_iff.mp hV
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hssub
  have hgW' : ContDiffOn ℝ 2 g W := by simpa using hgW
  have hgOn : ContDiffOn ℝ 2 g (Metric.ball x r) := hgW'.mono (hrsub.trans inter_subset_right)
  have hEq (a : ℝ) (ha : a ∈ Metric.ball x r) (b : ℝ) (hb : b ∈ Ioo (-s) s) :
      f (a, g a + b) = 0 ↔ b = 0 := by
    have hab : (a, b) ∈ U ×ˢ V := ⟨(hrsub ha).1, hssub hb⟩
    exact hrect hab
  have hSide (u v : ℝ) (hsub : Ioo u v ⊆ Ioo (-s) s) (haway : (0 : ℝ) ∉ Ioo u v) :
      ∃ c : Bool, ∀ a ∈ Metric.ball x r, ∀ b ∈ Ioo u v, f (a, g a + b) < 0 ↔ c = true := by
    have hConn : IsPreconnected (Metric.ball x r ×ˢ Ioo u v) := by
      rw [Real.ball_eq_Ioo]
      exact isPreconnected_Ioo.prod isPreconnected_Ioo
    have hfst : MapsTo Prod.fst (Metric.ball x r ×ˢ Ioo u v) (Metric.ball x r) :=
      fun _ hz => hz.1
    have hshear : ContinuousOn shear (Metric.ball x r ×ˢ Ioo u v) :=
      continuous_fst.continuousOn.prodMk
        ((hgOn.continuousOn.comp continuous_fst.continuousOn hfst).add continuous_snd.continuousOn)
    have hnonzero (z : ℝ × ℝ) (hz : z ∈ Metric.ball x r ×ˢ Ioo u v) : f (shear z) ≠ 0 := by
      intro he
      have h₂ := (hEq z.1 hz.1 z.2 (hsub hz.2)).mp he
      exact haway (h₂ ▸ hz.2)
    rcases hConn.mapsTo_Ioi_or_Iio (hf.comp_continuousOn hshear) hnonzero with hpos | hneg
    · refine ⟨false, fun a ha b hb => ?_⟩
      have h : 0 < f (a, g a + b) := hpos (x := (a, b)) ⟨ha, hb⟩
      simpa using not_lt_of_gt h
    · exact ⟨true, fun a ha b hb => by simpa using (hneg (x := (a, b)) ⟨ha, hb⟩)⟩
  obtain ⟨above, hAbove⟩ := hSide 0 s (Ioo_subset_Ioo_left (by linarith)) (fun h => lt_irrefl _ h.1)
  obtain ⟨below, hBelow⟩ := hSide (-s) 0 (Ioo_subset_Ioo_right hs.le) (fun h => lt_irrefl _ h.2)
  refine ⟨r, s, above, below, hr, hs, hgOn, fun a ha b hb => ⟨hEq a ha b hb, ?_⟩⟩
  rcases lt_trichotomy b 0 with hb' | rfl | hb'
  · simpa [hb', hb'.asymm] using hBelow a ha b ⟨hb.1, hb'⟩
  · rw [(hEq a ha 0 hb).mpr rfl]
    simp
  · simpa [hb', hb'.asymm] using hAbove a ha b ⟨hb', hb.2⟩

end MinMax
