import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Boundary integration near a plane graph

A vertical shear flattens a graph and preserves plane area. On the two
half-rectangles of the flattened box, Stokes' formula yields opposite
integrals along the horizontal axis for forms supported inside the box.
-/

namespace MinMax

open MeasureTheory Set

/-- The measurable change of variables from height above a graph to the vertical coordinate. -/
def graphShear (g : ℝ → ℝ) (hg : Measurable g) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (z.1, z.2 + g z.1)
  invFun z := (z.1, z.2 - g z.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (hg.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hg.comp measurable_fst))

theorem measurePreserving_graphShear (g : ℝ → ℝ) (hg : Measurable g) :
    MeasurePreserving (graphShear g hg) volume volume := by
  exact MeasurePreserving.skew_product (g := fun a b => b + g a)
    (MeasurePreserving.id volume) (measurable_snd.add (hg.comp measurable_fst))
    (Filter.Eventually.of_forall fun a => map_add_right_eq_self volume (g a))

theorem contDiffAt_graphShear {g : ℝ → ℝ} (hgm : Measurable g) {z : ℝ × ℝ}
    (hg : ContDiffAt ℝ 2 g z.1) : ContDiffAt ℝ 2 (graphShear g hgm) z :=
  contDiffAt_fst.prodMk (contDiffAt_snd.add (hg.comp z contDiffAt_fst))

theorem fderiv_graphShear {g : ℝ → ℝ} (hgm : Measurable g) {z : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g z.1) (w : ℝ × ℝ) :
    fderiv ℝ (graphShear g hgm) z w = (w.1, w.2 + w.1 * deriv g z.1) := by
  have hF := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hS := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hG := hg.hasDerivAt.hasFDerivAt.comp z hF
  have hcalc := hF.prodMk (hS.add hG)
  exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => D w) hcalc.fderiv

/-- The coefficient of the exterior derivative of the one-form with components `A` and `B`. -/
noncomputable def planeExteriorDerivative (A B : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ B z (1, 0) - fderiv ℝ A z (0, 1)

private theorem continuousOn_planeExteriorDerivative {A B : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hA : ∀ z ∈ s, ContDiffAt ℝ 1 A z) (hB : ∀ z ∈ s, ContDiffAt ℝ 1 B z) :
    ContinuousOn (planeExteriorDerivative A B) s := by
  apply continuousOn_of_forall_continuousAt
  intro z hz
  exact (((hB z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).sub
    (((hA z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate the pullback of a one-form on a constant coordinate vector. -/
noncomputable def pulledBackFormComponent (H : ℝ × ℝ → E) (ω : E → E →L[ℝ] ℝ)
    (v : ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  ω (H z) (fderiv ℝ H z v)

theorem contDiffAt_pulledBackFormComponent {H : ℝ × ℝ → E} {ω : E → E →L[ℝ] ℝ}
    {z : ℝ × ℝ} (hH : ContDiffAt ℝ 2 H z) (hω : ContDiffAt ℝ 1 ω (H z)) (v : ℝ × ℝ) :
    ContDiffAt ℝ 1 (pulledBackFormComponent H ω v) z :=
  (hω.comp z (hH.of_le (by norm_num))).clm_apply
    ((hH.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)

/-- Exterior differentiation in a coordinate chart commutes with pullback.
The second derivative of the chart cancels by symmetry. -/
theorem planeExteriorDerivative_pulledBackForm {H : ℝ × ℝ → E} {ω : E → E →L[ℝ] ℝ}
    {z : ℝ × ℝ} (hH : ContDiffAt ℝ 2 H z) (hω : ContDiffAt ℝ 1 ω (H z)) :
    planeExteriorDerivative (pulledBackFormComponent H ω (1, 0))
        (pulledBackFormComponent H ω (0, 1)) z =
      fderiv ℝ ω (H z) (fderiv ℝ H z (1, 0)) (fderiv ℝ H z (0, 1)) -
        fderiv ℝ ω (H z) (fderiv ℝ H z (0, 1)) (fderiv ℝ H z (1, 0)) := by
  have hD := (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcalc (v w : ℝ × ℝ) :
      fderiv ℝ (pulledBackFormComponent H ω v) z w =
        ω (H z) (fderiv ℝ (fderiv ℝ H) z w v) +
          fderiv ℝ ω (H z) (fderiv ℝ H z w) (fderiv ℝ H z v) := by
    have hfield := (hω.differentiableAt one_ne_zero).hasFDerivAt.comp z
      (hH.differentiableAt (by norm_num)).hasFDerivAt
    have hv := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp z hD.hasFDerivAt
    exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D w) (hfield.clm_apply hv).fderiv
  have hsymm := (hH.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq
    (1, 0) (0, 1)
  rw [planeExteriorDerivative, hcalc, hcalc, hsymm]
  ring

end Pullback

private theorem integral_planeExteriorDerivative_on_rectangle {A B : ℝ × ℝ → ℝ}
    {u v l h : ℝ} (huv : u ≤ v) (hlh : l ≤ h)
    (hA : ∀ z ∈ Icc (u, l) (v, h), ContDiffAt ℝ 1 A z)
    (hB : ∀ z ∈ Icc (u, l) (v, h), ContDiffAt ℝ 1 B z)
    (hSides : ∀ y ∈ Icc l h, B (u, y) = 0 ∧ B (v, y) = 0) :
    (∫ z in Icc (u, l) (v, h), planeExteriorDerivative A B z) =
      (∫ x in u..v, A (x, l)) - (∫ x in u..v, A (x, h)) := by
  have hAcont : ContinuousOn A (Icc (u, l) (v, h)) :=
    continuousOn_of_forall_continuousAt fun z hz => (hA z hz).continuousAt
  have hBcont : ContinuousOn B (Icc (u, l) (v, h)) :=
    continuousOn_of_forall_continuousAt fun z hz => (hB z hz).continuousAt
  have hIn (z : ℝ × ℝ) (hz : z ∈ Ioo u v ×ˢ Ioo l h) : z ∈ Icc (u, l) (v, h) :=
    ⟨⟨hz.1.1.le, hz.2.1.le⟩, ⟨hz.1.2.le, hz.2.2.le⟩⟩
  have hBc (z : ℝ × ℝ) (hz : z ∈ Ioo u v ×ˢ Ioo l h) :
      HasFDerivAt B (fderiv ℝ B z) z := (hB z (hIn z hz)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hAc (z : ℝ × ℝ) (hz : z ∈ Ioo u v ×ˢ Ioo l h) :
      HasFDerivAt (fun w => -A w) (-fderiv ℝ A z) z :=
    ((hA z (hIn z hz)).differentiableAt one_ne_zero).hasFDerivAt.neg
  have hc := continuousOn_planeExteriorDerivative hA hB
  have hStokes := integral_divergence_prod_Icc_of_hasFDerivAt_of_le B (fun w => -A w)
    (fderiv ℝ B) (fun z => -fderiv ℝ A z) (u, l) (v, h) ⟨huv, hlh⟩
    hBcont hAcont.neg hBc hAc (by
      have hint := hc.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ))) isCompact_Icc
      unfold planeExteriorDerivative at hint
      simpa only [neg_apply, ← sub_eq_add_neg] using hint)
  have hleft : (∫ y in l..h, B (u, y)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun y hy =>
      (hSides y (uIcc_of_le hlh ▸ hy)).1, intervalIntegral.integral_zero]
  have hright : (∫ y in l..h, B (v, y)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun y hy =>
      (hSides y (uIcc_of_le hlh ▸ hy)).2, intervalIntegral.integral_zero]
  simp only [neg_apply, ← sub_eq_add_neg, intervalIntegral.integral_neg,
    hleft, hright, add_zero, sub_zero] at hStokes
  unfold planeExteriorDerivative
  rw [hStokes]
  ring

/-- The two sides of a chart contribute with opposite orientations along
their common edge. The weights can encode which side belongs to a filling. -/
theorem weightedIntegral_planeExteriorDerivative_halfRectangles {A B : ℝ × ℝ → ℝ}
    {u v t : ℝ} (huv : u ≤ v) (ht : 0 ≤ t)
    (hA : ∀ z ∈ Icc (u, -t) (v, t), ContDiffAt ℝ 1 A z)
    (hB : ∀ z ∈ Icc (u, -t) (v, t), ContDiffAt ℝ 1 B z)
    (hHor : ∀ x ∈ Icc u v, A (x, -t) = 0 ∧ A (x, t) = 0)
    (hVert : ∀ y ∈ Icc (-t) t, B (u, y) = 0 ∧ B (v, y) = 0) (above below : ℝ) :
    above * (∫ z in Icc (u, 0) (v, t), planeExteriorDerivative A B z) +
      below * (∫ z in Icc (u, -t) (v, 0), planeExteriorDerivative A B z) =
        (above - below) * ∫ x in u..v, A (x, 0) := by
  have ht' : -t ≤ 0 := neg_nonpos.mpr ht
  have hAbove : Icc (u, 0) (v, t) ⊆ Icc (u, -t) (v, t) :=
    Icc_subset_Icc_left ⟨le_rfl, ht'⟩
  have hBelow : Icc (u, -t) (v, 0) ⊆ Icc (u, -t) (v, t) :=
    Icc_subset_Icc_right ⟨le_rfl, ht⟩
  rw [integral_planeExteriorDerivative_on_rectangle huv ht
      (fun z hz => hA z (hAbove hz)) (fun z hz => hB z (hAbove hz))
      (fun y hy => hVert y ((Icc_subset_Icc_left ht') hy)),
    integral_planeExteriorDerivative_on_rectangle huv ht'
      (fun z hz => hA z (hBelow hz)) (fun z hz => hB z (hBelow hz))
      (fun y hy => hVert y ((Icc_subset_Icc_right ht) hy))]
  have hbottom : (∫ x in u..v, A (x, -t)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx =>
      (hHor x (uIcc_of_le huv ▸ hx)).1, intervalIntegral.integral_zero]
  have htop : (∫ x in u..v, A (x, t)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx =>
      (hHor x (uIcc_of_le huv ▸ hx)).2, intervalIntegral.integral_zero]
  rw [htop, hbottom]
  ring

/-- Integrating over the selected sides of a flattened graph gives the
signed horizontal boundary. The common edge has two-dimensional measure zero. -/
theorem integral_weight_mul_planeExteriorDerivative_of_halfRectangles {A B weight : ℝ × ℝ → ℝ}
    {u v t : ℝ} (huv : u ≤ v) (ht : 0 ≤ t)
    (hA : ∀ z ∈ Icc (u, -t) (v, t), ContDiffAt ℝ 1 A z)
    (hB : ∀ z ∈ Icc (u, -t) (v, t), ContDiffAt ℝ 1 B z)
    (hHor : ∀ x ∈ Icc u v, A (x, -t) = 0 ∧ A (x, t) = 0)
    (hVert : ∀ y ∈ Icc (-t) t, B (u, y) = 0 ∧ B (v, y) = 0) {above below : ℝ}
    (hAbove : ∀ z ∈ Icc (u, 0) (v, t), 0 < z.2 → weight z = above)
    (hBelow : ∀ z ∈ Icc (u, -t) (v, 0), z.2 < 0 → weight z = below) :
    (∫ z in Icc (u, -t) (v, t), weight z * planeExteriorDerivative A B z) =
      (above - below) * ∫ x in u..v, A (x, 0) := by
  let D := planeExteriorDerivative A B
  let U : Set (ℝ × ℝ) := Icc (u, 0) (v, t)
  let L : Set (ℝ × ℝ) := Icc (u, -t) (v, 0)
  let S : Set (ℝ × ℝ) := Icc (u, -t) (v, t)
  have hU : U ⊆ S := Icc_subset_Icc_left ⟨le_rfl, neg_nonpos.mpr ht⟩
  have hL : L ⊆ S := Icc_subset_Icc_right ⟨le_rfl, ht⟩
  have hunion : U ∪ L = S := by
    refine le_antisymm (union_subset hU hL) ?_
    intro z hz
    rcases le_total 0 z.2 with h | h
    · exact Or.inl ⟨⟨hz.1.1, h⟩, hz.2⟩
    · exact Or.inr ⟨hz.1, ⟨hz.2.1, h⟩⟩
  have hline : (volume : Measure (ℝ × ℝ)) (univ ×ˢ {(0 : ℝ)}) = 0 := by
    change ((volume : Measure ℝ).prod volume) (univ ×ˢ {(0 : ℝ)}) = 0
    simp only [Measure.prod_prod, measure_singleton, mul_zero]
  have hdisj : AEDisjoint (volume : Measure (ℝ × ℝ)) U L := by
    change volume (U ∩ L) = 0
    refine measure_mono_null (fun z hz => ?_) hline
    exact ⟨mem_univ _, le_antisymm hz.2.2.2 hz.1.1.2⟩
  have hne : ∀ᵐ z : ℝ × ℝ ∂volume, z.2 ≠ 0 := by
    rw [ae_iff]
    have he : {z : ℝ × ℝ | ¬ z.2 ≠ 0} = univ ×ˢ {(0 : ℝ)} := by ext z; simp
    rwa [he]
  have hDU : IntegrableOn D U :=
    (continuousOn_planeExteriorDerivative hA hB |>.mono hU).integrableOn_compact isCompact_Icc
  have hDL : IntegrableOn D L :=
    (continuousOn_planeExteriorDerivative hA hB |>.mono hL).integrableOn_compact isCompact_Icc
  have huEq : (fun z => weight z * D z) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict U] fun z => above * D z := by
    filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_Icc), ae_restrict_of_ae hne]
      with z hz hn
    rw [hAbove z hz (lt_of_le_of_ne hz.1.2 hn.symm)]
  have hlEq : (fun z => weight z * D z) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict L] fun z => below * D z := by
    filter_upwards [ae_restrict_mem (show MeasurableSet L from measurableSet_Icc), ae_restrict_of_ae hne]
      with z hz hn
    rw [hBelow z hz (lt_of_le_of_ne hz.2.2 hn)]
  have hiU : IntegrableOn (fun z => weight z * D z) U := (hDU.const_mul _).congr huEq.symm
  have hiL : IntegrableOn (fun z => weight z * D z) L := (hDL.const_mul _).congr hlEq.symm
  change (∫ z in S, weight z * D z) = _
  rw [← hunion, setIntegral_union₀ hdisj (MeasurableSet.nullMeasurableSet measurableSet_Icc) hiU hiL,
    integral_congr_ae huEq, integral_congr_ae hlEq, integral_const_mul, integral_const_mul]
  exact weightedIntegral_planeExteriorDerivative_halfRectangles huv ht hA hB hHor hVert above below

end MinMax
