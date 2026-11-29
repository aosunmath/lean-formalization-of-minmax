import MinMax.FlatTorus.TorusBoundaryKernel
import MinMax.VolumeSpectrum.IntegralTestDuality
import MinMax.FlatTorus.Winding
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Translation estimates from bounded torus variation

A uniform bound on the distributional directional derivatives yields
a Lipschitz bound for the torus translation action in `L¹`.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology

variable {basis : LatticeBasis}

instance (basis : LatticeBasis) : (latticeProbability basis).Regular :=
  Measure.regular_of_isAddLeftInvariant (K := univ) isCompact_univ (by simp) (by simp)

/-- A bound for the derivatives of a torus density, in normalized flat area. -/
def TorusVariationBound (u : Torus basis → ℝ) (B : ℝ) : Prop :=
  ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis → ∀ v : Plane,
    ‖∫ x, u x * testDerivative ψ x v ∂latticeProbability basis‖ ≤ B * ‖v‖ * ‖ψ‖

private theorem norm_translateTest_le (ψ : C(Torus basis, ℝ)) (v : Plane) :
    ‖translateTest ψ v‖ ≤ ‖ψ‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg ψ)).2
  intro x
  exact ψ.norm_coe_le_norm _

private theorem norm_integral_translate_sub_le_smooth {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) {B : ℝ} (hB : 0 ≤ B) (hvar : TorusVariationBound u B)
    (v : Plane) (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) :
    ‖(∫ x, u x * ψ (x + (v : Torus basis)) ∂latticeProbability basis) -
      (∫ x, u x * ψ x ∂latticeProbability basis)‖ ≤ B * ‖v‖ * ‖ψ‖ := by
  let F (t : ℝ) := ∫ x, u x * ψ (x + ((t • v : Plane) : Torus basis)) ∂latticeProbability basis
  let D (t : ℝ) := ∫ x, u x * testDerivative (translateTest ψ (t • v)) x v ∂latticeProbability basis
  have hD (t : ℝ) : HasDerivAt F (D t) t := by
    simp only [D, testDerivative_translateTest]
    exact hasDerivAt_integral_mul_translate hu ψ hψ v t
  have hb (t : ℝ) : ‖D t‖ ≤ B * ‖v‖ * ‖ψ‖ :=
    (hvar _ (translateTest_mem hψ _) v).trans
      (mul_le_mul_of_nonneg_left (norm_translateTest_le ψ _) (mul_nonneg hB (norm_nonneg _)))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hD t).hasDerivWithinAt) (fun t _ => hb t)
  simpa only [F, one_smul, zero_smul, QuotientAddGroup.mk_zero, add_zero] using h

private theorem integrable_sub_translate {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) (y : Torus basis) :
    Integrable (fun x => u (x - y)) (latticeProbability basis) := by
  exact hu.comp_sub_right y

private theorem integral_sub_translate_mul {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) (y : Torus basis) (ψ : C(Torus basis, ℝ)) :
    (∫ x, (u (x - y) - u x) * ψ x ∂latticeProbability basis) =
      (∫ x, u x * ψ (x + y) ∂latticeProbability basis) -
        (∫ x, u x * ψ x ∂latticeProbability basis) := by
  simp_rw [sub_mul]
  rw [integral_sub (integral_mul_continuousMap_integrable (integrable_sub_translate hu y) ψ)
    (integral_mul_continuousMap_integrable hu ψ)]
  congr 1
  symm
  simpa only [add_sub_cancel_right] using
    integral_add_right_eq_self (μ := latticeProbability basis) (fun x => u (x - y) * ψ x) y

/-- Translating by a plane vector changes the density in `L¹` by at most
the variation bound times the length of the vector. -/
theorem integral_norm_sub_translate_le_of_variation_plane {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) {B : ℝ} (hB : 0 ≤ B) (hvar : TorusVariationBound u B)
    (v : Plane) :
    (∫ x, ‖u (x - (v : Torus basis)) - u x‖ ∂latticeProbability basis) ≤ B * ‖v‖ := by
  let w (x : Torus basis) := u (x - (v : Torus basis)) - u x
  have hw : Integrable w (latticeProbability basis) := (integrable_sub_translate hu _).sub hu
  apply integral_norm_le_of_continuous_tests hw (mul_nonneg hB (norm_nonneg v))
  let f := integralMulContinuousMap hw
  let T : Set C(Torus basis, ℝ) := {ψ | ‖f ψ‖ ≤ B * ‖v‖ * ‖ψ‖}
  have hT : IsClosed T := isClosed_le f.continuous.norm (continuous_const.mul continuous_norm)
  have hsub : (differentiableTestAlgebra basis : Set C(Torus basis, ℝ)) ⊆ T := by
    intro ψ hψ
    change ‖∫ x, (u (x - (v : Torus basis)) - u x) * ψ x ∂latticeProbability basis‖ ≤ _
    rw [integral_sub_translate_mul hu]
    exact norm_integral_translate_sub_le_smooth hu hB hvar v ψ hψ
  have hAll : univ ⊆ T := (dense_differentiableTestAlgebra basis).closure_eq ▸ closure_minimal hsub hT
  exact fun ψ => hAll (mem_univ ψ)

/-- The translation estimate uses the shortest quotient distance. -/
theorem integral_norm_sub_translate_le_of_variation {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) {B : ℝ} (hB : 0 ≤ B) (hvar : TorusVariationBound u B)
    (y : Torus basis) :
    (∫ x, ‖u (x - y) - u x‖ ∂latticeProbability basis) ≤ B * ‖y‖ := by
  rcases hB.eq_or_lt with hzero | hpos
  · obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
    simpa only [← hzero, zero_mul] using integral_norm_sub_translate_le_of_variation_plane hu hB hvar v
  · let L := ∫ x, ‖u (x - y) - u x‖ ∂latticeProbability basis
    have hL : L / B ≤ ‖y‖ := QuotientAddGroup.le_norm_iff.mpr fun v hv =>
      (div_le_iff₀ hpos).2 (by
        simpa only [L, hv, mul_comm] using integral_norm_sub_translate_le_of_variation_plane hu hB hvar v)
    simpa only [mul_comm] using (div_le_iff₀ hpos).mp hL

/-- Poincaré's inequality on a flat torus, with the first distance moment
of its normalized area as the constant. -/
theorem integral_norm_sub_average_le_of_variation {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) {B : ℝ} (hB : 0 ≤ B) (hvar : TorusVariationBound u B) :
    (∫ x, ‖u x - (∫ y, u y ∂latticeProbability basis)‖ ∂latticeProbability basis) ≤
      B * (∫ y : Torus basis, ‖y‖ ∂latticeProbability basis) := by
  let μ := latticeProbability basis
  let F (p : Torus basis × Torus basis) := u p.1 - u (p.1 - p.2)
  have hF : Integrable F (μ.prod μ) := (hu.comp_fst μ).sub
    ((measurePreserving_sub_prod μ μ).integrable_comp_of_integrable (hu.comp_fst μ))
  have havg (x : Torus basis) : (∫ y, F (x, y) ∂μ) = u x - ∫ y, u y ∂μ := by
    have hI : Integrable (fun y => u (x - y)) μ :=
      hu.comp_sub_left x
    simp only [F, integral_sub (integrable_const _) hI, integral_const, probReal_univ, one_smul]
    rw [integral_sub_left_eq_self u μ x]
  calc
    _ = ∫ x, ‖∫ y, F (x, y) ∂μ‖ ∂μ := by simp only [μ, havg]
    _ ≤ ∫ x, (∫ y, ‖F (x, y)‖ ∂μ) ∂μ := by
      apply integral_mono
      · exact hF.integral_prod_left.norm
      · exact hF.norm.integral_prod_left
      · intro x
        exact norm_integral_le_integral_norm _
    _ = ∫ y, (∫ x, ‖F (x, y)‖ ∂μ) ∂μ :=
      (integral_prod _ hF.norm).symm.trans (integral_prod_symm _ hF.norm)
    _ ≤ ∫ y : Torus basis, B * ‖y‖ ∂μ := by
      apply integral_mono hF.norm.integral_prod_right
        ((continuous_norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul B)
      intro y
      simpa only [F, norm_sub_rev] using integral_norm_sub_translate_le_of_variation hu hB hvar y
    _ = _ := integral_const_mul _ _

/-- Control the full `L¹` norm by the absolute mean and the variation. -/
theorem integral_norm_le_average_add_variation {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) {B : ℝ} (hB : 0 ≤ B) (hvar : TorusVariationBound u B) :
    (∫ x, ‖u x‖ ∂latticeProbability basis) ≤ ‖∫ x, u x ∂latticeProbability basis‖ +
      B * (∫ y : Torus basis, ‖y‖ ∂latticeProbability basis) := by
  let μ := latticeProbability basis
  let m := ∫ x, u x ∂μ
  have hsub : Integrable (fun x => ‖u x - m‖) μ := (hu.sub (integrable_const _)).norm
  calc
    _ ≤ ∫ x, (‖m‖ + ‖u x - m‖) ∂μ := by
      exact integral_mono hu.norm ((integrable_const _).add hsub) (fun x => norm_le_insert' (u x) m)
    _ = ‖m‖ + ∫ x, ‖u x - m‖ ∂μ := by
      rw [integral_add (integrable_const _) hsub, integral_const, probReal_univ, one_smul]
    _ ≤ _ := add_le_add le_rfl (integral_norm_sub_average_le_of_variation hu hB hvar)

/-- Subtracting an even integer puts the mean in `[0, 2)`, preserves
the distributional derivative, and gives a uniform `L¹` bound. -/
theorem exists_even_normalization_of_variation {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) {B : ℝ} (hB : 0 ≤ B) (hvar : TorusVariationBound u B) :
    ∃ k : ℤ,
      (∫ x, (u x - 2 * (k : ℝ)) ∂latticeProbability basis) ∈ Ico 0 2 ∧
      TorusVariationBound (fun x => u x - 2 * (k : ℝ)) B ∧
      (∫ x, ‖u x - 2 * (k : ℝ)‖ ∂latticeProbability basis) ≤
        2 + B * (∫ y : Torus basis, ‖y‖ ∂latticeProbability basis) := by
  let μ := latticeProbability basis
  let a := ∫ x, u x ∂μ
  let k := ⌊a / 2⌋
  let w (x : Torus basis) := u x - 2 * (k : ℝ)
  have hw : Integrable w μ := hu.sub (integrable_const _)
  have hmean : (∫ x, w x ∂μ) = a - 2 * (k : ℝ) := by
    exact (integral_sub hu (integrable_const _)).trans (by simp only [a, μ, integral_const, probReal_univ, one_smul])
  have hI : (∫ x, w x ∂μ) ∈ Ico 0 2 := by
    rw [hmean]
    exact ⟨by linarith [Int.floor_le (a / 2)], by linarith [Int.lt_floor_add_one (a / 2)]⟩
  have hvarw : TorusVariationBound w B := by
    intro ψ hψ v
    have hc : Integrable (fun x => testDerivative ψ x v) μ :=
      ((continuous_testDerivative hψ).clm_apply continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcu : Integrable (fun x => u x * testDerivative ψ x v) μ :=
      integral_mul_continuousMap_integrable hu
        ⟨fun x => testDerivative ψ x v, (continuous_testDerivative hψ).clm_apply continuous_const⟩
    simp only [w, sub_mul]
    rw [integral_sub hcu (hc.const_mul _), integral_const_mul,
      integral_testDerivative_probability_eq_zero ψ hψ v, mul_zero, sub_zero]
    exact hvar ψ hψ v
  refine ⟨k, hI, hvarw, ?_⟩
  have hm : ‖∫ x, w x ∂μ‖ ≤ 2 := by rw [Real.norm_of_nonneg hI.1]; exact hI.2.le
  exact (integral_norm_le_average_add_variation hw hB hvarw).trans (add_le_add hm le_rfl)

end MinMax.FlatTorus
