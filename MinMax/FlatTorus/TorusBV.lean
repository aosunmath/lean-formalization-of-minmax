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

/-- A bound for the derivative of a torus density in one fixed direction. -/
def TorusDirectionalVariationBound (u : Torus basis → ℝ) (v : Plane) (B : ℝ) : Prop :=
  ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
    ‖∫ x, u x * testDerivative ψ x v ∂latticeProbability basis‖ ≤ B * ‖ψ‖

private theorem norm_integral_translate_sub_le_smooth {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) {v : Plane} {B : ℝ}
    (hB : 0 ≤ B) (hvar : TorusDirectionalVariationBound u v B)
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) :
    ‖(∫ x, u x * ψ (x + (v : Torus basis)) ∂latticeProbability basis) -
      (∫ x, u x * ψ x ∂latticeProbability basis)‖ ≤ B * ‖ψ‖ := by
  let F (t : ℝ) := ∫ x, u x * ψ (x + ((t • v : Plane) : Torus basis)) ∂latticeProbability basis
  let D (t : ℝ) := ∫ x, u x * testDerivative (translateTest ψ (t • v)) x v ∂latticeProbability basis
  have hD (t : ℝ) : HasDerivAt F (D t) t := by
    simp only [D, testDerivative_translateTest]
    exact hasDerivAt_integral_mul_translate hu ψ hψ v t
  have hb (t : ℝ) : ‖D t‖ ≤ B * ‖ψ‖ :=
    (hvar _ (translateTest_mem hψ _)).trans
      (mul_le_mul_of_nonneg_left (norm_translateTest_le ψ _) hB)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hD t).hasDerivWithinAt) (fun t _ => hb t)
  simpa only [F, one_smul, zero_smul, QuotientAddGroup.mk_zero, add_zero] using h

private theorem integrable_sub_translate {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) (y : Torus basis) :
    Integrable (fun x => u (x - y)) (latticeProbability basis) := by
  exact hu.comp_sub_right y

/-- Transfer a translation of a torus density to the opposite translation of its test. -/
theorem integral_sub_translate_mul {u : Torus basis → ℝ}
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

/-- A bound on all smooth periodic scalar tests controls the absolute integral. -/
theorem integral_norm_le_of_torusSmoothTests {μ : Measure (Torus basis)} [IsFiniteMeasure μ]
    {w : Torus basis → ℝ} (hw : Integrable w μ) {B : ℝ} (hB : 0 ≤ B)
    (hTest : ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
      ‖∫ x, w x * ψ x ∂μ‖ ≤ B * ‖ψ‖) : (∫ x, ‖w x‖ ∂μ) ≤ B := by
  let f := integralMulContinuousMap hw
  let T : Set C(Torus basis, ℝ) := {ψ | ‖f ψ‖ ≤ B * ‖ψ‖}
  have hT : IsClosed T := isClosed_le f.continuous.norm (continuous_const.mul continuous_norm)
  have hsub : (differentiableTestAlgebra basis : Set C(Torus basis, ℝ)) ⊆ T := hTest
  have hAll : univ ⊆ T := (dense_differentiableTestAlgebra basis).closure_eq ▸ closure_minimal hsub hT
  exact integral_norm_le_of_continuous_tests hw hB (fun ψ => hAll (mem_univ ψ))

/-- A bound on the directional test pairing with a constant term controls
the linear-corrected `L¹` increments of the lifted density. -/
theorem integral_norm_affine_sub_translate_le {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) {v : Plane} {c B : ℝ} (hB : 0 ≤ B)
    (hvar : ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
      ‖(∫ x, u x * testDerivative ψ x v ∂latticeProbability basis) +
        c * (∫ x, ψ x ∂latticeProbability basis)‖ ≤ B * ‖ψ‖) (t : ℝ) :
    (∫ x, ‖u (x - ((t • v : Plane) : Torus basis)) - u x + t * c‖ ∂latticeProbability basis) ≤ B * ‖t‖ := by
  let μ := latticeProbability basis
  let w := t • v
  let y := (w : Torus basis)
  have hw : Integrable (fun x => u (x - y) - u x + t * c) μ :=
    ((hu.comp_sub_right y).sub hu).add (integrable_const _)
  apply integral_norm_le_of_torusSmoothTests hw (mul_nonneg hB (norm_nonneg t))
  intro ψ hψ
  let C := t * c * (∫ x, ψ x ∂μ)
  let F (s : ℝ) := (∫ x, u x * ψ (x + ((s • w : Plane) : Torus basis)) ∂μ) + s * C
  let D (s : ℝ) := (∫ x, u x * testDerivative (translateTest ψ (s • w)) x w ∂μ) + C
  have hD (s : ℝ) : HasDerivAt F (D s) s := by
    have hLinear : HasDerivAt (fun y : ℝ => y * C) C s := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id s).mul_const C)
    simp only [D, testDerivative_translateTest]
    exact (hasDerivAt_integral_mul_translate hu ψ hψ w s).add hLinear
  have hDerivBound (s : ℝ) : ‖D s‖ ≤ (B * ‖t‖) * ‖ψ‖ := by
    let φ := translateTest ψ (s • w)
    have hI : (∫ x, φ x ∂μ) = ∫ x, ψ x ∂μ := by
      exact integral_add_right_eq_self (μ := μ) (fun x => ψ x) ((s • w : Plane) : Torus basis)
    have he : D s = t * ((∫ x, u x * testDerivative φ x v ∂μ) + c * (∫ x, φ x ∂μ)) := by
      change (∫ x, u x * testDerivative φ x w ∂μ) + C = _
      have hPoint (x : Torus basis) : u x * testDerivative φ x w = t * (u x * testDerivative φ x v) := by
        simp only [w, map_smul, smul_eq_mul]
        ring
      simp_rw [hPoint]
      rw [integral_const_mul, hI]
      dsimp only [C]
      ring
    rw [he, norm_mul]
    calc
      _ ≤ ‖t‖ * (B * ‖φ‖) := mul_le_mul_of_nonneg_left (hvar φ (translateTest_mem hψ _)) (norm_nonneg _)
      _ ≤ ‖t‖ * (B * ‖ψ‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_translateTest_le ψ _) hB) (norm_nonneg _)
      _ = _ := by ring
  have hSeg := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hD s).hasDerivWithinAt) (fun s _ => hDerivBound s)
  have hPair : (∫ x, (u (x - y) - u x + t * c) * ψ x ∂μ) = F 1 - F 0 := by
    have hSub : Integrable (fun x => u (x - y) - u x) μ := (hu.comp_sub_right y).sub hu
    have hψI : Integrable (fun x => ψ x) μ := ψ.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    simp_rw [add_mul]
    rw [integral_add (integral_mul_continuousMap_integrable hSub ψ) (hψI.const_mul _),
      integral_sub_translate_mul hu, integral_const_mul]
    simp only [F, y, C, one_smul, zero_smul, QuotientAddGroup.mk_zero, add_zero, one_mul, zero_mul]
    ring
  rw [hPair]
  exact hSeg

private theorem integral_norm_sub_translate_le_of_directionalVariation {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) {v : Plane} {B : ℝ}
    (hB : 0 ≤ B) (hvar : TorusDirectionalVariationBound u v B) :
    (∫ x, ‖u (x - (v : Torus basis)) - u x‖ ∂latticeProbability basis) ≤ B := by
  let w (x : Torus basis) := u (x - (v : Torus basis)) - u x
  have hw : Integrable w (latticeProbability basis) := (integrable_sub_translate hu _).sub hu
  apply integral_norm_le_of_torusSmoothTests hw hB
  intro ψ hψ
  change ‖∫ x, (u (x - (v : Torus basis)) - u x) * ψ x ∂latticeProbability basis‖ ≤ _
  rw [integral_sub_translate_mul hu]
  exact norm_integral_translate_sub_le_smooth hu hB hvar ψ hψ

/-- Directional variation equals the best linear bound for the `L¹`
increments along the same direction. -/
theorem torusDirectionalVariationBound_iff_translate {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) {v : Plane} {B : ℝ} (hB : 0 ≤ B) :
    TorusDirectionalVariationBound u v B ↔ ∀ t : ℝ,
      (∫ x, ‖u (x - ((t • v : Plane) : Torus basis)) - u x‖ ∂latticeProbability basis) ≤ B * ‖t‖ := by
  constructor
  · intro h t
    apply integral_norm_sub_translate_le_of_directionalVariation hu (mul_nonneg hB (norm_nonneg t))
    intro ψ hψ
    simp only [map_smul, smul_eq_mul]
    have hMul (x : Torus basis) :
        u x * (t * testDerivative ψ x v) = t * (u x * testDerivative ψ x v) := by ring
    simp_rw [hMul]
    rw [integral_const_mul, norm_mul]
    have hψv := h ψ hψ
    calc
      _ ≤ ‖t‖ * (B * ‖ψ‖) := mul_le_mul_of_nonneg_left hψv (norm_nonneg t)
      _ = _ := by ring
  · intro h ψ hψ
    let F (t : ℝ) := ∫ x, u x * ψ (x + ((t • v : Plane) : Torus basis)) ∂latticeProbability basis
    have hDeriv : HasDerivAt F (∫ x, u x * testDerivative ψ x v ∂latticeProbability basis) 0 := by
      simpa only [F, zero_smul, QuotientAddGroup.mk_zero, add_zero] using
        hasDerivAt_integral_mul_translate hu ψ hψ v 0
    apply hDeriv.le_of_lip' (mul_nonneg hB (norm_nonneg ψ))
    filter_upwards with t
    let y : Torus basis := ((t • v : Plane) : Torus basis)
    have hSub := integrable_sub_translate hu y |>.sub hu
    have hNorm :
        ‖∫ x, (u (x - y) - u x) * ψ x ∂latticeProbability basis‖ ≤
          (∫ x, ‖u (x - y) - u x‖ ∂latticeProbability basis) * ‖ψ‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_mul_const]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hSub.norm.mul_const _) ?_
      exact Eventually.of_forall fun x => by
        change ‖(u (x - y) - u x) * ψ x‖ ≤ ‖u (x - y) - u x‖ * ‖ψ‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm x) (norm_nonneg _)
    calc
      ‖F t - F 0‖ = ‖∫ x, (u (x - y) - u x) * ψ x ∂latticeProbability basis‖ := by
        rw [integral_sub_translate_mul hu]
        simp only [F, y, zero_smul, QuotientAddGroup.mk_zero, add_zero]
      _ ≤ _ := hNorm
      _ ≤ (B * ‖t‖) * ‖ψ‖ := mul_le_mul_of_nonneg_right (h t) (norm_nonneg _)
      _ = (B * ‖ψ‖) * ‖t - 0‖ := by rw [sub_zero]; ring

/-- Composition with a scalar 1-Lipschitz function cannot increase
the directional variation of an integrable torus density. -/
theorem TorusDirectionalVariationBound.comp_lipschitz {u : Torus basis → ℝ} {v : Plane} {B : ℝ}
    (hvar : TorusDirectionalVariationBound u v B) (hu : Integrable u (latticeProbability basis))
    (hB : 0 ≤ B) {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (hφ₀ : φ 0 = 0) :
    TorusDirectionalVariationBound (φ ∘ u) v B := by
  have hw := (memLp_one_iff_integrable.mp
    (hφ.comp_memLp hφ₀ (memLp_one_iff_integrable.mpr hu)))
  apply (torusDirectionalVariationBound_iff_translate hw hB).mpr
  intro t
  let y : Torus basis := ((t • v : Plane) : Torus basis)
  calc
    _ ≤ ∫ x, ‖u (x - y) - u x‖ ∂latticeProbability basis := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((integrable_sub_translate hu y).sub hu).norm (Eventually.of_forall fun x => ?_)
      simpa only [Function.comp_apply, Real.dist_eq, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
        hφ.dist_le_mul (u (x - y)) (u x)
    _ ≤ _ := (torusDirectionalVariationBound_iff_translate hu hB).mp hvar t

/-- Translating by a plane vector changes the density in `L¹` by at most
the variation bound times the length of the vector. -/
theorem integral_norm_sub_translate_le_of_variation_plane {u : Torus basis → ℝ}
    (hu : Integrable u (latticeProbability basis)) {B : ℝ} (hB : 0 ≤ B) (hvar : TorusVariationBound u B)
    (v : Plane) :
    (∫ x, ‖u (x - (v : Torus basis)) - u x‖ ∂latticeProbability basis) ≤ B * ‖v‖ :=
  integral_norm_sub_translate_le_of_directionalVariation hu (mul_nonneg hB (norm_nonneg v))
    fun ψ hψ => hvar ψ hψ v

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
