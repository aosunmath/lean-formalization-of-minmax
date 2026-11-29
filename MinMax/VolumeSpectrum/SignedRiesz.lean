import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice

/-!
# Signed measures from bounded real functionals

On a compact Hausdorff space a bounded linear functional on continuous real
functions is a difference of positive functionals. For a nonnegative test,
the positive part is the supremum of the functional over the order interval
from zero to the test. Riesz representation of the positive parts then
gives the signed measure.
-/

namespace MinMax

open Filter Set TopologicalSpace MeasureTheory CompactlySupportedContinuousMap
open scoped CompactlySupported NNReal Pointwise

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private def positiveValues (L : C(X, ℝ) →L[ℝ] ℝ) (f : C(X, ℝ)) : Set ℝ :=
  L '' Icc 0 f

omit [CompactSpace X] in
private theorem positiveValues_nonempty (L : C(X, ℝ) →L[ℝ] ℝ) {f : C(X, ℝ)} (hf : 0 ≤ f) :
    (positiveValues L f).Nonempty :=
  ⟨0, 0, ⟨le_rfl, hf⟩, map_zero L⟩

private theorem positiveValues_bddAbove (L : C(X, ℝ) →L[ℝ] ℝ) (f : C(X, ℝ)) :
    BddAbove (positiveValues L f) := by
  refine ⟨‖L‖ * ‖f‖, ?_⟩
  rintro a ⟨g, hg, rfl⟩
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (L.le_opNorm g).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  have hgx : 0 ≤ g x := hg.1 x
  rw [Real.norm_eq_abs, abs_of_nonneg hgx]
  exact (hg.2 x).trans (le_abs_self _ |>.trans (f.norm_coe_le_norm x))

omit [CompactSpace X] in
private theorem positiveValues_add (L : C(X, ℝ) →L[ℝ] ℝ) {f g : C(X, ℝ)}
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    positiveValues L (f + g) = positiveValues L f + positiveValues L g := by
  ext a
  constructor
  · rintro ⟨h, hh, rfl⟩
    let h₁ := h ⊓ f
    let h₂ := h - h₁
    have hh₁ : h₁ ∈ Icc 0 f := ⟨le_inf hh.1 hf, inf_le_right⟩
    have hh₂ : h₂ ∈ Icc 0 g := by
      refine ⟨fun x => sub_nonneg.mpr (min_le_left (h x) (f x)), ?_⟩
      intro x
      change h x - min (h x) (f x) ≤ g x
      rcases le_total (h x) (f x) with hle | hle
      · rw [min_eq_left hle, sub_self]
        exact hg x
      · rw [min_eq_right hle]
        exact sub_le_iff_le_add'.mpr (hh.2 x)
    refine ⟨L h₁, ⟨h₁, hh₁, rfl⟩, L h₂, ⟨h₂, hh₂, rfl⟩, ?_⟩
    change L h₁ + L h₂ = L h
    rw [← map_add, show h₁ + h₂ = h by dsimp [h₂]; abel]
  · rintro ⟨a, ⟨f', hf', rfl⟩, b, ⟨g', hg', rfl⟩, rfl⟩
    exact ⟨f' + g', ⟨fun x => add_nonneg (hf'.1 x) (hg'.1 x),
      fun x => add_le_add (hf'.2 x) (hg'.2 x)⟩, map_add L f' g'⟩

omit [CompactSpace X] in
private theorem positiveValues_smul (L : C(X, ℝ) →L[ℝ] ℝ) {r : ℝ}
    (hr : 0 < r) (f : C(X, ℝ)) :
    positiveValues L (r • f) = (OrderIso.mulLeft₀ r hr) '' positiveValues L f := by
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    have h₀ : 0 ≤ r⁻¹ • g := by
      intro x
      exact mul_nonneg (inv_nonneg.mpr hr.le) (hg.1 x)
    have h₁ : r⁻¹ • g ≤ f := by
      intro x
      change r⁻¹ * g x ≤ f x
      rw [← div_eq_inv_mul, div_le_iff₀ hr]
      have hx : g x ≤ r * f x := hg.2 x
      simpa only [mul_comm] using hx
    refine ⟨L (r⁻¹ • g), ⟨r⁻¹ • g, ⟨h₀, h₁⟩, rfl⟩, ?_⟩
    change r * L (r⁻¹ • g) = L g
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · rintro ⟨b, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨r • g, ⟨?_, ?_⟩, ?_⟩
    · intro x
      exact mul_nonneg hr.le (hg.1 x)
    · intro x
      exact mul_le_mul_of_nonneg_left (hg.2 x) hr.le
    · exact map_smul L r g

private noncomputable def positivePartValue (L : C(X, ℝ) →L[ℝ] ℝ) (f : C(X, ℝ)) : ℝ :=
  sSup (positiveValues L f)

private theorem positivePartValue_nonneg (L : C(X, ℝ) →L[ℝ] ℝ) {f : C(X, ℝ)} (hf : 0 ≤ f) :
    0 ≤ positivePartValue L f :=
  le_csSup (positiveValues_bddAbove L f) ⟨0, ⟨le_rfl, hf⟩, map_zero L⟩

private theorem positivePartValue_add (L : C(X, ℝ) →L[ℝ] ℝ) {f g : C(X, ℝ)}
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    positivePartValue L (f + g) = positivePartValue L f + positivePartValue L g := by
  unfold positivePartValue
  rw [positiveValues_add L hf hg, csSup_add (positiveValues_nonempty L hf)
    (positiveValues_bddAbove L f) (positiveValues_nonempty L hg) (positiveValues_bddAbove L g)]

private theorem positivePartValue_smul (L : C(X, ℝ) →L[ℝ] ℝ) {r : ℝ} {f : C(X, ℝ)}
    (hr : 0 ≤ r) (hf : 0 ≤ f) :
    positivePartValue L (r • f) = r * positivePartValue L f := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [positivePartValue, positiveValues]
  · unfold positivePartValue
    rw [positiveValues_smul L hr, ← OrderIso.map_csSup' _ (positiveValues_nonempty L hf)
      (positiveValues_bddAbove L f)]
    rfl

private theorem positivePartValue_neg (L : C(X, ℝ) →L[ℝ] ℝ) {f : C(X, ℝ)}
    (hf : 0 ≤ f) :
    positivePartValue (-L) f = positivePartValue L f - L f := by
  have heq : positiveValues (-L) f = positiveValues L f + {-L f} := by
    have hflip (g : C(X, ℝ)) (hg : g ∈ Icc 0 f) : f - g ∈ Icc 0 f :=
      ⟨fun x => sub_nonneg.mpr (hg.2 x), fun x => sub_le_self _ (hg.1 x)⟩
    ext a
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨L (f - g), ⟨f - g, hflip g hg, rfl⟩, -L f, rfl, ?_⟩
      change L (f - g) + -L f = -L g
      rw [map_sub]
      ring
    · rintro ⟨b, ⟨g, hg, rfl⟩, c, rfl, rfl⟩
      refine ⟨f - g, hflip g hg, ?_⟩
      change -L (f - g) = L g + -L f
      rw [map_sub]
      ring
  rw [positivePartValue, heq, csSup_add (positiveValues_nonempty L hf)
    (positiveValues_bddAbove L f) (singleton_nonempty _) bddAbove_singleton, csSup_singleton]
  rfl

private theorem positivePartValue_one_add_neg_one_le (L : C(X, ℝ) →L[ℝ] ℝ) :
    positivePartValue L 1 + positivePartValue (-L) 1 ≤ ‖L‖ := by
  have hone : (0 : C(X, ℝ)) ≤ 1 := fun _ => zero_le_one
  rw [positivePartValue, positivePartValue, ← csSup_add
    (positiveValues_nonempty L hone) (positiveValues_bddAbove L 1)
    (positiveValues_nonempty (-L) hone) (positiveValues_bddAbove (-L) 1)]
  apply csSup_le ((positiveValues_nonempty L hone).add
    (positiveValues_nonempty (-L) hone))
  rintro a ⟨b, ⟨g, hg, rfl⟩, c, ⟨h, hh, rfl⟩, rfl⟩
  change L g + -L h ≤ ‖L‖
  rw [← sub_eq_add_neg, ← map_sub]
  have hnorm : ‖g - h‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro x
    change ‖g x - h x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨(sub_le_self _ (hh.1 x)).trans (hg.2 x),
      (sub_le_self _ (hg.1 x)).trans (hh.2 x)⟩
  calc
    _ ≤ ‖L (g - h)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖L‖ * ‖g - h‖ := L.le_opNorm _
    _ ≤ ‖L‖ := by simpa using mul_le_mul_of_nonneg_left hnorm (norm_nonneg L)

private noncomputable def positivePartTest (L : C(X, ℝ) →L[ℝ] ℝ) :
    C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun f := ⟨positivePartValue L f.toReal.toContinuousMap,
    positivePartValue_nonneg L (toReal_nonneg (f := f))⟩
  map_add' f g := by
    apply NNReal.eq
    change positivePartValue L (f + g).toReal.toContinuousMap =
      positivePartValue L f.toReal.toContinuousMap + positivePartValue L g.toReal.toContinuousMap
    rw [toReal_add]
    exact positivePartValue_add L (toReal_nonneg (f := f)) (toReal_nonneg (f := g))
  map_smul' r f := by
    apply NNReal.eq
    change positivePartValue L (r • f).toReal.toContinuousMap =
      (r : ℝ) * positivePartValue L f.toReal.toContinuousMap
    rw [toReal_smul]
    exact positivePartValue_smul L r.coe_nonneg (toReal_nonneg (f := f))

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def positiveRiesz (L : C(X, ℝ) →L[ℝ] ℝ) : Measure X :=
  NNRealRMK.rieszMeasure (positivePartTest L)

private instance (L : C(X, ℝ) →L[ℝ] ℝ) : IsFiniteMeasure (positiveRiesz L) := by
  unfold positiveRiesz
  infer_instance

private theorem integral_positiveRiesz_of_nonneg (L : C(X, ℝ) →L[ℝ] ℝ)
    (f : C(X, ℝ)) (hf : 0 ≤ f) :
    ∫ x, f x ∂positiveRiesz L = positivePartValue L f := by
  let g : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  have hpoint (x : X) : (g.nnrealPart x : ℝ) = f x := by
    rw [nnrealPart_apply]
    change ((f x).toNNReal : ℝ) = f x
    rw [Real.coe_toNNReal', max_eq_left (show 0 ≤ f x from hf x)]
  have hg : g.nnrealPart.toReal.toContinuousMap = f := by
    ext x
    exact (toReal_apply g.nnrealPart x).trans (hpoint x)
  calc
    _ = ∫ x, (g.nnrealPart x : ℝ) ∂positiveRiesz L :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => (hpoint x).symm)
    _ = positivePartValue L f := by
      rw [positiveRiesz, NNRealRMK.integral_rieszMeasure]
      change positivePartValue L g.nnrealPart.toReal.toContinuousMap = _
      rw [hg]

/-- A signed measure representing a bounded linear functional on continuous tests. -/
noncomputable def signedRiesz (L : C(X, ℝ) →L[ℝ] ℝ) : SignedMeasure X :=
  (positiveRiesz L).toSignedMeasure - (positiveRiesz (-L)).toSignedMeasure

private theorem variation_signedRiesz_le_add (L : C(X, ℝ) →L[ℝ] ℝ) :
    (signedRiesz L).variation ≤ positiveRiesz L + positiveRiesz (-L) := by
  simpa only [signedRiesz, Measure.variation_toSignedMeasure] using
    (VectorMeasure.variation_sub_le (μ := (positiveRiesz L).toSignedMeasure)
      (ν := (positiveRiesz (-L)).toSignedMeasure))

@[simp] theorem integral_signedRiesz (L : C(X, ℝ) →L[ℝ] ℝ) (f : C(X, ℝ)) :
    ∫ᵛ x, f x ∂<•signedRiesz L = L f := by
  let μ := positiveRiesz L
  let ν := positiveRiesz (-L)
  have hint (f : C(X, ℝ)) (m : Measure X) [IsFiniteMeasure m] :
      Integrable f m :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrep (f : C(X, ℝ)) (hf : 0 ≤ f) : ∫ x, f x ∂μ - ∫ x, f x ∂ν = L f := by
    rw [integral_positiveRiesz_of_nonneg L f hf, integral_positiveRiesz_of_nonneg (-L) f hf,
      positivePartValue_neg L hf]
    ring
  let p := f ⊔ 0
  let n := -f ⊔ 0
  have hp : 0 ≤ p := le_sup_right
  have hn : 0 ≤ n := le_sup_right
  have hdecomp : p - n = f := by
    ext x
    change max (f x) 0 - max (-f x) 0 = f x
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  have hintσ (m : Measure X) [IsFiniteMeasure m] : VectorMeasure.Integrable m.toSignedMeasure f := by
    change Integrable f m.toSignedMeasure.variation
    simpa only [Measure.variation_toSignedMeasure] using hint f m
  change ∫ᵛ x, f x ∂<•(μ.toSignedMeasure - ν.toSignedMeasure) = L f
  rw [VectorMeasure.integral_sub_vectorMeasure (hintσ μ) (hintσ ν)]
  simp only [VectorMeasure.integral_toSignedMeasure]
  rw [← hdecomp]
  change (∫ x, p x - n x ∂μ) - (∫ x, p x - n x ∂ν) = L (p - n)
  rw [integral_sub (hint p μ) (hint n μ), integral_sub (hint p ν) (hint n ν), map_sub]
  linarith [hrep p hp, hrep n hn]

theorem variation_signedRiesz_le (L : C(X, ℝ) →L[ℝ] ℝ) :
    (signedRiesz L).variation univ ≤ ENNReal.ofReal ‖L‖ := by
  let μ := positiveRiesz L
  let ν := positiveRiesz (-L)
  apply (variation_signedRiesz_le_add L univ).trans
  have hone : (0 : C(X, ℝ)) ≤ 1 := fun _ => zero_le_one
  apply (ENNReal.toReal_le_toReal (measure_ne_top (μ + ν) univ) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (norm_nonneg L)]
  change (μ + ν).real univ ≤ _
  rw [measureReal_add_apply]
  have hμ : μ.real univ = positivePartValue L 1 := by
    simpa using integral_positiveRiesz_of_nonneg L 1 hone
  have hν : ν.real univ = positivePartValue (-L) 1 := by
    simpa using integral_positiveRiesz_of_nonneg (-L) 1 hone
  rw [hμ, hν]
  exact positivePartValue_one_add_neg_one_le L


/-- Represent a bounded functional by a finite signed measure on a compact
Hausdorff space, with total variation bounded by the functional norm. -/
theorem exists_signedMeasure_of_continuousLinearMap (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ μ : SignedMeasure X, (∀ f : C(X, ℝ), ∫ᵛ x, f x ∂<•μ = L f) ∧
      μ.variation univ ≤ ENNReal.ofReal ‖L‖ :=
  ⟨signedRiesz L, integral_signedRiesz L, variation_signedRiesz_le L⟩

/-- A pointwise bound for admissible tests gives the corresponding weighted
variation bound for the representing measure. -/
theorem integral_variation_signedRiesz_le (L : C(X, ℝ) →L[ℝ] ℝ) (B : C(X, ℝ))
    (hB : 0 ≤ B) {C : ℝ} (hL : ∀ ψ : C(X, ℝ), (∀ x, |ψ x| ≤ B x) → L ψ ≤ C) :
    ∫ x, B x ∂(signedRiesz L).variation ≤ C := by
  have hint (m : Measure X) [IsFiniteMeasure m] : Integrable B m :=
    B.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x, B x ∂(positiveRiesz L + positiveRiesz (-L)) :=
      integral_mono_measure (variation_signedRiesz_le_add L)
        (Filter.Eventually.of_forall fun x => hB x) (hint _)
    _ = positivePartValue L B + positivePartValue (-L) B := by
      rw [integral_add_measure (hint (positiveRiesz L)) (hint (positiveRiesz (-L))),
        integral_positiveRiesz_of_nonneg L B hB, integral_positiveRiesz_of_nonneg (-L) B hB]
    _ ≤ C := by
      rw [positivePartValue, positivePartValue, ← csSup_add
        (positiveValues_nonempty L hB) (positiveValues_bddAbove L B)
        (positiveValues_nonempty (-L) hB) (positiveValues_bddAbove (-L) B)]
      apply csSup_le ((positiveValues_nonempty L hB).add (positiveValues_nonempty (-L) hB))
      rintro a ⟨b, ⟨g, hg, rfl⟩, c, ⟨h, hh, rfl⟩, rfl⟩
      change L g + -L h ≤ C
      rw [← sub_eq_add_neg, ← map_sub]
      apply hL
      intro x
      change |g x - h x| ≤ B x
      rw [abs_sub_le_iff]
      exact ⟨(sub_le_self _ (hh.1 x)).trans (hg.2 x),
        (sub_le_self _ (hg.1 x)).trans (hh.2 x)⟩

omit [T2Space X] in
private theorem integrable_continuous_signedMeasure (μ : SignedMeasure X) (f : C(X, ℝ)) :
    μ.Integrable f := by
  change Integrable f μ.variation
  rw [← μ.totalVariation_eq_variation]
  exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [T2Space X] in
private theorem integral_signedMeasure_jordan (μ : SignedMeasure X) (f : C(X, ℝ)) :
    ∫ᵛ x, f x ∂<•μ =
      (∫ x, f x ∂μ.toJordanDecomposition.posPart) -
        (∫ x, f x ∂μ.toJordanDecomposition.negPart) := by
  conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure,
    VectorMeasure.integral_sub_vectorMeasure
      (integrable_continuous_signedMeasure _ f) (integrable_continuous_signedMeasure _ f)]
  simp only [VectorMeasure.integral_toSignedMeasure]

omit [T2Space X] in
private theorem norm_integral_signedMeasure_le (μ : SignedMeasure X) (f : C(X, ℝ)) :
    ‖∫ᵛ x, f x ∂<•μ‖ ≤ μ.variation.real univ * ‖f‖ := by
  let j := μ.toJordanDecomposition
  rw [integral_signedMeasure_jordan]
  have hPos : ‖∫ x, f x ∂j.posPart‖ ≤ ‖f‖ * j.posPart.real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)
  have hNeg : ‖∫ x, f x ∂j.negPart‖ ≤ ‖f‖ * j.negPart.real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)
  calc
    _ ≤ ‖∫ x, f x ∂j.posPart‖ + ‖∫ x, f x ∂j.negPart‖ := norm_sub_le _ _
    _ ≤ ‖f‖ * j.posPart.real univ + ‖f‖ * j.negPart.real univ := add_le_add hPos hNeg
    _ = _ := by
      rw [← mul_add, ← measureReal_add_apply, mul_comm, ← μ.totalVariation_eq_variation]
      rfl

omit [T2Space X] in
private noncomputable def signedMeasureIntegrationLinear (μ : SignedMeasure X) : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ᵛ x, f x ∂<•μ
  map_add' f g := VectorMeasure.integral_fun_add (integrable_continuous_signedMeasure μ f)
    (integrable_continuous_signedMeasure μ g)
  map_smul' r f := VectorMeasure.integral_fun_smul μ _ r f

omit [T2Space X] in
/-- Integration against a signed measure as a bounded linear functional on continuous functions. -/
noncomputable def signedMeasureIntegration (μ : SignedMeasure X) : C(X, ℝ) →L[ℝ] ℝ :=
  (signedMeasureIntegrationLinear μ).mkContinuous (μ.variation.real univ) (norm_integral_signedMeasure_le μ)

omit [T2Space X] in
@[simp] theorem signedMeasureIntegration_apply (μ : SignedMeasure X) (f : C(X, ℝ)) :
    signedMeasureIntegration μ f = ∫ᵛ x, f x ∂<•μ := rfl

omit [T2Space X] in
theorem norm_signedMeasureIntegration_le (μ : SignedMeasure X) :
    ‖signedMeasureIntegration μ‖ ≤ μ.variation.real univ :=
  LinearMap.mkContinuous_norm_le _ measureReal_nonneg (norm_integral_signedMeasure_le μ)

omit [T2Space X] in
/-- Integration against a signed measure is continuous in the uniform norm. -/
theorem continuous_integral_signedMeasure (μ : SignedMeasure X) :
    Continuous fun f : C(X, ℝ) => ∫ᵛ x, f x ∂<•μ :=
  (signedMeasureIntegration μ).continuous

/-- Finite signed measures on a compact metrizable space are determined by
their integrals against continuous real functions. -/
theorem signedMeasure_eq_of_integral_eq [PseudoMetrizableSpace X] {μ ν : SignedMeasure X}
    (h : ∀ f : C(X, ℝ), ∫ᵛ x, f x ∂<•μ = ∫ᵛ x, f x ∂<•ν) : μ = ν := by
  let jp := μ.toJordanDecomposition
  let jq := ν.toJordanDecomposition
  have hint (m : Measure X) [IsFiniteMeasure m] (f : C(X, ℝ)) :
      Integrable f m :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : jp.posPart + jq.negPart = jq.posPart + jp.negPart := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    change ∫ x, f.toContinuousMap x ∂(jp.posPart + jq.negPart) =
      ∫ x, f.toContinuousMap x ∂(jq.posPart + jp.negPart)
    rw [integral_add_measure (hint jp.posPart _) (hint jq.negPart _),
      integral_add_measure (hint jq.posPart _) (hint jp.negPart _)]
    have hf := h f.toContinuousMap
    rw [integral_signedMeasure_jordan, integral_signedMeasure_jordan] at hf
    linarith
  ext a ha
  rw [μ.apply_eq_posPart_real_sub_negPart_real ha, ν.apply_eq_posPart_real_sub_negPart_real ha]
  have hsum := congrArg (fun m : Measure X => m.real a) heq
  rw [measureReal_add_apply, measureReal_add_apply] at hsum
  linarith

/-- Signed Riesz representation is linear in the bounded functional. -/
noncomputable def signedRieszLinear [PseudoMetrizableSpace X] :
    (C(X, ℝ) →L[ℝ] ℝ) →ₗ[ℝ] SignedMeasure X where
  toFun := signedRiesz
  map_add' L M := by
    apply signedMeasure_eq_of_integral_eq
    intro f
    rw [VectorMeasure.integral_add_vectorMeasure (integrable_continuous_signedMeasure _ f)
      (integrable_continuous_signedMeasure _ f)]
    simp
  map_smul' r L := by
    apply signedMeasure_eq_of_integral_eq
    intro f
    rw [RingHom.id_apply, VectorMeasure.integral_smul_vectorMeasure]
    simp

end MinMax
