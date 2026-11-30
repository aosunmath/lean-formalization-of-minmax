import MinMax.FlatTorus.QuotientIndicatorFlatMetric
import MinMax.VolumeSpectrum.IndicatorCoverProximity

/-!
# Stability of sweepout detection under flat approximation

The filling-distance bounds turn flat proximity into the unique pairing
of sheets, preserving every detected cover power.
-/

namespace MinMax.FlatTorus

open MeasureTheory ProjectiveSignSimplices Set
open scoped ENNReal

private theorem exists_close_indicator_orientations {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (f g : IndicatorFilling μ)
    {r : ℝ} (h : min (dist f g) (dist f (IndicatorFilling.complement μ g)) < r) :
    ∃ g' : IndicatorFilling μ, IndicatorFilling.project μ g' = IndicatorFilling.project μ g ∧ dist f g' < r := by
  rcases min_lt_iff.mp h with h | h
  · exact ⟨g, rfl, h⟩
  · exact ⟨IndicatorFilling.complement μ g, (IndicatorFilling.project_eq_iff μ).mpr (Or.inr rfl), h⟩

variable {basis : LatticeBasis} {X : Type*} [TopologicalSpace X]

/-- Uniformly flat-close torus indicator families detect the same cover powers. -/
theorem detectsCoverPower_iff_of_small_torusFlatDist
    (b c : C(X, IndicatorFilling.ComplementQuotient (latticeArea basis)))
    (hμ : latticeArea basis univ ≠ 0) (n : ℕ)
    (h : ∀ x, torusIndicatorFlatDist (b x) (c x) <
      (latticeArea basis).real univ / 2 / max 1 (torusFillingPoincareConstant basis)) :
    DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project (latticeArea basis) hμ) n b ↔
      DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project (latticeArea basis) hμ) n c := by
  apply IndicatorFilling.detectsCoverPower_iff_of_close_families _ hμ b c _ n
  intro x
  obtain ⟨f, hf⟩ := Quotient.mk''_surjective (b x)
  obtain ⟨g, hg⟩ := Quotient.mk''_surjective (c x)
  change IndicatorFilling.project (latticeArea basis) f = b x at hf
  change IndicatorFilling.project (latticeArea basis) g = c x at hg
  have hFlat := h x
  rw [← hf, ← hg, torusIndicatorFlatDist_project] at hFlat
  let K := max 1 (torusFillingPoincareConstant basis)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hNear : torusFillingDistance f g < (latticeArea basis).real univ / 2 :=
    (torusFillingFlatCost_comparison f g).2.trans_lt
      ((mul_comm K _).trans_lt ((lt_div_iff₀ hK).mp hFlat))
  have hNear' : min (dist f g) (dist f (IndicatorFilling.complement (latticeArea basis) g)) <
      (latticeArea basis).real univ / 2 := by
    simpa only [Subtype.dist_eq, dist_eq_norm, torusFillingDistance] using hNear
  obtain ⟨g', hg', hClose⟩ := exists_close_indicator_orientations (latticeArea basis) f g hNear'
  exact ⟨f, g', hf, hg'.trans hg, hClose⟩

variable {G : Type*} [Group G] [Finite G] [MulAction G (Torus basis)]

/-- Uniformly flat-close quotient indicator families detect the same cover powers. -/
theorem detectsCoverPower_iff_of_small_quotientFlatDist
    (b c : C(X, IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)))
    (hν : torusOrbitArea G basis univ ≠ 0) (n : ℕ)
    (h : ∀ x, quotientLiftedIndicatorFlatDist (b x) (c x) <
      (torusOrbitArea G basis).real univ / 2 / max 1 (torusFillingPoincareConstant basis)) :
    DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project (torusOrbitArea G basis) hν) n b ↔
      DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project (torusOrbitArea G basis) hν) n c := by
  apply IndicatorFilling.detectsCoverPower_iff_of_close_families _ hν b c _ n
  intro x
  obtain ⟨f, hf⟩ := Quotient.mk''_surjective (b x)
  obtain ⟨g, hg⟩ := Quotient.mk''_surjective (c x)
  change IndicatorFilling.project (torusOrbitArea G basis) f = b x at hf
  change IndicatorFilling.project (torusOrbitArea G basis) g = c x at hg
  have hFlat := h x
  rw [← hf, ← hg] at hFlat
  let K := max 1 (torusFillingPoincareConstant basis)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hNear := (quotientLiftedIndicatorFlatDist_comparison f g).2.trans_lt
    ((mul_comm K _).trans_lt ((lt_div_iff₀ hK).mp hFlat))
  obtain ⟨g', hg', hClose⟩ := exists_close_indicator_orientations (torusOrbitArea G basis) f g hNear
  exact ⟨f, g', hf, hg'.trans hg, hClose⟩

end MinMax.FlatTorus
