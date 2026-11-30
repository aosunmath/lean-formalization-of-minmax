import MinMax.VolumeSpectrum.IndicatorCover
import MinMax.VolumeSpectrum.IsometricOrbitMetric

/-! # The minimum filling distance on complement classes -/

namespace MinMax.IndicatorFilling

open MeasureTheory

variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]

@[instance_reducible]
private noncomputable def complementMulAction : MulAction (Multiplicative (ZMod 2)) (IndicatorFilling μ) where
  smul a f := a.toAdd +ᵥ f
  one_smul f := zero_vadd (ZMod 2) f
  mul_smul a b f := add_vadd a.toAdd b.toAdd f

private theorem isometry_complementMulAction (a : Multiplicative (ZMod 2)) :
    letI := complementMulAction μ
    Isometry (fun f : IndicatorFilling μ => a • f) := by
  let _ := complementMulAction μ
  change Isometry (fun f : IndicatorFilling μ => a.toAdd +ᵥ f)
  by_cases h : a.toAdd = 0
  · simp only [h, zero_vadd]
    exact isometry_id
  · simpa only [vadd_eq_complement_of_ne_zero μ h] using isometry_complement μ

/-- Complement classes carry the minimum of the two oriented filling
distances, with the usual quotient topology. -/
@[instance_reducible]
noncomputable def l1ClassMetric : MetricSpace (ComplementQuotient μ) := by
  let _ := complementMulAction μ
  exact orbitQuotientMetric (Multiplicative (ZMod 2)) (IndicatorFilling μ) (isometry_complementMulAction μ)

/-- The minimum distance is attained by one of the two orientations. -/
theorem l1ClassDist_project (f g : IndicatorFilling μ) :
    letI := l1ClassMetric μ
    dist (project μ f) (project μ g) = min (dist f g) (dist f (complement μ g)) := by
  let _ := complementMulAction μ
  let H := Multiplicative (ZMod 2)
  change orbitRepresentativeDist H (IndicatorFilling μ) f g = _
  apply le_antisymm
  · apply le_min
    · simpa only [one_smul] using orbitRepresentativeDist_le H (IndicatorFilling μ) f g 1
    · have h := orbitRepresentativeDist_le H (IndicatorFilling μ) f g (Multiplicative.ofAdd 1)
      change orbitRepresentativeDist H (IndicatorFilling μ) f g ≤ dist f ((1 : ZMod 2) +ᵥ g) at h
      rwa [vadd_eq_complement_of_ne_zero μ (by decide : (1 : ZMod 2) ≠ 0) g] at h
  · obtain ⟨a, ha⟩ := exists_orbitRepresentativeDist_eq H (IndicatorFilling μ) f g
    rw [ha]
    change min (dist f g) (dist f (complement μ g)) ≤ dist f (a.toAdd +ᵥ g)
    by_cases h : a.toAdd = 0
    · rw [h, zero_vadd]
      exact min_le_left _ _
    · rw [vadd_eq_complement_of_ne_zero μ h g]
      exact min_le_right _ _

end MinMax.IndicatorFilling
