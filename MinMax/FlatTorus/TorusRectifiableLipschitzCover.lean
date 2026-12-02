import MinMax.FlatTorus.TorusEmbeddedGraphCover
import MinMax.FlatTorus.TorusRectifiableCountableCover
import MinMax.VolumeSpectrum.ZeroSpeedHausdorffImage

/-! # Covering an arbitrary Lipschitz torus path by embedded arcs -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The length-null image of stationary differentiable parameters also
accounts for all parameters where the chosen plane-path velocity vanishes. -/
theorem hausdorffMeasure_image_planePathVelocity_zero_eq_zero_of_deriv_image_null
    (F : C(I, Plane)) {K : NNReal} (hF : LipschitzWith K F)
    (hZero : (μH[1] : Measure Plane)
      (pathExtension F '' {t ∈ Icc (0 : ℝ) 1 | HasDerivAt (pathExtension F) 0 t}) = 0) :
    (μH[1] : Measure Plane) (pathExtension F '' {t ∈ Icc (0 : ℝ) 1 | planePathVelocity F t = 0}) = 0 := by
  let q := pathExtension F
  let N := {t : ℝ | ¬ HasDerivAt q (planePathVelocity F t) t}
  let Z := {t ∈ Icc (0 : ℝ) 1 | HasDerivAt q 0 t}
  have hN : (volume : Measure ℝ) N = 0 := ae_iff.mp (ae_hasDerivAt_planePathVelocity hF)
  have hImageN : (μH[1] : Measure Plane) (q '' N) = 0 := by
    have h := (lipschitzWith_pathExtension hF).hausdorffMeasure_image_le (d := 1) zero_le_one N
    rw [hausdorffMeasure_real, hN, mul_zero] at h
    exact le_antisymm h bot_le
  refine measure_mono_null (t := (q '' Z) ∪ (q '' N)) ?_ (measure_union_null hZero hImageN)
  rintro _ ⟨t, ht, rfl⟩
  by_cases hd : HasDerivAt q (planePathVelocity F t) t
  · left
    exact mem_image_of_mem q ⟨ht.1, ht.2 ▸ hd⟩
  · exact Or.inr (mem_image_of_mem q hd)

/-- The graph cover of the nonzero-speed part of a lift gives an
embedded-arc cover of the projected path whenever its stationary image
has length zero. -/
theorem torusArcRectifiableCarrier_range_of_stationary_lift_image_null
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ)
    (hNull : let F := liftTorusPath basis x γ hx
      (μH[1] : Measure Plane) (pathExtension F '' {t ∈ Icc (0 : ℝ) 1 | planePathVelocity F t = 0}) = 0) :
    TorusArcRectifiableCarrier (range γ) := by
  let F := liftTorusPath basis x γ hx
  let π (p : Plane) := (p : Torus basis)
  let E := {t ∈ Icc (0 : ℝ) 1 | planePathVelocity F t = 0}
  let D := pathExtension F '' E
  obtain ⟨α, hα⟩ := exists_embeddedTorusArc_cover_of_nonzero_planePathVelocity basis F
    (lipschitzWith_liftTorusPath basis x γ hx hγ)
  have hD : (μH[1] : Measure Plane) D = 0 := hNull
  have hπD : (μH[1] : Measure (Torus basis)) (π '' D) = 0 := by
    have h := (lipschitzWith_torusProjection basis).hausdorffMeasure_image_le (d := 1) zero_le_one D
    exact le_antisymm (h.trans_eq (by simp [hD])) bot_le
  refine ⟨α, measure_mono_null ?_ hπD⟩
  rintro _ ⟨⟨u, rfl⟩, hu⟩
  have hAt : pathExtension F (u : ℝ) = F u := congrArg F (projIcc_of_mem zero_le_one u.property)
  have hπu : π (pathExtension F (u : ℝ)) = γ u := by
    rw [hAt]
    exact congrFun (liftTorusPath_lifts basis x γ hx) u
  have hVel : planePathVelocity F (u : ℝ) = 0 := by
    by_contra h
    exact hu (hπu ▸ hα (u : ℝ) h)
  exact ⟨_, ⟨(u : ℝ), ⟨u.property, hVel⟩, rfl⟩, hπu⟩

/-- Every Lipschitz torus path has an embedded-arc cover of its trace
up to a set of zero Hausdorff length. -/
theorem torusArcRectifiableCarrier_range_of_lipschitzPath
    {a b : Torus basis} (γ : Path a b) {K : NNReal} (hγ : LipschitzWith K γ) :
    TorusArcRectifiableCarrier (range γ) := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective a
  let F := liftTorusPath basis x γ hx
  have hF : LipschitzWith K F := lipschitzWith_liftTorusPath basis x γ hx hγ
  exact torusArcRectifiableCarrier_range_of_stationary_lift_image_null x γ hx hγ
    (hausdorffMeasure_image_planePathVelocity_zero_eq_zero_of_deriv_image_null F hF
      (hausdorffMeasure_image_hasDerivAt_zero (lipschitzWith_pathExtension hF)))

/-- A countable cover by arbitrary Lipschitz torus paths gives an embedded
arc cover after a Hausdorff-null set is discarded. -/
theorem TorusArcRectifiableCarrier.of_ae_countable_lipschitz_paths
    {S : Set (Torus basis)} (a b : ℕ → Torus basis) (γ : ∀ n, Path (a n) (b n))
    (K : ℕ → NNReal) (hγ : ∀ n, LipschitzWith (K n) (γ n))
    (hNull : (μH[1] : Measure (Torus basis)) (S \ ⋃ n, range (γ n)) = 0) :
    TorusArcRectifiableCarrier S :=
  TorusArcRectifiableCarrier.of_ae_countable_cover (fun n => range (γ n))
    (fun n => torusArcRectifiableCarrier_range_of_lipschitzPath (γ n) (hγ n)) hNull

end MinMax.FlatTorus
