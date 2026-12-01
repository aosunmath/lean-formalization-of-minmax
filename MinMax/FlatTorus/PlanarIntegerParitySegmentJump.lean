import MinMax.FlatTorus.LoopMeasureEvaluation
import MinMax.FlatTorus.PlanarJordanCrossing
import MinMax.FlatTorus.PlanarLocalDensity
import MinMax.FlatTorus.PlanarTriangleFilling
import MinMax.VolumeSpectrum.GraphBoundary
import MinMax.VolumeSpectrum.IntegralDensityParity

/-!
# Integer and mod-two jumps across a planar segment

This file identifies an integer-valued density whose local distributional
boundary is a constant multiple of a horizontal segment.  It then computes
the boundary and mass measure after reducing the density modulo two.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology unitInterval
open scoped ENNReal Interval NNReal

/-- Standard product coordinates on the Euclidean plane. -/
noncomputable def horizontalProductCoordinates : (ℝ × ℝ) ≃L[ℝ] Plane :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    (LinearEquiv.piFinTwo ℝ fun _ => ℝ)).symm.toContinuousLinearEquiv

@[simp] theorem horizontalProductCoordinates_apply (p : ℝ × ℝ) :
    horizontalProductCoordinates p 0 = p.1 ∧ horizontalProductCoordinates p 1 = p.2 := by
  simp [horizontalProductCoordinates, LinearEquiv.piFinTwo]

@[simp] theorem horizontalProductCoordinates_fst (p : ℝ × ℝ) :
    horizontalProductCoordinates p 0 = p.1 :=
  (horizontalProductCoordinates_apply p).1

@[simp] theorem horizontalProductCoordinates_snd (p : ℝ × ℝ) :
    horizontalProductCoordinates p 1 = p.2 :=
  (horizontalProductCoordinates_apply p).2

@[simp] theorem horizontalProductCoordinates_horizontal :
    horizontalProductCoordinates (1, 0) = coordinateVector 0 := by
  ext i
  fin_cases i <;> simp [horizontalProductCoordinates, LinearEquiv.piFinTwo, coordinateVector]

@[simp] theorem horizontalProductCoordinates_vertical :
    horizontalProductCoordinates (0, 1) = coordinateVector 1 := by
  ext i
  fin_cases i <;> simp [horizontalProductCoordinates, LinearEquiv.piFinTwo, coordinateVector]

theorem measurePreserving_horizontalProductCoordinates :
    MeasurePreserving horizontalProductCoordinates
      (volume : Measure (ℝ × ℝ)) (volume : Measure Plane) := by
  let e : (ℝ × ℝ) ≃ᵐ Plane :=
    (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  exact (PiLp.volume_preserving_toLp (ι := Fin 2)).comp
    (volume_preserving_piFinTwo (fun _ => ℝ)).symm

/-- The point with coordinates `(x,y)` in the standard oriented plane. -/
noncomputable def horizontalPoint (x y : ℝ) : Plane :=
  horizontalProductCoordinates (x, y)

@[simp] theorem horizontalPoint_apply_zero (x y : ℝ) : horizontalPoint x y 0 = x := by
  simp [horizontalPoint]

@[simp] theorem horizontalPoint_apply_one (x y : ℝ) : horizontalPoint x y 1 = y := by
  simp [horizontalPoint]

/-- Evaluation of a one-form on the left-to-right horizontal segment. -/
noncomputable def horizontalSegmentEval (a b t : ℝ)
    (ω : Plane → Plane →L[ℝ] ℝ) : ℝ :=
  ∫ x in a..b, ω (horizontalPoint x t) (coordinateVector 0)

private noncomputable def horizontalStepWeight (t below above : ℝ) (p : Plane) : ℝ :=
  if p 1 < t then below else above

private theorem planarExteriorDerivativeCoefficient_eq_zero_of_notMem_tsupport
    {ω : Plane → Plane →L[ℝ] ℝ} {p : Plane} (hp : p ∉ tsupport ω) :
    planarExteriorDerivativeCoefficient ω p = 0 := by
  rw [planarExteriorDerivativeCoefficient,
    (notMem_tsupport_iff_eventuallyEq.mp hp).fderiv_eq]
  simp

private theorem horizontalPoint_mem_rectangle_iff
    (a b c d x y : ℝ) :
    horizontalPoint x y ∈ planarOpenRectangle a b c d ↔
      a < x ∧ x < b ∧ c < y ∧ y < d := by
  simp [planarOpenRectangle]

/- The local Stokes calculation used by both the integer and parity results. -/
set_option maxHeartbeats 1600000 in
theorem integral_mul_planarCurl_eq_horizontalSegment_of_ae_constants
    {f : Plane → ℝ} (_hf : Integrable f volume)
    {a b c d t below above : ℝ} (hab : a < b) (hct : c < t) (_htd : t < d)
    (hBelow : ∀ᵐ p ∂(volume : Measure Plane).restrict
      (planarOpenRectangle a b c t), f p = below)
    (hAbove : ∀ᵐ p ∂(volume : Measure Plane).restrict
      (planarOpenRectangle a b t d), f p = above)
    (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω)
    (hωs : tsupport ω ⊆ planarOpenRectangle a b c d) :
    (∫ p, f p * planarExteriorDerivativeCoefficient ω p) =
      (above - below) * horizontalSegmentEval a b t ω := by
  let g : ℝ → ℝ := fun _ => t
  let G : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := graphShear g measurable_const
  let E := horizontalProductCoordinates
  let e : (ℝ × ℝ) ≃ᵐ Plane := G.trans E.toHomeomorph.toMeasurableEquiv
  let H : ℝ × ℝ → Plane := fun z => horizontalPoint z.1 (z.2 + t)
  have heH (z : ℝ × ℝ) : e z = H z := rfl
  have hEmp : MeasurePreserving E (volume : Measure (ℝ × ℝ)) volume :=
    measurePreserving_horizontalProductCoordinates
  have hGmp : MeasurePreserving G (volume : Measure (ℝ × ℝ)) volume :=
    measurePreserving_graphShear g measurable_const
  have hemp : MeasurePreserving e (volume : Measure (ℝ × ℝ)) volume := hEmp.comp hGmp
  have hHcont : ContDiff ℝ 2 H := by
    exact E.contDiff.comp
      (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  have hHf (z v : ℝ × ℝ) : fderiv ℝ H z v = E v := by
    have hg : DifferentiableAt ℝ g z.1 := differentiableAt_const _
    have hG := fderiv_graphShear (g := g) measurable_const hg v
    have hGc : DifferentiableAt ℝ G z :=
      (contDiffAt_graphShear (g := g) measurable_const contDiffAt_const).differentiableAt
        (by norm_num)
    have hcomp := E.hasFDerivAt.comp z hGc.hasFDerivAt
    rw [show H = E ∘ G from rfl, hcomp.fderiv]
    change E (fderiv ℝ G z v) = E v
    rw [hG]
    simp [g]
  let A : ℝ × ℝ → ℝ := pulledBackFormComponent H ω (1, 0)
  let B : ℝ × ℝ → ℝ := pulledBackFormComponent H ω (0, 1)
  have hA (z : ℝ × ℝ) : ContDiffAt ℝ 1 A z :=
    contDiffAt_pulledBackFormComponent (hHcont.contDiffAt) (hω.contDiffAt) (1, 0)
  have hB (z : ℝ × ℝ) : ContDiffAt ℝ 1 B z :=
    contDiffAt_pulledBackFormComponent (hHcont.contDiffAt) (hω.contDiffAt) (0, 1)
  have hCurl (z : ℝ × ℝ) :
      planeExteriorDerivative A B z = planarExteriorDerivativeCoefficient ω (H z) := by
    rw [planeExteriorDerivative_pulledBackForm (hHcont.contDiffAt) (hω.contDiffAt)]
    simp only [hHf, E, horizontalProductCoordinates_horizontal,
      horizontalProductCoordinates_vertical, planarExteriorDerivativeCoefficient]
  let T : ℝ := max (t - c) (d - t)
  have hT : 0 < T := lt_of_lt_of_le (sub_pos.mpr hct) (le_max_left _ _)
  have hBottom : t - T ≤ c := by
    have := le_max_left (t - c) (d - t)
    dsimp [T]
    linarith
  have hTop : d ≤ t + T := by
    have := le_max_right (t - c) (d - t)
    dsimp [T]
    linarith
  have hzero (z : ℝ × ℝ) (hz : H z ∉ planarOpenRectangle a b c d) : ω (H z) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hmem => hz (hωs hmem))
  have hHor (x : ℝ) (hx : x ∈ Icc a b) : A (x, -T) = 0 ∧ A (x, T) = 0 := by
    constructor
    · have hout : H (x, -T) ∉ planarOpenRectangle a b c d := by
        rw [horizontalPoint_mem_rectangle_iff]
        intro h
        linarith [h.2.2.1, hBottom]
      simp [A, pulledBackFormComponent, hzero _ hout]
    · have hout : H (x, T) ∉ planarOpenRectangle a b c d := by
        rw [horizontalPoint_mem_rectangle_iff]
        intro h
        linarith [h.2.2.2, hTop]
      simp [A, pulledBackFormComponent, hzero _ hout]
  have hVert (y : ℝ) (hy : y ∈ Icc (-T) T) : B (a, y) = 0 ∧ B (b, y) = 0 := by
    constructor
    · have hout : H (a, y) ∉ planarOpenRectangle a b c d := by
        rw [horizontalPoint_mem_rectangle_iff]
        exact fun h => (lt_irrefl a h.1)
      simp [B, pulledBackFormComponent, hzero _ hout]
    · have hout : H (b, y) ∉ planarOpenRectangle a b c d := by
        rw [horizontalPoint_mem_rectangle_iff]
        exact fun h => (lt_irrefl b h.2.1)
      simp [B, pulledBackFormComponent, hzero _ hout]
  have hBelow' : ∀ᵐ p ∂(volume : Measure Plane),
      p ∈ planarOpenRectangle a b c t → f p = below :=
    (ae_restrict_iff' (isOpen_planarOpenRectangle _ _ _ _).measurableSet).mp hBelow
  have hAbove' : ∀ᵐ p ∂(volume : Measure Plane),
      p ∈ planarOpenRectangle a b t d → f p = above :=
    (ae_restrict_iff' (isOpen_planarOpenRectangle _ _ _ _).measurableSet).mp hAbove
  have hPullBelow : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
      H z ∈ planarOpenRectangle a b c t → f (H z) = below := by
    simpa only [heH] using hemp.quasiMeasurePreserving.ae hBelow'
  have hPullAbove : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
      H z ∈ planarOpenRectangle a b t d → f (H z) = above := by
    simpa only [heH] using hemp.quasiMeasurePreserving.ae hAbove'
  have hLine : ∀ᵐ z : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), z.2 ≠ 0 := by
    rw [ae_iff]
    have heq : {z : ℝ × ℝ | ¬z.2 ≠ 0} = univ ×ˢ {(0 : ℝ)} := by
      ext z
      simp
    rw [heq]
    change ((volume : Measure ℝ).prod volume) (univ ×ˢ {(0 : ℝ)}) = 0
    simp
  have hReplace : (fun z => f (H z) * planarExteriorDerivativeCoefficient ω (H z)) =ᵐ[
      (volume : Measure (ℝ × ℝ))]
      fun z => horizontalStepWeight t below above (H z) *
        planarExteriorDerivativeCoefficient ω (H z) := by
    filter_upwards [hPullBelow, hPullAbove, hLine] with z hzBelow hzAbove hzLine
    by_cases hzQ : H z ∈ planarOpenRectangle a b c d
    · rw [horizontalPoint_mem_rectangle_iff] at hzQ
      by_cases hy : z.2 < 0
      · have hLower : H z ∈ planarOpenRectangle a b c t := by
          rw [horizontalPoint_mem_rectangle_iff]
          exact ⟨hzQ.1, hzQ.2.1, hzQ.2.2.1, by linarith⟩
        rw [hzBelow hLower]
        have htest : H z 1 < t := by simp [H]; linarith
        rw [horizontalStepWeight, ite_eq_left htest]
      · have hypos : 0 < z.2 := lt_of_le_of_ne (le_of_not_gt hy) hzLine.symm
        have hUpper : H z ∈ planarOpenRectangle a b t d := by
          rw [horizontalPoint_mem_rectangle_iff]
          exact ⟨hzQ.1, hzQ.2.1, by linarith, hzQ.2.2.2⟩
        rw [hzAbove hUpper]
        have htest : ¬H z 1 < t := by simp [H]; linarith
        rw [horizontalStepWeight, ite_eq_right htest]
    · have hnot : H z ∉ tsupport ω := fun hmem => hzQ (hωs hmem)
      rw [planarExteriorDerivativeCoefficient_eq_zero_of_notMem_tsupport hnot]
      simp
  have hSupport (z : ℝ × ℝ) (hz : z ∉ Icc (a, -T) (b, T)) :
      planeExteriorDerivative A B z = 0 := by
    rw [hCurl]
    apply planarExteriorDerivativeCoefficient_eq_zero_of_notMem_tsupport
    intro hmem
    have hq := hωs hmem
    rw [horizontalPoint_mem_rectangle_iff] at hq
    apply hz
    constructor
    · exact ⟨hq.1.le, by linarith [hq.2.2.1, hBottom]⟩
    · exact ⟨hq.2.1.le, by linarith [hq.2.2.2, hTop]⟩
  calc
    (∫ p, f p * planarExteriorDerivativeCoefficient ω p) =
        ∫ z, f (e z) * planarExteriorDerivativeCoefficient ω (e z) := by
          exact (hemp.integral_comp e.measurableEmbedding
            (fun p : Plane => f p * planarExteriorDerivativeCoefficient ω p)).symm
    _ = ∫ z, f (H z) * planarExteriorDerivativeCoefficient ω (H z) := by
          simp_rw [heH]
    _ = ∫ z, horizontalStepWeight t below above (H z) *
          planarExteriorDerivativeCoefficient ω (H z) := integral_congr_ae hReplace
    _ = ∫ z in Icc (a, -T) (b, T),
          horizontalStepWeight t below above (H z) * planeExteriorDerivative A B z := by
          rw [← integral_indicator measurableSet_Icc]
          apply integral_congr_ae
          filter_upwards with z
          by_cases hz : z ∈ Icc (a, -T) (b, T)
          · rw [indicator_of_mem hz, hCurl]
          · rw [indicator_of_notMem hz, ← hCurl, hSupport z hz]
            simp
    _ = (above - below) * ∫ x in a..b, A (x, 0) := by
          apply integral_weight_mul_planeExteriorDerivative_of_halfRectangles hab.le hT.le
            (fun z _ => hA z) (fun z _ => hB z) hHor hVert
          · intro z hz hzpos
            have htest : ¬H z 1 < t := by simp [H]; linarith
            rw [horizontalStepWeight, ite_eq_right htest]
          · intro z hz hzneg
            have htest : H z 1 < t := by simp [H]; linarith
            rw [horizontalStepWeight, ite_eq_left htest]
    _ = (above - below) * horizontalSegmentEval a b t ω := by
          congr 1
          apply intervalIntegral.integral_congr
          intro x hx
          simp [A, pulledBackFormComponent, hHf, E, H]

private theorem exists_ae_eq_const_on_open_off_horizontalSegment
    {u : Plane → ℝ} (hu : Integrable u volume)
    {a b t : ℝ} (hab : a ≤ b) {Ω Q : Set Plane} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩQ : Ω ⊆ Q) (hOff : ∀ x ∈ Icc a b, horizontalPoint x t ∉ Ω)
    {k : ℤ}
    (hBoundary : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → tsupport ω ⊆ Q →
      (∫ p, u p * planarExteriorDerivativeCoefficient ω p) =
        (k : ℝ) * horizontalSegmentEval a b t ω) :
    ∃ r : ℝ, ∀ᵐ p ∂(volume : Measure Plane).restrict Ω, u p = r := by
  apply exists_ae_eq_const_on_open_of_zero_planar_distributional_derivative hu hΩ hΩc
  intro ψ hψ hψs v
  obtain ⟨ℓ, hℓ⟩ := exists_exterior_contraction v
  let ω (p : Plane) : Plane →L[ℝ] ℝ := ψ p • ℓ
  have hω : ContDiff ℝ 1 ω := hψ.smul contDiff_const
  have hωs : tsupport ω ⊆ Ω := by
    apply Subset.trans _ hψs
    apply closure_mono
    intro p hp hψp
    exact hp (by simp [ω, hψp])
  have hD (p : Plane) :
      planarExteriorDerivativeCoefficient ω p = fderiv ℝ ψ p v := by
    have hd : fderiv ℝ ω p = (fderiv ℝ ψ p).smulRight ℓ :=
      ((hψ.differentiable one_ne_zero p).hasFDerivAt.smul_const ℓ).fderiv
    rw [planarExteriorDerivativeCoefficient, hd]
    exact hℓ (fderiv ℝ ψ p)
  simp_rw [← hD]
  rw [hBoundary ω hω (hωs.trans hΩQ)]
  have hLineZero (x : ℝ) (hx : x ∈ Icc a b) : ω (horizontalPoint x t) = 0 :=
    Function.notMem_support.mp fun hmem =>
      hOff x hx (hωs (subset_tsupport ω hmem))
  rw [horizontalSegmentEval]
  have hInt : (∫ x in a..b, ω (horizontalPoint x t) (coordinateVector 0)) =
      ∫ _x in a..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    change ω (horizontalPoint x t) (coordinateVector 0) = 0
    rw [hLineZero x (by simpa [uIcc_of_le hab] using hx), zero_apply]
  rw [hInt]
  simp

private theorem tsupport_planarProductCrossingForm_subset
    (φ A : ℝ → ℝ) :
    tsupport (planarProductCrossingForm φ A) ⊆
      {p : Plane | p 0 ∈ tsupport φ ∧ p 1 ∈ tsupport A} := by
  apply closure_minimal
  · intro p hp
    have hφp : φ (p 0) ≠ 0 := by
      intro hz
      apply hp
      simp [planarProductCrossingForm, hz]
    have hAp : A (p 1) ≠ 0 := by
      intro hz
      apply hp
      simp [planarProductCrossingForm, hz]
    exact ⟨subset_tsupport φ hφp, subset_tsupport A hAp⟩
  · exact ((isClosed_tsupport φ).preimage
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Plane →L[ℝ] ℝ).continuous).inter
      ((isClosed_tsupport A).preimage
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Plane →L[ℝ] ℝ).continuous)

set_option maxHeartbeats 1600000 in
/-- An integer-valued density with a local boundary equal to `k` times a
left-to-right horizontal segment is an integer step of height `k`.  In the
repository convention the upper value is the lower value plus `k`. -/
theorem exists_integer_step_of_horizontalSegment_boundary
    (u : Lp ℝ 1 (volume : Measure Plane))
    (huInt : ∀ᵐ p ∂(volume : Measure Plane), ∃ n : ℤ, u p = n)
    {a b c d t : ℝ} (hab : a < b) (hct : c < t) (htd : t < d) (k : ℤ)
    (hBoundary : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
      tsupport ω ⊆ planarOpenRectangle a b c d →
      (∫ p, u p * planarExteriorDerivativeCoefficient ω p) =
        (k : ℝ) * horizontalSegmentEval a b t ω) :
    ∃ m : ℤ,
      (∀ᵐ p ∂(volume : Measure Plane).restrict (planarOpenRectangle a b c t),
        u p = m) ∧
      (∀ᵐ p ∂(volume : Measure Plane).restrict (planarOpenRectangle a b t d),
        u p = m + k) := by
  let Q := planarOpenRectangle a b c d
  let L := planarOpenRectangle a b c t
  let U := planarOpenRectangle a b t d
  have hLQ : L ⊆ Q := by
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans htd⟩
  have hUQ : U ⊆ Q := by
    intro p hp
    exact ⟨hp.1, hp.2.1, hct.trans hp.2.2.1, hp.2.2.2⟩
  have hOffL (x : ℝ) (hx : x ∈ Icc a b) : horizontalPoint x t ∉ L := by
    rw [horizontalPoint_mem_rectangle_iff]
    exact fun h => lt_irrefl t h.2.2.2
  have hOffU (x : ℝ) (hx : x ∈ Icc a b) : horizontalPoint x t ∉ U := by
    rw [horizontalPoint_mem_rectangle_iff]
    exact fun h => lt_irrefl t h.2.2.1
  obtain ⟨r, hr⟩ := exists_ae_eq_const_on_open_off_horizontalSegment
    (L1.integrable_coeFn u) hab.le (isOpen_planarOpenRectangle _ _ _ _)
    (convex_planarOpenRectangle _ _ _ _).isPreconnected hLQ hOffL hBoundary
  obtain ⟨s, hs⟩ := exists_ae_eq_const_on_open_off_horizontalSegment
    (L1.integrable_coeFn u) hab.le (isOpen_planarOpenRectangle _ _ _ _)
    (convex_planarOpenRectangle _ _ _ _).isPreconnected hUQ hOffU hBoundary
  have hLpos : 0 < (volume : Measure Plane) L :=
    (isOpen_planarOpenRectangle _ _ _ _).measure_pos volume
      (nonempty_planarOpenRectangle hab hct)
  have hUne : (volume : Measure Plane).restrict U ≠ 0 := by
    intro hz
    have hzero := congrArg (fun μ : Measure Plane => μ univ) hz
    have hUpos : 0 < (volume : Measure Plane) U :=
      (isOpen_planarOpenRectangle _ _ _ _).measure_pos volume
        (nonempty_planarOpenRectangle hab htd)
    simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at hzero
    exact hUpos.ne' hzero
  have hLne : (volume : Measure Plane).restrict L ≠ 0 := by
    intro hz
    have hzero := congrArg (fun μ : Measure Plane => μ univ) hz
    simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at hzero
    exact hLpos.ne' hzero
  let _ : NeBot (ae ((volume : Measure Plane).restrict L)) := ae_neBot.mpr hLne
  have huIntL : ∀ᵐ p ∂(volume : Measure Plane).restrict L, ∃ n : ℤ, u p = n :=
    ae_mono Measure.restrict_le_self huInt
  obtain ⟨p, hpr, n, hpn⟩ := (hr.and huIntL).exists
  have hrn : r = (n : ℝ) := hpr.symm.trans hpn
  let _ : NeBot (ae ((volume : Measure Plane).restrict U)) := ae_neBot.mpr hUne
  have huIntU : ∀ᵐ p ∂(volume : Measure Plane).restrict U, ∃ j : ℤ, u p = j :=
    ae_mono Measure.restrict_le_self huInt
  obtain ⟨q, hqs, j, hqj⟩ := (hs.and huIntU).exists
  have hsj : s = (j : ℝ) := hqs.symm.trans hqj
  let x₀ := (a + b) / 2
  let rx := (b - a) / 3
  have hrx : 0 < rx := by dsimp [rx]; linarith
  let φb : ContDiffBump x₀ := ⟨rx / 2, rx, by positivity, by linarith [hrx]⟩
  let φ : ℝ → ℝ := φb.normed (volume : Measure ℝ)
  let ry := min (t - c) (d - t) / 2
  have hry : 0 < ry := by dsimp [ry]; positivity
  let Ab : ContDiffBump t := ⟨ry / 2, ry, by positivity, by linarith [hry]⟩
  let A : ℝ → ℝ := Ab
  let ω := planarProductCrossingForm φ A
  have hφ : ContDiff ℝ 1 φ := φb.contDiff_normed
  have hA : ContDiff ℝ 1 A := Ab.contDiff
  have hφt : tsupport φ ⊆ Ioo a b := by
    rw [show tsupport φ = Metric.closedBall x₀ rx from φb.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    dsimp [x₀, rx] at hx ⊢
    constructor <;> linarith [le_abs_self (x - (a + b) / 2), neg_abs_le (x - (a + b) / 2)]
  have hAt : tsupport A ⊆ Ioo c d := by
    rw [show tsupport A = Metric.closedBall t ry from Ab.tsupport_eq]
    intro y hy
    rw [Metric.mem_closedBall, Real.dist_eq] at hy
    dsimp [ry] at hy ⊢
    have h₁ := min_le_left (t - c) (d - t)
    have h₂ := min_le_right (t - c) (d - t)
    constructor <;> linarith [le_abs_self (y - t), neg_abs_le (y - t)]
  have hωs : tsupport ω ⊆ Q := by
    intro p hp
    obtain ⟨hpx, hpy⟩ := tsupport_planarProductCrossingForm_subset φ A hp
    exact ⟨(hφt hpx).1, (hφt hpx).2, (hAt hpy).1, (hAt hpy).2⟩
  have hAone : A t = 1 := Ab.one_of_mem_closedBall (Metric.mem_closedBall_self Ab.rIn_pos.le)
  have hφInt : (∫ x in a..b, φ x) = 1 := by
    rw [intervalIntegral.integral_of_le hab.le,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact φb.integral_normed
    · intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun hmem =>
        hx ⟨(hφt hmem).1, (hφt hmem).2.le⟩)
  have hωEval : horizontalSegmentEval a b t ω = 1 := by
    rw [horizontalSegmentEval]
    calc
      (∫ x in a..b, ω (horizontalPoint x t) (coordinateVector 0)) =
          ∫ x in a..b, φ x := by
            apply intervalIntegral.integral_congr
            intro x hx
            simp [ω, planarProductCrossingForm_apply, hAone, coordinateVector]
      _ = 1 := hφInt
  have hStep := integral_mul_planarCurl_eq_horizontalSegment_of_ae_constants
    (L1.integrable_coeFn u) hab hct htd hr hs ω
    (contDiff_planarProductCrossingForm hφ hA) hωs
  have hGiven := hBoundary ω (contDiff_planarProductCrossingForm hφ hA) hωs
  rw [hωEval, mul_one] at hStep hGiven
  have hdiff : (j : ℝ) - (n : ℝ) = (k : ℝ) := by
    rw [← hsj, ← hrn, ← hStep]
    exact hGiven
  have hjsub : j - n = k := by exact_mod_cast hdiff
  have hj : j = n + k := by omega
  refine ⟨n, ?_, ?_⟩
  · filter_upwards [hr] with p hp
    exact hp.trans hrn
  · filter_upwards [hs] with p hp
    calc
      u p = s := hp
      _ = (j : ℝ) := hsj
      _ = (n : ℝ) + (k : ℝ) := by rw [hj, Int.cast_add]

/-- The signed coefficient left after reducing the two integer side values
modulo two. -/
def integerSegmentParityCoefficient (m k : ℤ) : ℝ :=
  (((m + k) % 2 : ℤ) : ℝ) - (((m % 2 : ℤ) : ℝ))

theorem integerSegmentParityCoefficient_eq_zero_of_even {m k : ℤ} (hk : Even k) :
    integerSegmentParityCoefficient m k = 0 := by
  obtain ⟨q, rfl⟩ := hk
  have hmod : (m + (q + q)) % 2 = m % 2 := by omega
  simp [integerSegmentParityCoefficient, hmod]

theorem integerSegmentParityCoefficient_eq_one_sub_two_mul_of_odd
    {m k : ℤ} (hk : Odd k) :
    integerSegmentParityCoefficient m k = 1 - 2 * ((m % 2 : ℤ) : ℝ) := by
  obtain ⟨q, rfl⟩ := hk
  have hmod : (m + (2 * q + 1)) % 2 = 1 - m % 2 := by omega
  rw [integerSegmentParityCoefficient, hmod]
  push_cast
  ring

theorem abs_integerSegmentParityCoefficient_eq_one_of_odd
    {m k : ℤ} (hk : Odd k) : |integerSegmentParityCoefficient m k| = 1 := by
  rw [integerSegmentParityCoefficient_eq_one_sub_two_mul_of_odd hk]
  rcases Int.emod_two_eq_zero_or_one m with hm | hm <;> rw [hm] <;> norm_num

set_option maxHeartbeats 1600000 in
/-- The parity density has the difference of the two side parities as its
complete local boundary coefficient.  This includes the original integer
step identification in the returned data. -/
theorem exists_integer_step_and_densityParity_boundary
    (u : Lp ℝ 1 (volume : Measure Plane))
    (huInt : ∀ᵐ p ∂(volume : Measure Plane), ∃ n : ℤ, u p = n)
    {a b c d t : ℝ} (hab : a < b) (hct : c < t) (htd : t < d) (k : ℤ)
    (hBoundary : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
      tsupport ω ⊆ planarOpenRectangle a b c d →
      (∫ p, u p * planarExteriorDerivativeCoefficient ω p) =
        (k : ℝ) * horizontalSegmentEval a b t ω) :
    ∃ m : ℤ,
      (∀ᵐ p ∂(volume : Measure Plane).restrict (planarOpenRectangle a b c t),
        u p = m) ∧
      (∀ᵐ p ∂(volume : Measure Plane).restrict (planarOpenRectangle a b t d),
        u p = m + k) ∧
      (∀ᵐ p ∂(volume : Measure Plane).restrict (planarOpenRectangle a b c t),
        densityParity u p = ((m % 2 : ℤ) : ℝ)) ∧
      (∀ᵐ p ∂(volume : Measure Plane).restrict (planarOpenRectangle a b t d),
        densityParity u p = (((m + k) % 2 : ℤ) : ℝ)) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
        tsupport ω ⊆ planarOpenRectangle a b c d →
        (∫ p, densityParity u p * planarExteriorDerivativeCoefficient ω p) =
          integerSegmentParityCoefficient m k * horizontalSegmentEval a b t ω := by
  obtain ⟨m, hmL, hmU⟩ :=
    exists_integer_step_of_horizontalSegment_boundary u huInt hab hct htd k hBoundary
  have hpL : ∀ᵐ p ∂(volume : Measure Plane).restrict (planarOpenRectangle a b c t),
      densityParity u p = ((m % 2 : ℤ) : ℝ) := by
    have hp : ∀ᵐ p ∂(volume : Measure Plane).restrict (planarOpenRectangle a b c t),
        densityParity u p = densityParityValue (u p) :=
      ae_mono Measure.restrict_le_self (coeFn_densityParity u)
    filter_upwards [hp, hmL] with p hpar hu
    rw [hpar, hu, densityParityValue_intCast]
  have hpU : ∀ᵐ p ∂(volume : Measure Plane).restrict (planarOpenRectangle a b t d),
      densityParity u p = (((m + k) % 2 : ℤ) : ℝ) := by
    have hp : ∀ᵐ p ∂(volume : Measure Plane).restrict (planarOpenRectangle a b t d),
        densityParity u p = densityParityValue (u p) :=
      ae_mono Measure.restrict_le_self (coeFn_densityParity u)
    filter_upwards [hp, hmU] with p hpar hu
    rw [hpar, hu, ← Int.cast_add, densityParityValue_intCast]
  refine ⟨m, hmL, hmU, hpL, hpU, ?_⟩
  intro ω hω hωs
  simpa only [integerSegmentParityCoefficient] using
    integral_mul_planarCurl_eq_horizontalSegment_of_ae_constants
      (L1.integrable_coeFn (densityParity u)) hab hct htd hpL hpU ω hω hωs

/-- The canonical parametrized horizontal segment. -/
noncomputable def horizontalSegmentPath (a b t : ℝ) : C(I, Plane) :=
  Path.segment (horizontalPoint a t) (horizontalPoint b t)

theorem lipschitzWith_horizontalSegmentPath (a b t : ℝ) :
    LipschitzWith (nndist (horizontalPoint a t) (horizontalPoint b t))
      (horizontalSegmentPath a b t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [show dist x y = dist (x : ℝ) (y : ℝ) from rfl]
  simp [horizontalSegmentPath, Path.segment_apply, dist_lineMap_lineMap, mul_comm]

private theorem horizontalSegment_endpoint_sub (a b t : ℝ) :
    horizontalPoint b t - horizontalPoint a t =
      (b - a) • coordinateVector 0 := by
  ext i
  fin_cases i <;> simp [coordinateVector]

/-- Velocity integration along the canonical segment is the coordinate
line integral used in the local boundary formula. -/
theorem planePathOneFormEval_horizontalSegment (a b t : ℝ)
    (ω : Plane → Plane →L[ℝ] ℝ) :
    planePathOneFormEval (horizontalSegmentPath a b t) ω =
      horizontalSegmentEval a b t ω := by
  let F := horizontalSegmentPath a b t
  let p := horizontalPoint a t
  let q := horizontalPoint b t
  let v := q - p
  have hF := lipschitzWith_horizontalSegmentPath a b t
  have hVel : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1),
      planePathVelocity F s = v := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_mono Measure.restrict_le_self (ae_hasDerivAt_planePathVelocity hF),
      ae_restrict_mem measurableSet_Ioo] with s hsDer hs
    have hLine : HasDerivAt (fun r : ℝ => AffineMap.lineMap p q r) v s := by
      simpa [AffineMap.lineMap_apply, v] using
        ((hasDerivAt_id s).smul_const (q - p)).const_add p
    have hEq : pathExtension F =ᶠ[𝓝 s] fun r : ℝ => AffineMap.lineMap p q r := by
      filter_upwards [(isOpen_Ioo.mem_nhds hs)] with r hr
      simp [pathExtension, F, horizontalSegmentPath, p, q,
        projIcc_of_mem zero_le_one ⟨hr.1.le, hr.2.le⟩]
    exact hsDer.unique (hLine.congr_of_eventuallyEq hEq)
  rw [planePathOneFormEval]
  have hIntegral :
      (∫ s in Ioc (0 : ℝ) 1,
          ω (F (projIcc 0 1 zero_le_one s)) (planePathVelocity F s)) =
        ∫ s in (0 : ℝ)..1,
          (b - a) * ω (horizontalPoint (a + (b - a) * s) t) (coordinateVector 0) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hVel] with s hs hvs
    rw [hvs]
    have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hpoint : F (projIcc 0 1 zero_le_one s) =
        horizontalPoint (a + (b - a) * s) t := by
      simp [F, horizontalSegmentPath, AffineMap.lineMap_apply,
        projIcc_of_mem zero_le_one hsIcc, horizontalPoint]
      ext i
      fin_cases i
      · simp [horizontalProductCoordinates, LinearEquiv.piFinTwo]
        ring
      · simp [horizontalProductCoordinates, LinearEquiv.piFinTwo]
    have hv : v = (b - a) • coordinateVector 0 := by
      simpa [v, p, q] using horizontalSegment_endpoint_sub a b t
    rw [hpoint, hv]
    simp
  rw [hIntegral, horizontalSegmentEval]
  simpa [smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
      (fun x => ω (horizontalPoint x t) (coordinateVector 0)) (b - a) a)

/-- The parity boundary current carried by the segment. -/
noncomputable def integerSegmentParityCurrent (m k : ℤ) (a b t : ℝ) :
    VectorMeasure Plane Plane :=
  integerSegmentParityCoefficient m k • planePathVectorMeasure (horizontalSegmentPath a b t)

/-- Pairing the parity current with a bounded continuous one-form gives the
same signed horizontal line integral as the local distributional formula. -/
theorem vectorMeasureOneFormEval_integerSegmentParityCurrent
    (m k : ℤ) (a b t : ℝ) {ω : Plane → Plane →L[ℝ] ℝ}
    (hω : Continuous ω) {A : ℝ} (hA : ∀ x, ‖ω x‖ ≤ A) :
    vectorMeasureOneFormEval (integerSegmentParityCurrent m k a b t) ω =
      integerSegmentParityCoefficient m k * horizontalSegmentEval a b t ω := by
  have hCoordinate (c : ℝ) (U : VectorMeasure Plane Plane) (i : Fin 2) :
      vectorMeasureCoordinate (c • U) i = c • vectorMeasureCoordinate U i := by
    apply VectorMeasure.ext
    intro s _
    simp only [vectorMeasureCoordinate_apply, smul_apply, PiLp.smul_apply]
  have hSmul (c : ℝ) (U : VectorMeasure Plane Plane) :
      vectorMeasureOneFormEval (c • U) ω = c * vectorMeasureOneFormEval U ω := by
    simp only [vectorMeasureOneFormEval, hCoordinate,
      VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, mul_add]
  rw [integerSegmentParityCurrent, hSmul,
    vectorMeasureOneFormEval_planePath (lipschitzWith_horizontalSegmentPath a b t) hω hA,
    planePathOneFormEval_horizontalSegment]

theorem horizontalPoint_ne_of_lt {a b t : ℝ} (hab : a < b) :
    horizontalPoint a t ≠ horizontalPoint b t := by
  intro h
  have := congrArg (fun p : Plane => p 0) h
  have heq : a = b := by simpa using this
  exact hab.ne heq

theorem injOn_horizontalSegmentPath {a b t : ℝ} (hab : a < b) :
    InjOn (horizontalSegmentPath a b t) {s : I | 0 < s.val ∧ s.val < 1} :=
  (Path.segment_injective_of_ne (horizontalPoint_ne_of_lt hab)).injOn

/-- For an even jump the parity current vanishes, including the zero-jump case. -/
theorem integerSegmentParityCurrent_eq_zero_of_even
    {m k : ℤ} (hk : Even k) (a b t : ℝ) :
    integerSegmentParityCurrent m k a b t = 0 := by
  rw [integerSegmentParityCurrent,
    integerSegmentParityCoefficient_eq_zero_of_even hk]
  change (0 : ℝ) • planePathVectorMeasure (horizontalSegmentPath a b t) =
    (0 : VectorMeasure Plane Plane)
  apply VectorMeasure.ext
  intro s hs
  simp

/-- For an odd jump the variation is exactly one-dimensional Hausdorff
measure on the geometric segment; no multiplicative normalization remains. -/
theorem variation_integerSegmentParityCurrent_of_odd
    {m k : ℤ} (hk : Odd k) {a b t : ℝ} (hab : a < b) :
    (integerSegmentParityCurrent m k a b t).variation =
      (μH[1] : Measure Plane).restrict
        (segment ℝ (horizontalPoint a t) (horizontalPoint b t)) := by
  rw [integerSegmentParityCurrent, VectorMeasure.variation_smul]
  have hnorm : ‖integerSegmentParityCoefficient m k‖₊ = 1 := by
    apply NNReal.eq
    rw [coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs,
      abs_integerSegmentParityCoefficient_eq_one_of_odd hk]
  rw [hnorm, one_smul,
    variation_planePathVectorMeasure_eq_hausdorffMeasure
      (lipschitzWith_horizontalSegmentPath a b t) (injOn_horizontalSegmentPath hab)]
  congr 1
  simp [horizontalSegmentPath]

/-- Consequently the odd parity current has total mass equal to the
Hausdorff length, equivalently the endpoint distance. -/
theorem variation_integerSegmentParityCurrent_univ_of_odd
    {m k : ℤ} (hk : Odd k) {a b t : ℝ} (hab : a < b) :
    (integerSegmentParityCurrent m k a b t).variation univ =
      edist (horizontalPoint a t) (horizontalPoint b t) := by
  rw [variation_integerSegmentParityCurrent_of_odd hk hab,
    Measure.restrict_apply_univ, hausdorffMeasure_segment]

theorem dist_horizontalPoint (a b t : ℝ) :
    dist (horizontalPoint a t) (horizontalPoint b t) = |b - a| := by
  have hvec : horizontalPoint a t - horizontalPoint b t =
      (a - b) • coordinateVector 0 := by
    ext i
    fin_cases i <;> simp [coordinateVector]
  rw [dist_eq_norm, hvec, norm_smul]
  simp [coordinateVector, Real.norm_eq_abs, abs_sub_comm]

/-- In ordinary real units the exact odd mass is the Euclidean length
`b-a` of the horizontal edge. -/
theorem variation_integerSegmentParityCurrent_univ_eq_ofReal_sub_of_odd
    {m k : ℤ} (hk : Odd k) {a b t : ℝ} (hab : a < b) :
    (integerSegmentParityCurrent m k a b t).variation univ = ENNReal.ofReal (b - a) := by
  rw [variation_integerSegmentParityCurrent_univ_of_odd hk hab,
    edist_dist, dist_horizontalPoint, abs_of_pos (sub_pos.mpr hab)]

end MinMax.FlatTorus
