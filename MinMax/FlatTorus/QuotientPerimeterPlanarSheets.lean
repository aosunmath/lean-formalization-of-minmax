import MinMax.FlatTorus.QuotientBoundaryMeasure
import MinMax.FlatTorus.TorusBoundarySheetMeasure

/-!
# Exact quotient perimeter in a regular planar sheet

The normalized boundary of an invariant torus filling agrees on each
regular quotient chart with the variation of a planar representative of
the same density in one sheet.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set

variable {basis : LatticeBasis}

/-- A torus ball is the image of the planar ball at any lift of its center. -/
theorem image_ball_torusProjection (x : Plane) (r : ℝ) :
    (fun p : Plane => (p : Torus basis)) '' ball x r = ball (x : Torus basis) r := by
  let π (p : Plane) := (p : Torus basis)
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    have hP : ‖p - x‖ < r := by simpa only [mem_ball, dist_eq_norm] using hp
    change dist (p : Torus basis) (x : Torus basis) < r
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    exact QuotientAddGroup.norm_mk_le_norm.trans_lt hP
  · intro p hp
    have hp' : ‖p - π x‖ < r := by simpa only [mem_ball, dist_eq_norm] using hp
    obtain ⟨v, hv, hNorm⟩ := QuotientAddGroup.norm_lt_iff.mp hp'
    refine ⟨x + v, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hNorm
    · change ((x + v : Plane) : Torus basis) = p
      rw [QuotientAddGroup.mk_add, hv, add_sub_cancel]

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

/-- The lifted quotient projection maps a planar ball onto the quotient ball. -/
theorem image_ball_lifted_torusOrbitProjection (x : Plane) (r : ℝ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let P (p : Plane) := torusOrbitProjection G basis (p : Torus basis)
    P '' ball x r = ball (P x) r := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  let π (p : Plane) := (p : Torus basis)
  change (q ∘ π) '' ball x r = ball (q (π x)) r
  rw [image_comp q π, show π '' ball x r = ball (π x) r from image_ball_torusProjection x r]
  exact image_ball_orbitQuotientProjection G (Torus basis) A.isometry_smul (π x) r

set_option maxHeartbeats 1300000 in
/-- At a regular quotient point, the normalized boundary measure is the
variation of a planar distributional boundary on a single chart. -/
theorem exists_quotientBoundaryMeasure_apply_eq_planar_of_trivial_stabilizer
    (f : IndicatorFilling (latticeArea basis)) (F : Torus basis → ℝ)
    (hF : Measurable F) (hBound : ∀ y, ‖F y‖ ≤ 1) (hf : f.val =ᵐ[latticeArea basis] F)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val)
    (hInv : ∀ g : G, U.variation.map (A.smulHomeomorph g) = U.variation)
    (x : Plane) (hFree : ∀ g : G, A.smulHomeomorph g (x : Torus basis) = (x : Torus basis) → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let q := torusOrbitProjection G basis
    let π (p : Plane) := (p : Torus basis)
    ∃ (r : ℝ) (v : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane),
      0 < r ∧ IsFiniteMeasure W.variation ∧ HasPlanarDensityBoundary v W ∧
      InjOn (q ∘ π) (ball x r) ∧
      (∀ᵐ p ∂(volume : Measure Plane), p ∈ ball x r → v p = F (π p)) ∧
      ∀ s : Set (TorusOrbit G basis), MeasurableSet s → s ⊆ ball (q (π x)) r →
        A.quotientBoundaryMeasure U s = W.variation ((q ∘ π) ⁻¹' s ∩ ball x r) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  let π (p : Plane) := (p : Torus basis)
  obtain ⟨R, hR, hIso, hMass⟩ := A.exists_quotientBoundaryMeasure_apply_of_trivial_stabilizer U hInv (π x) hFree
  obtain ⟨ρ, χ, v, W, hρ, hIn, hPi, hv, hW, hBoundary, hProject⟩ :=
    exists_exact_local_planar_boundary_of_torus_density f.val F hF hBound hf U hU x
  let r := min R ρ
  have hr : 0 < r := lt_min hR hρ
  have hrR : r ≤ R := min_le_left _ _
  have hrρ : r ≤ ρ := min_le_right _ _
  have hπBall (p : Plane) (hp : p ∈ ball x r) : π p ∈ ball (π x) R := by
    apply ball_subset_ball hrR
    rw [← image_ball_torusProjection]
    exact mem_image_of_mem π hp
  refine ⟨r, v, W, hr, hW, hBoundary, ?_, ?_, ?_⟩
  · intro p hp p' hp' he
    apply hPi (ball_subset_ball hrρ hp) (ball_subset_ball hrρ hp')
    exact congrArg Subtype.val (hIso.injective (a₁ := ⟨π p, hπBall p hp⟩) (a₂ := ⟨π p', hπBall p' hp'⟩) he)
  · filter_upwards [hv] with p hp hpr
    have hp' : p ∈ closedBall x χ.rIn := by
      rw [hIn]
      exact ball_subset_closedBall (ball_subset_ball hrρ hpr)
    rw [hp, χ.one_of_mem_closedBall hp', one_mul]
  · intro s hs hSub
    rw [hMass s hs (hSub.trans (ball_subset_ball hrR))]
    have hSmall : q ⁻¹' s ∩ ball (π x) R = q ⁻¹' s ∩ ball (π x) r := by
      refine subset_antisymm ?_ (inter_subset_inter_right _ (ball_subset_ball hrR))
      rintro p ⟨hp, hpR⟩
      refine ⟨hp, ?_⟩
      have hpx : π x ∈ ball (π x) R := mem_ball_self hR
      have hd := hIso.dist_eq ⟨p, hpR⟩ ⟨π x, hpx⟩
      change dist (q p) (q (π x)) = dist p (π x) at hd
      have h := hSub hp
      change dist (q p) (q (π x)) < r at h
      exact mem_ball.mpr (hd ▸ h)
    let S := (q ∘ π) ⁻¹' s ∩ ball x r
    have hS : MeasurableSet S := (hs.preimage ((continuous_torusOrbitProjection G basis).measurable.comp
      QuotientAddGroup.continuous_mk.measurable)).inter measurableSet_ball
    have hImage : π '' S = q ⁻¹' s ∩ ball (π x) r := by
      change π '' (π ⁻¹' (q ⁻¹' s) ∩ ball x r) = _
      rw [inter_comm, image_inter_preimage, image_ball_torusProjection, inter_comm]
    rw [hSmall, ← hImage]
    exact variation_apply_image_of_local_boundary_projection W U (ball x ρ) measurableSet_ball
      hPi hProject S hS (inter_subset_right.trans (ball_subset_ball hrρ))

end AffineTorusAction
end MinMax.FlatTorus
