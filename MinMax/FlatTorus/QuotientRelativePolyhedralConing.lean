import MinMax.FlatTorus.QuotientRelativeSegmentReduction
import Mathlib.Data.Int.Cast.Lemmas

/-! # Coning finite relative segment chains by projected triangles -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A point contributes a relative endpoint exactly when it is off the mirrors. -/
noncomputable def relativeEndpointPoint : letI := A.torusMulAction
    TorusOrbit G basis → (A.QuotientInteriorOrbit →₀ ZMod 2) := by
  classical
  let _ := A.torusMulAction
  intro q
  exact if h : q ∉ A.quotientMirrorLocus then Finsupp.single ⟨q, h⟩ 1 else 0

theorem relativeEndpointPoint_apply : letI := A.torusMulAction
    ∀ (q : TorusOrbit G basis) (y : A.QuotientInteriorOrbit),
      A.relativeEndpointPoint q y = Finsupp.single q (1 : ZMod 2) y.val := by
  classical
  let _ := A.torusMulAction
  intro q y
  unfold relativeEndpointPoint
  by_cases h : q ∉ A.quotientMirrorLocus
  · rw [dite_eq_left h]
    by_cases he : q = y.val
    · rw [show (⟨q, h⟩ : A.QuotientInteriorOrbit) = y from Subtype.ext he,
        Finsupp.single_eq_same, he, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne' (fun hq => he (congrArg Subtype.val hq)),
        Finsupp.single_eq_of_ne' he]
  · rw [dite_eq_right h, Finsupp.zero_apply]
    have he : q ≠ y.val := fun hq => h (hq.symm ▸ y.property)
    exact (Finsupp.single_eq_of_ne' he).symm

/-- The relative class of a projected oriented segment. -/
noncomputable def relativePolyhedralSegment (a b : Plane) : A.RelativePolyhedralOneChains :=
  A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b))

/-- Changing the affine plane lift leaves the relative segment unchanged. -/
theorem relativePolyhedralSegment_affine_image (g : G) (t : Plane)
    (ht : (t : Torus basis) = A.translation g) (a b : Plane) :
    A.relativePolyhedralSegment (A.linear g a + t) (A.linear g b + t) = A.relativePolyhedralSegment a b := by
  have h : A.pushPolyhedralOneChain g (torusPolyhedralSegment basis a b) =
      torusPolyhedralSegment basis (A.linear g a + t) (A.linear g b + t) :=
    Subtype.ext (A.pushVectorMeasure_torusSegment g t ht a b)
  have hProj := A.projectRelativePolyhedralOne_push g (torusPolyhedralOneChainModTwo basis
    (torusPolyhedralSegment basis a b))
  rw [A.pushPolyhedralOneChainModTwo_mk, h] at hProj
  exact hProj

theorem relativePolyhedralBoundaryOne_segment (a b : Plane) : letI := A.torusMulAction
    A.relativePolyhedralBoundaryOne (A.relativePolyhedralSegment a b) =
      A.relativeEndpointPoint (torusOrbitProjection G basis (b : Torus basis)) -
        A.relativeEndpointPoint (torusOrbitProjection G basis (a : Torus basis)) := by
  let _ := A.torusMulAction
  ext y
  rw [relativePolyhedralSegment, A.relativePolyhedralBoundaryOne_project,
    A.quotientRelativeEndpointOfPolyhedralLift_segment_apply,
    Finsupp.sub_apply, Finsupp.sub_apply, A.relativeEndpointPoint_apply, A.relativeEndpointPoint_apply]

/-- Extend radial chains on interior orbits to finite relative endpoints. -/
noncomputable def relativeRadialEndpointHom : letI := A.torusMulAction
    (A.QuotientInteriorOrbit → A.RelativePolyhedralOneChains) →
      ((A.QuotientInteriorOrbit →₀ ZMod 2) →+ A.RelativePolyhedralOneChains) := by
  let _ := A.torusMulAction
  intro R
  let L (q : A.QuotientInteriorOrbit) : ZMod 2 →+ A.RelativePolyhedralOneChains :=
    ZMod.lift 2 ⟨zmultiplesHom _ (R q), by
      change (2 : ℤ) • R q = 0
      rw [two_zsmul, A.add_self_relativePolyhedralOneChains]⟩
  exact Finsupp.liftAddHom (α := A.QuotientInteriorOrbit) (M := ZMod 2)
    (N := A.RelativePolyhedralOneChains) L

theorem relativeRadialEndpointHom_point_of_not_mem : letI := A.torusMulAction
    ∀ (R : A.QuotientInteriorOrbit → A.RelativePolyhedralOneChains) (q : TorusOrbit G basis)
      (h : q ∉ A.quotientMirrorLocus),
      A.relativeRadialEndpointHom R (A.relativeEndpointPoint q) = R ⟨q, h⟩ := by
  classical
  let _ := A.torusMulAction
  intro R q h
  dsimp only [relativeEndpointPoint]
  rw [dite_eq_left h, relativeRadialEndpointHom, Finsupp.liftAddHom_apply_single]
  change ZMod.lift 2 _ ((1 : ℤ) : ZMod 2) = _
  rw [ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]

theorem relativeRadialEndpointHom_point_of_mem : letI := A.torusMulAction
    ∀ (R : A.QuotientInteriorOrbit → A.RelativePolyhedralOneChains) (q : TorusOrbit G basis),
      q ∈ A.quotientMirrorLocus → A.relativeRadialEndpointHom R (A.relativeEndpointPoint q) = 0 := by
  classical
  let _ := A.torusMulAction
  intro R q h
  dsimp only [relativeEndpointPoint]
  rw [dite_eq_right (not_not_intro h), map_zero]

/-- Coning a finite relative cycle is valid whenever the radial lift
depends only on the interior orbit and is zero at each mirror end. -/
theorem exists_relativePolyhedralCone_of_radial_chains {ι : Type*} (s : Finset ι) (o : Plane)
    (a b : ι → Plane) {r : ℝ} (hr : ∀ i ∈ s, ‖a i - o‖ ≤ r) : letI := A.torusMulAction
    ∀ (R : A.QuotientInteriorOrbit → A.RelativePolyhedralOneChains),
      let F := A.relativeRadialEndpointHom R
      let q := torusOrbitProjection G basis
      (∀ i ∈ s, A.relativePolyhedralSegment o (a i) = F (A.relativeEndpointPoint (q (a i : Torus basis)))) →
      (∀ i ∈ s, A.relativePolyhedralSegment o (b i) = F (A.relativeEndpointPoint (q (b i : Torus basis)))) →
      let z := ∑ i ∈ s, A.relativePolyhedralSegment (a i) (b i)
      A.relativePolyhedralBoundaryOne z = 0 →
      ∃ v : torusPolyhedralDensities basis,
        A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo v) = z ∧
        ‖v.val‖ ≤ (r / 2) * ∑ i ∈ s, ‖b i - a i‖ := by
  let _ := A.torusMulAction
  intro R F q ha hb z hz
  let V (i : ι) : torusPolyhedralDensities basis :=
    ⟨torusTriangleDensity basis o (a i) (b i), torusTriangleDensity_mem_polyhedral _ _ _⟩
  have hV (i : ι) (hi : i ∈ s) :
      A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo (V i)) =
        A.relativePolyhedralSegment (a i) (b i) -
          F (A.relativePolyhedralBoundaryOne (A.relativePolyhedralSegment (a i) (b i))) := by
    rw [A.relativePolyhedralBoundaryTwo_project]
    have hTriangle : torusPolyhedralBoundary basis (V i) =
        torusPolyhedralSegment basis o (a i) + torusPolyhedralSegment basis (a i) (b i) -
          torusPolyhedralSegment basis o (b i) :=
      Subtype.ext (boundary_triangle_eq_segment_sum o (a i) (b i))
    rw [hTriangle, map_sub, map_add, map_sub, map_add]
    change A.relativePolyhedralSegment o (a i) + A.relativePolyhedralSegment (a i) (b i) -
      A.relativePolyhedralSegment o (b i) = _
    rw [ha i hi, hb i hi, A.relativePolyhedralBoundaryOne_segment, map_sub]
    abel
  refine ⟨∑ i ∈ s, V i, ?_, ?_⟩
  · rw [map_sum, map_sum, Finset.sum_congr rfl hV]
    let W (i : ι) := A.relativePolyhedralSegment (a i) (b i)
    let E := A.relativePolyhedralBoundaryOne
    have hSum (k : Finset ι) : (∑ i ∈ k, F (E (W i))) = F (E (∑ i ∈ k, W i)) := by
      classical
      induction k using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, E.map_zero, F.map_zero]
      | insert i k hk ih => simp only [Finset.sum_insert hk, ih, E.map_add, F.map_add]
    calc
      _ = z - ∑ i ∈ s, F (E (W i)) := Finset.sum_sub_distrib W (fun i => F (E (W i)))
      _ = z := by
        rw [hSum s, show E (∑ i ∈ s, W i) = 0 from hz, F.map_zero]
        exact sub_zero z
  · change ‖(torusPolyhedralDensities basis).subtype (∑ i ∈ s, V i)‖ ≤ _
    rw [map_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    calc
      ‖(torusPolyhedralDensities basis).subtype (V i)‖ ≤
          |parallelogramDet (a i - o) (b i - a i)| / 2 := norm_torusTriangleDensity_le _ _ _
      _ ≤ (‖a i - o‖ * ‖b i - a i‖) / 2 :=
        div_le_div_of_nonneg_right (abs_parallelogramDet_le _ _) (by norm_num)
      _ ≤ (r / 2) * ‖b i - a i‖ := by
        have h := mul_le_mul_of_nonneg_right (hr i hi) (norm_nonneg (b i - a i))
        linarith

end MinMax.FlatTorus.AffineTorusAction
