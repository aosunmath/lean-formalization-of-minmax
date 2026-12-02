import MinMax.FlatTorus.AffinePolyhedralEndpoints
import MinMax.FlatTorus.MirrorPerimeter

/-! # Relative endpoints of projected polyhedral segment chains -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The quotient mirror locus consists of the orbits with a reversing stabilizer. -/
def quotientMirrorLocus : letI := A.torusMulAction; Set (TorusOrbit G basis) :=
  letI := A.torusMulAction
  torusOrbitProjection G basis '' A.reversingFixedPoints

/-- Relative endpoints are recorded at all interior orbits, including cone points. -/
abbrev QuotientInteriorOrbit : letI := A.torusMulAction; Type _ :=
  letI := A.torusMulAction
  {q : TorusOrbit G basis // q ∉ A.quotientMirrorLocus}

/-- Project a finite torus endpoint chain to the interior quotient orbits. -/
noncomputable def projectRelativeEndpoints : letI := A.torusMulAction
    (Torus basis →₀ ZMod 2) →+ (A.QuotientInteriorOrbit →₀ ZMod 2) :=
  letI := A.torusMulAction
  (Finsupp.comapDomain.addMonoidHom Subtype.val_injective).comp
    (Finsupp.mapDomain.addMonoidHom (torusOrbitProjection G basis))

/-- Project the endpoints of a chain of chosen torus lifts to interior
quotient orbits. The relative rule discards mirror endpoints. -/
noncomputable def quotientRelativeEndpointOfPolyhedralLift : letI := A.torusMulAction
    TorusPolyhedralOneChainsModTwo basis →+ (A.QuotientInteriorOrbit →₀ ZMod 2) :=
  letI := A.torusMulAction
  A.projectRelativeEndpoints.comp (torusPolyhedralEndpointModTwo basis)

private theorem torusOrbitProjection_affine (g : G) (x : Torus basis) : letI := A.torusMulAction
    torusOrbitProjection G basis (A.smulHomeomorph g x) = torusOrbitProjection G basis x := by
  let _ := A.torusMulAction
  exact Quotient.sound' (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))

/-- Changing the chosen lift by an affine group element leaves the relative
quotient endpoints unchanged. -/
theorem quotientRelativeEndpointOfPolyhedralLift_push (g : G) (x : TorusPolyhedralOneChainsModTwo basis) :
    letI := A.torusMulAction
    A.quotientRelativeEndpointOfPolyhedralLift (A.pushPolyhedralOneChainModTwo g x) =
      A.quotientRelativeEndpointOfPolyhedralLift x := by
  let _ := A.torusMulAction
  let E := torusPolyhedralEndpointModTwo basis
  let q := torusOrbitProjection G basis
  let R := Finsupp.comapDomain.addMonoidHom (M := ZMod 2)
    (Subtype.val_injective (p := fun x => x ∉ A.quotientMirrorLocus))
  let P := Finsupp.mapDomain.addMonoidHom (M := ZMod 2) q
  let S := Finsupp.mapDomain.addMonoidHom (M := ZMod 2) (A.smulHomeomorph g)
  change R (P (E (A.pushPolyhedralOneChainModTwo g x))) = R (P (E x))
  rw [A.endpoint_pushPolyhedralOneChainModTwo]
  change R ((P.comp S) (E x)) = R (P (E x))
  have hq : q ∘ A.smulHomeomorph g = q := funext (A.torusOrbitProjection_affine g)
  rw [show P.comp S = P from (Finsupp.mapDomain.addMonoidHom_comp q (A.smulHomeomorph g)).symm.trans
    (congrArg (Finsupp.mapDomain.addMonoidHom (M := ZMod 2)) hq)]

/-- The coefficient of an interior orbit counts the terminal and initial
ends of the projected segment modulo two. -/
theorem quotientRelativeEndpointOfPolyhedralLift_segment_apply (a b : Plane) : letI := A.torusMulAction
    ∀ y : A.QuotientInteriorOrbit,
      A.quotientRelativeEndpointOfPolyhedralLift
        (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b)) y =
      (Finsupp.single (torusOrbitProjection G basis (b : Torus basis)) (1 : ZMod 2) -
        Finsupp.single (torusOrbitProjection G basis (a : Torus basis)) (1 : ZMod 2)) y.val := by
  let _ := A.torusMulAction
  intro y
  let q := torusOrbitProjection G basis
  let F := Finsupp.mapDomain.addMonoidHom (M := ZMod 2) q
  change F (torusPolyhedralEndpointModTwo basis
    (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b))) y.val = _
  rw [torusPolyhedralEndpointModTwo_mk]
  change F ((Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)))
    (torusPolyhedralEndpoint basis ⟨_, _⟩)) y.val = _
  rw [torusPolyhedralEndpoint_segment, map_sub, map_sub]
  simp only [F, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapRange.addMonoidHom_apply,
    Finsupp.mapRange_single, Int.coe_castAddHom, Int.cast_one, Finsupp.mapDomain_single]
  rfl

/-- A torus segment with both endpoints on mirrors has no relative endpoint. -/
theorem quotientRelativeEndpointOfPolyhedralLift_segment_eq_zero_of_mirrors (a b : Plane)
    (ha : (a : Torus basis) ∈ A.reversingFixedPoints) (hb : (b : Torus basis) ∈ A.reversingFixedPoints) :
    letI := A.torusMulAction
    A.quotientRelativeEndpointOfPolyhedralLift
      (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b)) = 0 := by
  let _ := A.torusMulAction
  ext y
  rw [A.quotientRelativeEndpointOfPolyhedralLift_segment_apply, Finsupp.sub_apply, Finsupp.zero_apply]
  have hne (z : Torus basis) (hZ : z ∈ A.reversingFixedPoints) : torusOrbitProjection G basis z ≠ y.val := by
    intro he
    exact y.property (he ▸ mem_image_of_mem _ hZ)
  rw [Finsupp.single_eq_of_ne' (hne _ hb), Finsupp.single_eq_of_ne' (hne _ ha), sub_self]

/-- Every interior endpoint orbit contributes one when the endpoint orbits
are distinct. In particular this holds at an interior cone. -/
theorem quotientRelativeEndpointOfPolyhedralLift_segment_apply_finish (a b : Plane) : letI := A.torusMulAction
    ∀ hb : torusOrbitProjection G basis (b : Torus basis) ∉ A.quotientMirrorLocus,
      torusOrbitProjection G basis (a : Torus basis) ≠ torusOrbitProjection G basis (b : Torus basis) →
      A.quotientRelativeEndpointOfPolyhedralLift
        (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b)) ⟨_, hb⟩ = 1 := by
  let _ := A.torusMulAction
  intro hb hne
  rw [A.quotientRelativeEndpointOfPolyhedralLift_segment_apply, Finsupp.sub_apply]
  change Finsupp.single _ (1 : ZMod 2) _ - Finsupp.single _ (1 : ZMod 2) _ = 1
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hne, sub_zero]

variable [Fintype G]

/-- A segment between two involution-fixed lifts can have zero transferred
endpoint and still have nonzero relative endpoint at an interior cone. -/
theorem quotientRelativeEndpoint_ne_zero_of_distinct_involution_fixed_orbits
    (a b : Plane) (g h : G) (hg : g ≠ 1) (hh : h ≠ 1) (hg₂ : g * g = 1) (hh₂ : h * h = 1)
    (ha : A.smulHomeomorph g (a : Torus basis) = (a : Torus basis))
    (hb : A.smulHomeomorph h (b : Torus basis) = (b : Torus basis)) :
    letI := A.torusMulAction
    ∀ hInt : torusOrbitProjection G basis (b : Torus basis) ∉ A.quotientMirrorLocus,
      torusOrbitProjection G basis (a : Torus basis) ≠ torusOrbitProjection G basis (b : Torus basis) →
      let s := torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b)
      torusPolyhedralEndpointModTwo basis (A.orbitPolyhedralTransfer s) = 0 ∧
        A.quotientRelativeEndpointOfPolyhedralLift s ⟨_, hInt⟩ = 1 := by
  let _ := A.torusMulAction
  intro hInt hne
  dsimp only
  refine ⟨?_, A.quotientRelativeEndpointOfPolyhedralLift_segment_apply_finish a b hInt hne⟩
  rw [A.endpoint_orbitPolyhedralTransfer_segment,
    A.orbitEndpointSum_eq_zero_of_fixed_involution h hh hh₂ (b : Torus basis) hb,
    A.orbitEndpointSum_eq_zero_of_fixed_involution g hg hg₂ (a : Torus basis) ha, sub_zero]

end MinMax.FlatTorus.AffineTorusAction
