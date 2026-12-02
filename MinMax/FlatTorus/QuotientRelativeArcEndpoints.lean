import MinMax.FlatTorus.QuotientRelativePolyhedralEndpoints
import MinMax.FlatTorus.TorusArcGeneratedEndpoints

/-! # Relative endpoints of projected Lipschitz arcs -/

namespace MinMax.FlatTorus.AffineTorusAction

open Set
open scoped NNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The relative endpoint operator for oriented finite arc chains with chosen torus lifts. -/
noncomputable def quotientRelativeEndpointOfArcLift : letI := A.torusMulAction
    torusArcGeneratedOneChains basis →+ (A.QuotientInteriorOrbit →₀ ZMod 2) :=
  letI := A.torusMulAction
  A.projectRelativeEndpoints.comp ((Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))).comp
    (torusArcGeneratedEndpoint basis))

/-- The arc endpoint operator extends the relative endpoint operator on polyhedral lifts. -/
theorem quotientRelativeEndpointOfArcLift_polyhedral (P : torusPolyhedralOneChains basis) :
    letI := A.torusMulAction
    A.quotientRelativeEndpointOfArcLift ⟨P.val, arcGeneratedMeasure_of_torusPolyhedralOneChain P⟩ =
      A.quotientRelativeEndpointOfPolyhedralLift (torusPolyhedralOneChainModTwo basis P) := by
  let _ := A.torusMulAction
  rw [quotientRelativeEndpointOfArcLift, quotientRelativeEndpointOfPolyhedralLift, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, torusArcGeneratedEndpoint_polyhedral,
    torusPolyhedralEndpointModTwo_mk]
  rfl

/-- The contribution of an arc at an interior orbit is the difference
of the two projected endpoint coefficients. Mirror endpoints are discarded. -/
theorem quotientRelativeEndpointOfArcLift_apply (x : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hU : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x γ hx)) :
    letI := A.torusMulAction
    ∀ y : A.QuotientInteriorOrbit,
      A.quotientRelativeEndpointOfArcLift ⟨_, hU⟩ y =
        (Finsupp.single (torusOrbitProjection G basis b) (1 : ZMod 2) -
          Finsupp.single (torusOrbitProjection G basis a) (1 : ZMod 2)) y.val := by
  let _ := A.torusMulAction
  intro y
  let q := torusOrbitProjection G basis
  let F := Finsupp.mapDomain.addMonoidHom (M := ZMod 2) q
  let E : (Torus basis →₀ ℤ) →+ (Torus basis →₀ ZMod 2) :=
    Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))
  change F (E (torusArcGeneratedEndpoint basis ⟨_, hU⟩)) y.val = _
  rw [torusArcGeneratedEndpoint_arc x γ hx hγ hU, E.map_sub, F.map_sub]
  simp only [E, F, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapRange.addMonoidHom_apply,
    Finsupp.mapRange_single, Int.coe_castAddHom, Int.cast_one, Finsupp.mapDomain_single]
  rfl

/-- Relative endpoint chains of two lifts agree whenever their projected
initial and terminal orbits agree, with interior cone points retained. -/
theorem quotientRelativeEndpointOfArcLift_eq_of_projectedEnds (x y : Plane)
    {a b c d : Torus basis} (γ : Path a b) (η : Path c d)
    (hx : (x : Torus basis) = a) (hy : (y : Torus basis) = c)
    {K L : ℝ≥0} (hγ : LipschitzWith K γ) (hη : LipschitzWith L η)
    (hU : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x γ hx))
    (hV : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure y η hy)) :
    letI := A.torusMulAction
    torusOrbitProjection G basis a = torusOrbitProjection G basis c →
    torusOrbitProjection G basis b = torusOrbitProjection G basis d →
    A.quotientRelativeEndpointOfArcLift ⟨_, hU⟩ = A.quotientRelativeEndpointOfArcLift ⟨_, hV⟩ := by
  let _ := A.torusMulAction
  intro hStart hEnd
  ext z
  rw [A.quotientRelativeEndpointOfArcLift_apply x γ hx hγ hU,
    A.quotientRelativeEndpointOfArcLift_apply y η hy hη hV, hStart, hEnd]

end MinMax.FlatTorus.AffineTorusAction
