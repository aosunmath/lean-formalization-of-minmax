import MinMax.FlatTorus.QuotientRelativeEndpointSeparation
import MinMax.VolumeSpectrum.FlatCurrentAtomicTests

/-! # Relative endpoint equations on scalar metric-current tests -/

namespace MinMax.FlatTorus.AffineTorusAction

open UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- For a projected rectifiable chain with finite signed endpoint, the
relative cycle condition agrees with the current-theoretic boundary equation
modulo twice a finite zero-current and currents supported on the mirrors. -/
theorem relativeEndpointCompletion_project_eq_zero_iff_current_tests
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let projected := d.mapDomain (torusOrbitProjection G basis)
    A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion R.modTwoClass) = 0 ↔
      ∃ e : TorusOrbit G basis →₀ ℤ, ∀ f : TorusOrbit G basis → ℝ,
        LipschitzWith 1 f → (∀ q ∈ A.quotientMirrorLocus, f q = 0) →
        MinMax.flatCurrentAtomEval f projected = MinMax.flatCurrentAtomEval f (2 • e) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  dsimp only
  rw [A.relativeEndpointCompletion_project_rectifiable_eq_zero_iff R d hR,
    MinMax.flatCurrentAtomEval_even_iff _ A.isClosed_quotientMirrorLocus (d.mapDomain q)]
  have hProjection : (d.mapRange (Int.castAddHom (ZMod 2)) (map_zero _)).mapDomain q =
      (d.mapDomain q).mapRange (Int.castAddHom (ZMod 2)) (map_zero _) :=
    Finsupp.mapDomain_mapRange q d _ _ (map_add _)
  have hCoe (x : A.QuotientInteriorOrbit) :
      A.projectRelativeEndpoints (d.mapRange (Int.castAddHom (ZMod 2)) (map_zero _)) x =
        ((d.mapDomain q) x.val : ZMod 2) := by
    change ((d.mapRange (Int.castAddHom (ZMod 2)) (map_zero _)).mapDomain q) x.val = _
    rw [hProjection]
    rfl
  constructor
  · intro h x hx
    have he := congrArg (fun a : A.QuotientInteriorOrbit →₀ ZMod 2 => a ⟨x, hx⟩) h
    rw [hCoe, Finsupp.zero_apply] at he
    exact he
  · intro h
    ext x
    rw [hCoe, Finsupp.zero_apply]
    exact h x.val x.property

end MinMax.FlatTorus.AffineTorusAction
