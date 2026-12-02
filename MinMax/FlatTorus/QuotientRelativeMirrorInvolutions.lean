import MinMax.FlatTorus.QuotientRelativePolyhedralChains
import MinMax.FlatTorus.ReflectionOrbitGeometry

/-! # Mirror relations for effective finite affine actions -/

namespace MinMax.FlatTorus.AffineTorusAction

open scoped ComplexConjugate ENNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- An orientation-reversing affine element with a fixed point is an involution
when the affine action is effective. -/
theorem mul_self_eq_one_of_reversing_fixed
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (g : G) (hg : LinearMap.det (A.linear g).toLinearMap < 0) (x : Torus basis)
    (hx : A.smulHomeomorph g x = x) : g * g = 1 := by
  let _ := A.torusMulAction
  obtain ⟨c, hc⟩ := exists_complexCoordinates_reversing (A.linear g) hg
  have hLin : A.linear (g * g) = 1 := by
    rw [map_mul]
    apply LinearIsometryEquiv.ext
    intro z
    apply c.injective
    change c (A.linear g (A.linear g z)) = c z
    rw [hc, hc, Complex.conj_conj]
  apply hEff (g * g) hLin
  have hFix : (g * g) • x = x := by
    have hx' : g • x = x := hx
    rw [mul_smul, hx', hx']
  have hLinear : A.linearTorus (g * g) x = x := by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [linearTorus, mapTorus_coe]
    exact congrArg (fun y : Plane => (y : Torus basis)) (by rw [hLin]; rfl)
  change A.linearTorus (g * g) x + A.translation (g * g) = x at hFix
  rw [hLinear] at hFix
  exact add_left_cancel (hFix.trans (add_zero x).symm)

/-- Short segments whose endpoints are fixed by a common reversing element
are zero relative chains for an effective affine action. -/
theorem projectRelativePolyhedralOne_eq_zero_of_reversing_fixed
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (g : G) (a b : Plane) (hg : LinearMap.det (A.linear g).toLinearMap < 0)
    (ha : A.smulHomeomorph g (a : Torus basis) = (a : Torus basis))
    (hb : A.smulHomeomorph g (b : Torus basis) = (b : Torus basis))
    (hshort : ENNReal.ofReal (2 * ‖b - a‖) < latticeSystole basis) :
    A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b)) = 0 :=
  A.projectRelativePolyhedralOne_mirror g a b hg (A.mul_self_eq_one_of_reversing_fixed hEff g hg _ ha)
    ha hb hshort

end MinMax.FlatTorus.AffineTorusAction
