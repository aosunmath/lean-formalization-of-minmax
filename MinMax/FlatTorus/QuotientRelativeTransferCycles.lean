import MinMax.FlatTorus.QuotientRelativePolyhedralEndpoints
import MinMax.FlatTorus.TorusAmbientEndpointCompletion
import Mathlib.GroupTheory.OrderOfElement

/-!
# Transfer of relative quotient cycles

This module proves first that the endpoint of the finite orbit transfer factors
through the relative endpoint operator.  It then extends that factorization to
the flat completions, so every completed relative cycle transfers to a closed
ambient torus chain.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open scoped NNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  calc
    a + a = (2 : ZMod 2) * a := (two_mul a).symm
    _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

variable [Fintype G]

/-- The endpoint orbit sum with an arbitrary mod-two coefficient. -/
private noncomputable def endpointOrbitHom (x : Torus basis) :
    ZMod 2 →+ (Torus basis →₀ ZMod 2) :=
  ∑ g : G, Finsupp.singleAddHom (A.smulHomeomorph g x)

private theorem endpointOrbitHom_apply (x : Torus basis) (c : ZMod 2) :
    A.endpointOrbitHom x c =
      ∑ g : G, Finsupp.single (A.smulHomeomorph g x) c := by
  simp [endpointOrbitHom]

private theorem endpointOrbitHom_smul (h : G) (x : Torus basis) :
    A.endpointOrbitHom (A.smulHomeomorph h x) = A.endpointOrbitHom x := by
  ext c y
  rw [A.endpointOrbitHom_apply, A.endpointOrbitHom_apply]
  let _ := A.torusMulAction
  change (∑ g : G, Finsupp.single (g • (h • x)) c) y =
    (∑ g : G, Finsupp.single (g • x) c) y
  have hs := Equiv.sum_comp (Equiv.mulRight h)
    (fun g : G => Finsupp.single (g • x) c)
  change (∑ g : G, Finsupp.single ((g * h) • x) c) =
    ∑ g : G, Finsupp.single (g • x) c at hs
  rw [show (fun g : G => Finsupp.single ((g * h) • x) c) =
    fun g : G => Finsupp.single (g • (h • x)) c by
      funext g
      rw [mul_smul]] at hs
  exact congrArg (fun z : Torus basis →₀ ZMod 2 => z y) hs

/-- A nonidentity involution in the stabilizer cancels an endpoint orbit sum
for every mod-two coefficient. -/
private theorem endpointOrbitHom_eq_zero_of_fixed_involution
    (h : G) (hNe : h ≠ 1) (hh : h * h = 1) (x : Torus basis)
    (hx : A.smulHomeomorph h x = x) : A.endpointOrbitHom x = 0 := by
  apply AddMonoidHom.ext
  intro c
  rw [A.endpointOrbitHom_apply]
  let _ := A.torusMulAction
  have hx' : h • x = x := hx
  apply Finset.sum_ninvolution (s := Finset.univ)
    (f := fun g : G => Finsupp.single (g • x) c) (fun g => g * h)
  · intro g
    rw [mul_smul, hx', ← Finsupp.single_add, zmod_two_add_self,
      Finsupp.single_zero]
  · intro g _ he
    exact hNe (mul_left_cancel (he.trans (mul_one g).symm))
  · exact fun _ => Finset.mem_univ _
  · intro g
    rw [mul_assoc, hh, mul_one]

/-- Every orientation-reversing element of a finite affine stabilizer supplies
a nontrivial involution in the same stabilizer. -/
theorem exists_fixed_involution_of_reversing
    (g : G) (x : Torus basis) (hg : LinearMap.det (A.linear g).toLinearMap < 0)
    (hx : A.smulHomeomorph g x = x) :
    ∃ h : G, h ≠ 1 ∧ h * h = 1 ∧ A.smulHomeomorph h x = x := by
  let D := determinantHom.comp A.linear
  have hD : D g = -1 := by
    change LinearMap.det (A.linear g).toLinearMap = -1
    rcases det_isometry_eq_one_or_neg_one (A.linear g) with h | h
    · linarith
    · exact h
  have hPow : D g ^ orderOf g = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hEven : Even (orderOf g) := by
    rcases Nat.even_or_odd (orderOf g) with h | h
    · exact h
    · rw [hD, (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℝ) ≠ 1)).2 h] at hPow
      norm_num at hPow
  let h := g ^ (orderOf g / 2)
  have hOrder : orderOf h = 2 := by
    exact orderOf_pow_orderOf_div (Nat.ne_of_gt (orderOf_pos g)) hEven.two_dvd
  have hNe : h ≠ 1 := by
    intro he
    rw [he, orderOf_one] at hOrder
    omega
  have hSquare : h * h = 1 := by
    change g ^ (orderOf g / 2) * g ^ (orderOf g / 2) = 1
    rw [← pow_add, ← two_mul, Nat.two_mul_div_two_of_even hEven,
      pow_orderOf_eq_one]
  refine ⟨h, hNe, hSquare, ?_⟩
  let _ := A.torusMulAction
  have hx' : g • x = x := hx
  change h • x = x
  dsimp only [h]
  have hFix : ∀ n : ℕ, g ^ n • x = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, hx', ih]
  exact hFix _

/-- Project a finite torus endpoint chain to the nonmirror quotient orbits. -/
private noncomputable def finiteRelativeEndpointProjection : letI := A.torusMulAction
    (Torus basis →₀ ZMod 2) →+ (A.QuotientInteriorOrbit →₀ ZMod 2) :=
  letI := A.torusMulAction
  (Finsupp.comapDomain.addMonoidHom Subtype.val_injective).comp
    (Finsupp.mapDomain.addMonoidHom (torusOrbitProjection G basis))

omit [Fintype G] in
private theorem finiteRelativeEndpointProjection_endpoint
    (x : TorusPolyhedralOneChainsModTwo basis) : letI := A.torusMulAction
    A.finiteRelativeEndpointProjection (torusPolyhedralEndpointModTwo basis x) =
      A.quotientRelativeEndpointOfPolyhedralLift x := by
  rfl

/-- The endpoint orbit sum indexed by a nonmirror quotient orbit. -/
private noncomputable def relativeEndpointOrbitHom : letI := A.torusMulAction
    A.QuotientInteriorOrbit → ZMod 2 →+ (Torus basis →₀ ZMod 2) := by
  let _ := A.torusMulAction
  intro q
  exact A.endpointOrbitHom (Quotient.out q.val)

/-- Transfer relative orbit coefficients back to finite torus endpoint chains. -/
noncomputable def finiteRelativeEndpointTransfer : letI := A.torusMulAction
    (A.QuotientInteriorOrbit →₀ ZMod 2) →+ (Torus basis →₀ ZMod 2) := by
  let _ := A.torusMulAction
  exact Finsupp.liftAddHom (A.relativeEndpointOrbitHom)

/-- Summing all affine translates on endpoint chains. -/
private noncomputable def finiteAmbientEndpointTransfer :
    (Torus basis →₀ ZMod 2) →+ (Torus basis →₀ ZMod 2) :=
  ∑ g : G, Finsupp.mapDomain.addMonoidHom (A.smulHomeomorph g)

private theorem finiteAmbientEndpointTransfer_single (x : Torus basis) (c : ZMod 2) :
    A.finiteAmbientEndpointTransfer (Finsupp.single x c) = A.endpointOrbitHom x c := by
  rw [A.endpointOrbitHom_apply]
  simp [finiteAmbientEndpointTransfer]

omit [Fintype G] in
private theorem finiteRelativeEndpointProjection_single_eq_zero
    (x : Torus basis) (c : ZMod 2)
    (hx : letI := A.torusMulAction;
      torusOrbitProjection G basis x ∈ A.quotientMirrorLocus) : letI := A.torusMulAction
    A.finiteRelativeEndpointProjection (Finsupp.single x c) = 0 := by
  let _ := A.torusMulAction
  ext q
  have hne : torusOrbitProjection G basis x ≠ q.val := by
    intro he
    exact q.property (he ▸ hx)
  simp [finiteRelativeEndpointProjection, hne]

omit [Fintype G] in
private theorem finiteRelativeEndpointProjection_single
    (x : Torus basis) (c : ZMod 2)
    (hx : letI := A.torusMulAction;
      torusOrbitProjection G basis x ∉ A.quotientMirrorLocus) : letI := A.torusMulAction
    A.finiteRelativeEndpointProjection (Finsupp.single x c) =
      Finsupp.single ⟨torusOrbitProjection G basis x, hx⟩ c := by
  let _ := A.torusMulAction
  ext q
  by_cases he : torusOrbitProjection G basis x = q.val
  · have hq : (⟨torusOrbitProjection G basis x, hx⟩ : A.QuotientInteriorOrbit) = q :=
      Subtype.ext he
    rw [← hq]
    simp [finiteRelativeEndpointProjection]
  · have hq : (⟨torusOrbitProjection G basis x, hx⟩ : A.QuotientInteriorOrbit) ≠ q := by
      intro h
      exact he (congrArg Subtype.val h)
    simp [finiteRelativeEndpointProjection, he, hq]

/-- The endpoint of finite polyhedral transfer is the transfer of its endpoint. -/
private theorem endpoint_orbitPolyhedralTransfer
    (x : TorusPolyhedralOneChainsModTwo basis) :
    torusPolyhedralEndpointModTwo basis (A.orbitPolyhedralTransfer x) =
      A.finiteAmbientEndpointTransfer (torusPolyhedralEndpointModTwo basis x) := by
  rw [orbitPolyhedralTransfer, map_sum]
  simp [finiteAmbientEndpointTransfer, A.endpoint_pushPolyhedralOneChainModTwo]

/-- Finite ambient endpoint transfer factors through the relative endpoint
operator.  Mirror orbit coefficients disappear because their stabilizers
contain a fixed involution. -/
theorem finiteAmbientEndpointTransfer_factorization
    (e : Torus basis →₀ ZMod 2) : letI := A.torusMulAction
    A.finiteAmbientEndpointTransfer e =
      A.finiteRelativeEndpointTransfer (A.finiteRelativeEndpointProjection e) := by
  let _ := A.torusMulAction
  refine Finsupp.induction_linear e ?_ ?_ ?_
  · simp
  · intro f g hf hg
    simpa only [map_add] using congrArg₂ (· + ·) hf hg
  · intro x c
    rw [A.finiteAmbientEndpointTransfer_single]
    by_cases hx : torusOrbitProjection G basis x ∈ A.quotientMirrorLocus
    · rw [A.finiteRelativeEndpointProjection_single_eq_zero x c hx, map_zero]
      have hxMirror : x ∈ A.reversingFixedPoints := by
        have hpre : x ∈ torusOrbitProjection G basis ⁻¹'
            (torusOrbitProjection G basis '' A.reversingFixedPoints) := hx
        rwa [A.preimage_image_reversingFixedPoints] at hpre
      obtain ⟨g, hg, hfix⟩ := hxMirror
      obtain ⟨h, hne, hh, hhx⟩ := A.exists_fixed_involution_of_reversing g x hg hfix
      exact congrArg (fun F : ZMod 2 →+ (Torus basis →₀ ZMod 2) => F c)
        (A.endpointOrbitHom_eq_zero_of_fixed_involution h hne hh x hhx)
    · rw [A.finiteRelativeEndpointProjection_single x c hx]
      rw [finiteRelativeEndpointTransfer, Finsupp.liftAddHom_apply_single]
      change A.endpointOrbitHom x c = A.relativeEndpointOrbitHom
        ⟨torusOrbitProjection G basis x, hx⟩ c
      rw [relativeEndpointOrbitHom]
      let q := torusOrbitProjection G basis x
      change A.endpointOrbitHom x c = A.endpointOrbitHom (Quotient.out q) c
      have hRel : MulAction.orbitRel G (Torus basis) x (Quotient.out q) := by
        exact Quotient.mk_eq_iff_out.mp rfl
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hRel)
      calc
        A.endpointOrbitHom x c = A.endpointOrbitHom (g • Quotient.out q) c :=
          congrArg (fun z => A.endpointOrbitHom z c) hg.symm
        _ = A.endpointOrbitHom (Quotient.out q) c :=
          congrArg (fun F : ZMod 2 →+ (Torus basis →₀ ZMod 2) => F c)
            (A.endpointOrbitHom_smul g (Quotient.out q))

/-- A finite relative quotient cycle transfers to a closed ambient torus
polyhedral chain. -/
theorem torusPolyhedralEndpoint_orbitPolyhedralTransfer_eq_zero
    (x : TorusPolyhedralOneChainsModTwo basis)
    (hx : letI := A.torusMulAction; A.quotientRelativeEndpointOfPolyhedralLift x = 0) :
    torusPolyhedralEndpointModTwo basis (A.orbitPolyhedralTransfer x) = 0 := by
  let _ := A.torusMulAction
  rw [A.endpoint_orbitPolyhedralTransfer,
    A.finiteAmbientEndpointTransfer_factorization]
  rw [A.finiteRelativeEndpointProjection_endpoint, hx, map_zero]

end MinMax.FlatTorus.AffineTorusAction
