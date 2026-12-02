import MinMax.FlatTorus.AffineQuotientSegmentTransfer
import MinMax.FlatTorus.TorusArcGeneratedAmbient

/-! # Orbit transfer on the ambient torus flat completion -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Set UniformSpace
open scoped NNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

theorem pushAmbientFlatChain_mul (g h : G) (x : TorusAmbientFlatChains basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    A.pushAmbientFlatChain (g * h) x = A.pushAmbientFlatChain g (A.pushAmbientFlatChain h x) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  refine Completion.induction_on x (isClosed_eq (A.pushAmbientFlatChain (g * h)).continuous
    ((A.pushAmbientFlatChain g).continuous.comp (A.pushAmbientFlatChain h).continuous)) ?_
  intro u
  simp only [A.pushAmbientFlatChain_coe, A.pushPolyhedralOneChainModTwo_mul]

theorem norm_pushAmbientFlatChain (g : G) (x : TorusAmbientFlatChains basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    ‖A.pushAmbientFlatChain g x‖ = ‖x‖ := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  have h := (A.isometry_pushAmbientFlatChain g).dist_eq x 0
  simpa only [map_zero, dist_zero_right] using h

variable [Fintype G]

/-- The sum of all affine images of an ambient mod-two flat chain. -/
noncomputable def orbitAmbientTransfer : letI := torusAmbientPolyhedralFlatGroup basis
    TorusAmbientFlatChains basis →+ TorusAmbientFlatChains basis :=
  letI := torusAmbientPolyhedralFlatGroup basis
  ∑ g : G, (A.pushAmbientFlatChain g).toAddMonoidHom

theorem orbitAmbientTransfer_apply (x : TorusAmbientFlatChains basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    A.orbitAmbientTransfer x = ∑ g : G, A.pushAmbientFlatChain g x := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  simp only [orbitAmbientTransfer, AddMonoidHom.finsetSum_apply, NormedAddGroupHom.coe_toAddMonoidHom]

/-- Ambient transfer agrees with finite polyhedral transfer on the dense subgroup. -/
@[simp] theorem orbitAmbientTransfer_coe (x : TorusPolyhedralOneChainsModTwo basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    A.orbitAmbientTransfer (x : TorusAmbientFlatChains basis) =
      (A.orbitPolyhedralTransfer x : TorusAmbientFlatChains basis) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  simp only [orbitAmbientTransfer_apply, A.pushAmbientFlatChain_coe, orbitPolyhedralTransfer]
  let i : TorusPolyhedralOneChainsModTwo basis →+ TorusAmbientFlatChains basis :=
    { toFun := fun u => (u : TorusAmbientFlatChains basis)
      map_zero' := Completion.coe_zero
      map_add' := Completion.coe_add }
  exact (map_sum i (fun g => A.pushPolyhedralOneChainModTwo g x) _).symm

/-- Replacing an input by any affine image leaves its orbit transfer unchanged. -/
theorem orbitAmbientTransfer_push (h : G) (x : TorusAmbientFlatChains basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    A.orbitAmbientTransfer (A.pushAmbientFlatChain h x) = A.orbitAmbientTransfer x := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  simp only [orbitAmbientTransfer_apply, ← A.pushAmbientFlatChain_mul]
  exact Equiv.sum_comp (Equiv.mulRight h) (fun g : G => A.pushAmbientFlatChain g x)

/-- Orbit transfer multiplies ambient flat distances by at most the group order. -/
theorem lipschitzWith_orbitAmbientTransfer : letI := torusAmbientPolyhedralFlatGroup basis
    LipschitzWith (Fintype.card G : ℝ≥0) A.orbitAmbientTransfer := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_natCast, dist_eq_norm, ← map_sub, dist_eq_norm, A.orbitAmbientTransfer_apply]
  exact (norm_sum_le _ _).trans_eq (by simp only [A.norm_pushAmbientFlatChain, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul])

/-- If an involution fixes an ambient mod-two chain, its orbit transfer vanishes. -/
theorem orbitAmbientTransfer_eq_zero_of_fixed_involution (h : G) (hne : h ≠ 1) (h₂ : h * h = 1)
    (x : TorusAmbientFlatChains basis) : letI := torusAmbientPolyhedralFlatGroup basis
    A.pushAmbientFlatChain h x = x → A.orbitAmbientTransfer x = 0 := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro hx
  classical
  rw [A.orbitAmbientTransfer_apply]
  apply Finset.sum_ninvolution (s := Finset.univ) (f := fun g : G => A.pushAmbientFlatChain g x) (fun g => g * h)
  · intro g
    rw [A.pushAmbientFlatChain_mul, hx]
    exact torusAmbientFlatChains_add_self _
  · intro g _ he
    exact hne (mul_left_cancel (he.trans (mul_one g).symm))
  · exact fun _ => Finset.mem_univ _
  · intro g
    rw [mul_assoc, h₂, mul_one]

end MinMax.FlatTorus.AffineTorusAction
