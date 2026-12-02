import MinMax.FlatTorus.AffinePolyhedralChains
import MinMax.FlatTorus.TorusAmbientPolyhedralCompletion
import Mathlib.Analysis.Normed.Group.HomCompletion

/-! # Affine isometries of the mod-two torus flat group -/

namespace MinMax.FlatTorus.AffineTorusAction

open Set UniformSpace

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Affine pushforward on all mod-two polyhedral torus one-chains. -/
noncomputable def pushPolyhedralOneChainModTwo (g : G) :
    TorusPolyhedralOneChainsModTwo basis →+ TorusPolyhedralOneChainsModTwo basis :=
  QuotientAddGroup.map (evenTorusPolyhedralOneChains basis) (evenTorusPolyhedralOneChains basis)
    (A.pushPolyhedralOneChain g) (by
      intro U hU
      obtain ⟨V, hV⟩ : ∃ V : torusPolyhedralOneChains basis, (2 : ℕ) • V = U := hU
      refine ⟨A.pushPolyhedralOneChain g V, ?_⟩
      change (2 : ℕ) • A.pushPolyhedralOneChain g V = A.pushPolyhedralOneChain g U
      rw [← map_nsmul, hV])

@[simp] theorem pushPolyhedralOneChainModTwo_mk (g : G) (U : torusPolyhedralOneChains basis) :
    A.pushPolyhedralOneChainModTwo g (torusPolyhedralOneChainModTwo basis U) =
      torusPolyhedralOneChainModTwo basis (A.pushPolyhedralOneChain g U) := rfl

@[simp] theorem pushPolyhedralOneChainModTwo_one (x : TorusPolyhedralOneChainsModTwo basis) :
    A.pushPolyhedralOneChainModTwo 1 x = x := by
  obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective x
  change A.pushPolyhedralOneChainModTwo 1 (torusPolyhedralOneChainModTwo basis U) = torusPolyhedralOneChainModTwo basis U
  rw [A.pushPolyhedralOneChainModTwo_mk, A.pushPolyhedralOneChain_one]

theorem pushPolyhedralOneChainModTwo_mul (g h : G) (x : TorusPolyhedralOneChainsModTwo basis) :
    A.pushPolyhedralOneChainModTwo (g * h) x = A.pushPolyhedralOneChainModTwo g (A.pushPolyhedralOneChainModTwo h x) := by
  obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective x
  change A.pushPolyhedralOneChainModTwo (g * h) (torusPolyhedralOneChainModTwo basis U) =
    A.pushPolyhedralOneChainModTwo g (A.pushPolyhedralOneChainModTwo h (torusPolyhedralOneChainModTwo basis U))
  rw [A.pushPolyhedralOneChainModTwo_mk, A.pushPolyhedralOneChainModTwo_mk, A.pushPolyhedralOneChainModTwo_mk,
    A.pushPolyhedralOneChain_mul]

private theorem torusPolyhedralOneChainFlatCosts_subset_push (g : G) (x : TorusPolyhedralOneChainsModTwo basis) :
    torusPolyhedralOneChainFlatCosts x ⊆ torusPolyhedralOneChainFlatCosts (A.pushPolyhedralOneChainModTwo g x) := by
  rintro _ ⟨U, v, hU, rfl⟩
  refine ⟨A.pushPolyhedralOneChain g U, A.pushPolyhedralFilling g v, ?_, ?_⟩
  · rw [hU, A.pushPolyhedralOneChainModTwo_mk, map_add, A.pushPolyhedralOneChain_boundary]
  · rw [A.mass_pushPolyhedralOneChain, A.norm_pushPolyhedralFilling]

theorem torusPolyhedralOneChainFlatCosts_push (g : G) (x : TorusPolyhedralOneChainsModTwo basis) :
    torusPolyhedralOneChainFlatCosts (A.pushPolyhedralOneChainModTwo g x) = torusPolyhedralOneChainFlatCosts x := by
  refine Subset.antisymm ?_ (A.torusPolyhedralOneChainFlatCosts_subset_push g x)
  have h := A.torusPolyhedralOneChainFlatCosts_subset_push g⁻¹ (A.pushPolyhedralOneChainModTwo g x)
  rwa [← A.pushPolyhedralOneChainModTwo_mul, inv_mul_cancel, A.pushPolyhedralOneChainModTwo_one] at h

theorem norm_pushPolyhedralOneChainModTwo (g : G) (x : TorusPolyhedralOneChainsModTwo basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    ‖A.pushPolyhedralOneChainModTwo g x‖ = ‖x‖ := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  change sInf (torusPolyhedralOneChainFlatCosts (A.pushPolyhedralOneChainModTwo g x)) =
    sInf (torusPolyhedralOneChainFlatCosts x)
  rw [A.torusPolyhedralOneChainFlatCosts_push]

theorem isometry_pushPolyhedralOneChainModTwo (g : G) :
    letI := torusAmbientPolyhedralFlatGroup basis
    Isometry (A.pushPolyhedralOneChainModTwo g) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, A.norm_pushPolyhedralOneChainModTwo]

/-- Affine pushforward by a torus isometry extends to all ambient flat chains. -/
noncomputable def pushAmbientFlatChain (g : G) :
    letI := torusAmbientPolyhedralFlatGroup basis
    NormedAddGroupHom (TorusAmbientFlatChains basis) (TorusAmbientFlatChains basis) := by
  letI := torusAmbientPolyhedralFlatGroup basis
  exact ((A.pushPolyhedralOneChainModTwo g).mkNormedAddGroupHom 1
    (fun x => (A.norm_pushPolyhedralOneChainModTwo g x).le.trans_eq (one_mul _).symm)).completion

@[simp] theorem pushAmbientFlatChain_coe (g : G) (x : TorusPolyhedralOneChainsModTwo basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    A.pushAmbientFlatChain g (x : TorusAmbientFlatChains basis) =
      (A.pushPolyhedralOneChainModTwo g x : TorusAmbientFlatChains basis) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  exact NormedAddGroupHom.completion_coe _ x

theorem isometry_pushAmbientFlatChain (g : G) :
    letI := torusAmbientPolyhedralFlatGroup basis
    Isometry (A.pushAmbientFlatChain g) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  exact (A.isometry_pushPolyhedralOneChainModTwo g).completion_map

end MinMax.FlatTorus.AffineTorusAction
