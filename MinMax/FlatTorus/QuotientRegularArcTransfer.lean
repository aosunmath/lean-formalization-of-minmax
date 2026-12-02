import MinMax.FlatTorus.AffineAmbientArcEquivariance
import MinMax.FlatTorus.AffineAmbientOrbitTransfer
import MinMax.FlatTorus.QuotientRegularArcExtension
import MinMax.FlatTorus.QuotientRegularArcLifts

/-! # Ambient transfer from a regular quotient arc -/

namespace MinMax.FlatTorus.AffineTorusAction

open Set Topology unitInterval
open scoped NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The arc measures of two regular lifts differ by one affine pushforward. -/
theorem exists_pushArcGeneratedOneChain_eq_of_regularOrbitArcLifts {a b c d : Torus basis}
    (Γ : Path a b) (H : Path c d) (x y : Plane) (hx : (x : Torus basis) = a) (hy : (y : Torus basis) = c)
    {K : ℝ≥0} (hH : LipschitzWith K H)
    (hΓArc : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x Γ hx))
    (hHArc : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure y H hy)) :
    letI := A.torusMulAction
    (∀ t, torusOrbitProjection G basis (Γ t) = torusOrbitProjection G basis (H t)) →
    (∀ t ∈ Ioo (0 : I) 1, torusOrbitProjection G basis (H t) ∈ A.regularOrbitLocus) →
    ∃ g : G, (⟨torusPathVectorMeasure x Γ hx, hΓArc⟩ : torusArcGeneratedOneChains basis) =
      A.pushArcGeneratedOneChain g ⟨torusPathVectorMeasure y H hy, hHArc⟩ := by
  let _ := A.torusMulAction
  intro hOrbit hReg
  have hFree (t : I) (ht : t ∈ Ioo (0 : I) 1) (g : G) (hg : A.smulHomeomorph g (H t) = H t) : g = 1 := by
    have hStab := A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus (H t) (hReg t ht)
    have hm : g ∈ MulAction.stabilizer G (H t) := hg
    rwa [hStab, Subgroup.mem_bot] at hm
  obtain ⟨g, hg, _⟩ := A.existsUnique_affine_smul_of_arc_lifts
    (γ := Γ.toContinuousMap) (η := H.toContinuousMap) hFree hOrbit
  have ha : a = A.smulHomeomorph g c := Γ.source.symm.trans ((hg 0).trans (congrArg _ H.source))
  have hb : b = A.smulHomeomorph g d := Γ.target.symm.trans ((hg 1).trans (congrArg _ H.target))
  let P := H.map (A.smulHomeomorph g).continuous
  have hPath : Γ = P.cast ha hb := by
    ext t
    exact hg t
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  have hy' : ((v + A.linear g y : Plane) : Torus basis) = A.smulHomeomorph g c := by
    rw [← hy, A.smul_homeomorph_lift g v hv, add_comm v]
  have hSame : (⟨torusPathVectorMeasure x Γ hx, hΓArc⟩ :
      torusArcGeneratedOneChains basis) = A.pushArcGeneratedOneChain g ⟨_, hHArc⟩ := by
    apply Subtype.ext
    change torusPathVectorMeasure x Γ hx = A.pushVectorMeasure g (torusPathVectorMeasure y H hy)
    rw [hPath, A.pushVectorMeasure_torusPathVectorMeasure_affineImage g v hv H hy hy' hH]
    calc
      _ = torusPathVectorMeasure x P (hx.trans ha) := torusPathVectorMeasure_cast x P (hx.trans ha) ha hb
      _ = _ := torusPathVectorMeasure_eq_of_same_source x (v + A.linear g y) P (hx.trans ha) hy'
  exact ⟨g, hSame⟩

/-- Transferring the torus measure of a simple arc through all sheets in
the ambient mod-two completion is independent of the chosen lift. -/
theorem orbitAmbientTransfer_eq_of_regularOrbitArcLifts {a b c d : Torus basis}
    (Γ : Path a b) (H : Path c d) (x y : Plane) (hx : (x : Torus basis) = a) (hy : (y : Torus basis) = c)
    {K : ℝ≥0} (hH : LipschitzWith K H)
    (hΓArc : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x Γ hx))
    (hHArc : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure y H hy)) :
    letI := A.torusMulAction
    letI := torusAmbientPolyhedralFlatGroup basis
    (∀ t, torusOrbitProjection G basis (Γ t) = torusOrbitProjection G basis (H t)) →
    (∀ t ∈ Ioo (0 : I) 1, torusOrbitProjection G basis (H t) ∈ A.regularOrbitLocus) →
    A.orbitAmbientTransfer (torusArcGeneratedInAmbientCompletion basis ⟨_, hΓArc⟩) =
      A.orbitAmbientTransfer (torusArcGeneratedInAmbientCompletion basis ⟨_, hHArc⟩) := by
  let _ := A.torusMulAction
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro hOrbit hRegular
  obtain ⟨g, he⟩ := A.exists_pushArcGeneratedOneChain_eq_of_regularOrbitArcLifts
    Γ H x y hx hy hH hΓArc hHArc hOrbit hRegular
  rw [he, A.torusArcGeneratedInAmbientCompletion_push, A.orbitAmbientTransfer_push]

/-- Every simple Lipschitz quotient arc with regular interior admits a
simple Lipschitz torus lift carrying an oriented arc measure. -/
theorem exists_arcGeneratedMeasure_lift_of_regularOrbitArc : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (γ : C(I, TorusOrbit G basis)) (t₀ : Ioo (0 : ℝ) 1) (z : Torus basis) {K : ℝ≥0},
      LipschitzWith K γ → InjOn γ (Ioo (0 : I) 1) →
      (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
      torusOrbitProjection G basis z = γ ⟨t₀, Ioo_subset_Icc_self t₀.property⟩ →
      ∃ (a b : Torus basis) (Γ : Path a b) (x : Plane) (hx : (x : Torus basis) = a),
        LipschitzWith K Γ ∧ Γ ⟨t₀, Ioo_subset_Icc_self t₀.property⟩ = z ∧
        (∀ t, torusOrbitProjection G basis (Γ t) = γ t) ∧
        ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x Γ hx) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro γ t₀ z K hLip hInj hReg hz
  obtain ⟨Γ, hΓLip, hΓ₀, hΓ⟩ := A.exists_lipschitz_lift_of_regularOrbitArc γ t₀ z hLip hReg hz
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (Γ 0)
  let P : Path (Γ 0) (Γ 1) := ⟨Γ, rfl, rfl⟩
  refine ⟨Γ 0, Γ 1, P, x, hx, hΓLip, hΓ₀, hΓ, .arc x hx hΓLip ?_ (subset_univ _)⟩
  intro s hs t ht he
  exact hInj hs ht ((hΓ s).symm.trans ((congrArg (torusOrbitProjection G basis) he).trans (hΓ t)))

end MinMax.FlatTorus.AffineTorusAction
