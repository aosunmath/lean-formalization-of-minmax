import MinMax.FlatTorus.QuotientArcIntervalTransfer
import MinMax.FlatTorus.TorusArcSubdivision

/-! # Subdivision of the regular quotient arc transfer -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Set Topology unitInterval

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Splitting a simple quotient arc with a Lipschitz torus lift gives
transferred pieces whose sum is the original ambient transfer. -/
theorem exists_ambientTransfer_add_of_quotientArc_split : letI := A.torusMulAction
    letI := torusAmbientPolyhedralFlatGroup basis
    ∀ (γ : C(I, TorusOrbit G basis)) (z : TorusAmbientFlatChains basis) (t : I),
      InjOn γ (Ioo (0 : I) 1) → t ∈ Ioo (0 : I) 1 → A.HasAmbientQuotientArcTransfer γ z →
      ∃ z₀ z₁ : TorusAmbientFlatChains basis,
        A.HasAmbientQuotientArcTransfer (γ.comp (arcIntervalParameter 0 t)) z₀ ∧
        A.HasAmbientQuotientArcTransfer (γ.comp (arcIntervalParameter t 1)) z₁ ∧ z = z₀ + z₁ := by
  let _ := A.torusMulAction
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro γ z t hγ ht hZ
  obtain ⟨a, b, Γ, x, hx, K, hArc, hLip, hΓ, rfl⟩ := hZ
  have hΓInj : InjOn Γ (Ioo (0 : I) 1) := by
    intro s hs u hu he
    apply hγ hs hu
    rw [← hΓ s, ← hΓ u, he]
  let F := liftTorusPath basis x Γ hx
  let H := congrFun (liftTorusPath_lifts basis x Γ hx)
  obtain ⟨U, V, W, hU, hV, hW, hAdd⟩ :=
    torusArcGeneratedInAmbientCompletion_eq_add_of_subarc_split x Γ hx hLip hΓInj t ht
  let z₀ := A.orbitAmbientTransfer (torusArcGeneratedInAmbientCompletion basis V)
  let z₁ := A.orbitAmbientTransfer (torusArcGeneratedInAmbientCompletion basis W)
  refine ⟨z₀, z₁, ?_, ?_, ?_⟩
  · have hMeasure : ArcGeneratedMeasure (univ : Set (Torus basis))
        (torusPathVectorMeasure (F 0) (torusPathSubarc Γ 0 t) (H 0)) := hV ▸ V.property
    refine ⟨Γ 0, Γ t, torusPathSubarc Γ 0 t, F 0, H 0, K, hMeasure,
      lipschitzWith_torusPathSubarc hLip 0 t, fun u => hΓ (arcIntervalParameter 0 t u), ?_⟩
    rw [show (⟨_, hMeasure⟩ : torusArcGeneratedOneChains basis) = V from Subtype.ext hV.symm]
  · have hMeasure : ArcGeneratedMeasure (univ : Set (Torus basis))
        (torusPathVectorMeasure (F t) (torusPathSubarc Γ t 1) (H t)) := hW ▸ W.property
    refine ⟨Γ t, Γ 1, torusPathSubarc Γ t 1, F t, H t, K, hMeasure,
      lipschitzWith_torusPathSubarc hLip t 1, fun u => hΓ (arcIntervalParameter t 1 u), ?_⟩
    rw [show (⟨_, hMeasure⟩ : torusArcGeneratedOneChains basis) = W from Subtype.ext hW.symm]
  · rw [show (⟨_, hArc⟩ : torusArcGeneratedOneChains basis) = U from Subtype.ext hU.symm, hAdd, map_add]

/-- The regular quotient arc transfer is additive at an interior subdivision point. -/
theorem ambientTransfer_eq_add_of_regularQuotientArc_split : letI := A.torusMulAction
    letI := torusAmbientPolyhedralFlatGroup basis
    ∀ (γ : C(I, TorusOrbit G basis)) (t : I) (z z₀ z₁ : TorusAmbientFlatChains basis),
      InjOn γ (Ioo (0 : I) 1) → t ∈ Ioo (0 : I) 1 →
      (∀ u ∈ Ioo (0 : I) 1, γ u ∈ A.regularOrbitLocus) →
      A.HasAmbientQuotientArcTransfer γ z →
      A.HasAmbientQuotientArcTransfer (γ.comp (arcIntervalParameter 0 t)) z₀ →
      A.HasAmbientQuotientArcTransfer (γ.comp (arcIntervalParameter t 1)) z₁ → z = z₀ + z₁ := by
  let _ := A.torusMulAction
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro γ t z z₀ z₁ hγ ht hReg hz h₀ h₁
  obtain ⟨w₀, w₁, hw₀, hw₁, he⟩ := A.exists_ambientTransfer_add_of_quotientArc_split γ z t hγ ht hz
  have hLeft (u : I) (hu : u ∈ Ioo (0 : I) 1) :
      γ.comp (arcIntervalParameter 0 t) u ∈ A.regularOrbitLocus :=
    hReg _ (arcIntervalParameter_mem_interior ht.1 hu)
  have hRight (u : I) (hu : u ∈ Ioo (0 : I) 1) :
      γ.comp (arcIntervalParameter t 1) u ∈ A.regularOrbitLocus :=
    hReg _ (arcIntervalParameter_mem_interior ht.2 hu)
  rw [he, HasAmbientQuotientArcTransfer.unique A hLeft hw₀ h₀,
    HasAmbientQuotientArcTransfer.unique A hRight hw₁ h₁]

end MinMax.FlatTorus.AffineTorusAction
