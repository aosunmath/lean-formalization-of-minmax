import MinMax.FlatTorus.QuotientRelativeCountableArcs
import MinMax.FlatTorus.QuotientRelativeEndpointCompletion
import MinMax.FlatTorus.QuotientRegularArcRelativeBoundary

/-! # Endpoint of the countable regular-piece sum -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Set Topology UniformSpace unitInterval
open scoped NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

omit [Fintype G] in
private theorem exists_relativeChord_of_torusQuotientArcLift : letI := A.torusMulAction
    ∀ {γ : C(I, TorusOrbit G basis)} {x : TorusAmbientFlatChains basis},
      A.HasTorusQuotientArcLift γ x →
      ∃ u : A.RelativePolyhedralOneChains,
        A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion x) =
          (A.relativePolyhedralEndpointNormed u : Completion A.RelativePolyhedralEndpointGroup) ∧
        ∀ q : A.QuotientInteriorOrbit, A.relativePolyhedralBoundaryOne u q =
          (Finsupp.single (γ 1) (1 : ZMod 2) - Finsupp.single (γ 0) (1 : ZMod 2)) q.val := by
  let _ := A.torusMulAction
  rintro γ x ⟨a, b, Γ, z, hz, K, hArc, hLip, hΓ, rfl⟩
  let w := liftTorusPath basis z Γ hz 1
  let u := A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis z w))
  refine ⟨u, ?_, ?_⟩
  · rw [← A.relativeEndpointCompletion_coe]
    exact A.relativeEndpointCompletion_project_arc z Γ hz hLip hArc
  · intro q
    change A.relativePolyhedralBoundaryOne (A.projectRelativePolyhedralOne _) q = _
    have hStart : torusOrbitProjection G basis (z : Torus basis) = γ 0 :=
      (congrArg (torusOrbitProjection G basis) (hz.trans Γ.source.symm)).trans (hΓ 0)
    have hFinish : torusOrbitProjection G basis (w : Torus basis) = γ 1 :=
      (congrArg (torusOrbitProjection G basis) ((coe_liftTorusPath_one basis z Γ hz).trans Γ.target.symm)).trans (hΓ 1)
    rw [A.relativePolyhedralBoundaryOne_project, A.quotientRelativeEndpointOfPolyhedralLift_segment_apply,
      hStart, hFinish]

/-- In the completed relative chain complex, the boundary of the sum of
regular pieces consists of the two endpoints of the original arc, with
mirror endpoints discarded. -/
theorem relativeEndpointCompletion_tsum_projectRelativeRegularPieces
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) : letI := A.torusMulAction
    ∀ (γ : C(I, TorusOrbit G basis)), InjOn γ (Ioo (0 : I) 1) →
      let f : C(ℝ, TorusOrbit G basis) := ⟨γ ∘ projIcc 0 1 zero_le_one, γ.continuous.comp continuous_projIcc⟩
      let U := Ioo (0 : ℝ) 1 ∩ f ⁻¹' A.regularOrbitLocus
      ∀ (J : Set (ℝ × ℝ)) (X : J → TorusAmbientFlatChains basis),
        U = (⋃ p ∈ J, Ioo p.1 p.2) → J.PairwiseDisjoint (fun p => Ioo p.1 p.2) →
        (∀ p ∈ J, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) → (∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U) →
        (∀ p : J, A.HasTorusQuotientArcLift (A.affineRescaleArc f p.val.1 p.val.2) (X p)) →
        Summable (fun p => A.projectRelativePolyhedralOneCompletion (X p)) →
        ∀ (a b : Plane), torusOrbitProjection G basis (a : Torus basis) = f 0 →
          torusOrbitProjection G basis (b : Torus basis) = f 1 →
          A.relativeEndpointCompletion (∑' p, A.projectRelativePolyhedralOneCompletion (X p)) =
            A.relativeEndpointCompletion (A.projectRelativePolyhedralOne
              (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b))) := by
  classical
  let _ := A.torusMulAction
  intro γ hInj f U J X hCover hDis hBounds hEnds hX hSum a b ha hb
  let E := A.relativeEndpointCompletion
  let Q := A.relativePolyhedralEndpointNormed
  let C (p : J) := A.affineRescaleArc f p.val.1 p.val.2
  choose V hV hVEnds using fun p => A.exists_relativeChord_of_torusQuotientArcLift (hX p)
  have hC₀ (p : J) : C p 0 = f p.val.1 := by
    change f (p.val.1 + 0 * (p.val.2 - p.val.1)) = f p.val.1
    rw [zero_mul, add_zero]
  have hC₁ (p : J) : C p 1 = f p.val.2 := by
    change f (p.val.1 + 1 * (p.val.2 - p.val.1)) = f p.val.2
    rw [one_mul, add_sub_cancel]
  have hVEnds' (p : J) (q : A.QuotientInteriorOrbit) : A.relativePolyhedralBoundaryOne (V p) q =
      (Finsupp.single (f p.val.2) (1 : ZMod 2) - Finsupp.single (f p.val.1) (1 : ZMod 2)) q.val := by
    rw [← hC₀, ← hC₁]
    exact hVEnds p q
  let F := {p : J | f p.val.1 ∉ A.quotientMirrorLocus ∨ f p.val.2 ∉ A.quotientMirrorLocus}
  have hF : F.Finite := A.finite_regularPieces_with_relativeEndpoint hEff γ hInj J hCover hDis hBounds hEnds
  let s := hF.toFinset
  have hs (p : J) : p ∈ s ↔ p ∈ F := hF.mem_toFinset
  have hZero (p : J) (hp : p ∉ s) : E (A.projectRelativePolyhedralOneCompletion (X p)) = 0 := by
    rw [hV]
    have hm : f p.val.1 ∈ A.quotientMirrorLocus ∧ f p.val.2 ∈ A.quotientMirrorLocus :=
      not_or.mp (fun h => hp ((hs p).2 h)) |>.imp not_not.mp not_not.mp
    have hz : Q (V p) = 0 := by
      apply (QuotientAddGroup.eq_zero_iff _).2
      change A.relativePolyhedralBoundaryOne (V p) = 0
      ext q
      have h₀ : f p.val.1 ≠ q.val := fun h => q.property (h ▸ hm.1)
      have h₁ : f p.val.2 ≠ q.val := fun h => q.property (h ▸ hm.2)
      rw [hVEnds', Finsupp.sub_apply, Finsupp.single_eq_of_ne' h₀, Finsupp.single_eq_of_ne' h₁,
        Finsupp.zero_apply, sub_zero]
    rw [hz, Completion.coe_zero]
  rw [← (hSum.hasSum.map E E.continuous).tsum_eq]
  simp only [Function.comp_apply]
  rw [tsum_eq_sum (s := s) hZero]
  change (∑ p ∈ s, A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion (X p))) = _
  simp_rw [hV]
  rw [A.relativeEndpointCompletion_coe]
  have hSumCoe :
      (∑ p ∈ s, (Q (V p) : Completion A.RelativePolyhedralEndpointGroup)) =
        (Q (∑ p ∈ s, V p) : Completion A.RelativePolyhedralEndpointGroup) := by
    let j : A.RelativePolyhedralEndpointGroup →+ Completion A.RelativePolyhedralEndpointGroup := Completion.toCompl
    exact (map_sum (j.comp Q.toAddMonoidHom) V s).symm
  change (∑ p ∈ s, (Q (V p) : Completion A.RelativePolyhedralEndpointGroup)) = _
  rw [hSumCoe]
  apply congrArg (fun v : A.RelativePolyhedralEndpointGroup => (v : Completion A.RelativePolyhedralEndpointGroup))
  apply (A.relativePolyhedralEndpointNormed_eq_iff (∑ p ∈ s, V p) _).2
  ext q
  let Bq := (Finsupp.applyAddHom (M := ZMod 2) q).comp A.relativePolyhedralBoundaryOne
  have hEval : A.relativePolyhedralBoundaryOne (∑ p ∈ s, V p) q =
      ∑ p ∈ s, A.relativePolyhedralBoundaryOne (V p) q := map_sum Bq V s
  rw [hEval, A.relativePolyhedralBoundaryOne_project,
    A.quotientRelativeEndpointOfPolyhedralLift_segment_apply, ha, hb]
  let P₀ := {p : J | f p.val.1 = q.val}
  let P₁ := {p : J | f p.val.2 = q.val}
  have hP₀ : (↑(s.filter fun p => f p.val.1 = q.val) : Set J) = P₀ := by
    ext p
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, P₀]
    exact ⟨And.right, fun h => ⟨(hs p).2 (Or.inl (h.symm ▸ q.property)), h⟩⟩
  have hP₁ : (↑(s.filter fun p => f p.val.2 = q.val) : Set J) = P₁ := by
    ext p
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, P₁]
    exact ⟨And.right, fun h => ⟨(hs p).2 (Or.inr (h.symm ▸ q.property)), h⟩⟩
  have hParity := (A.regularPieces_endpoint_count_eq_projected_boundary
    hEff γ hInj J hCover hDis hBounds hEnds q.val q.property).2.2
  change (P₁.ncard : ZMod 2) - (P₀.ncard : ZMod 2) = _ at hParity
  have hCount (g : J → TorusOrbit G basis) :
      (∑ p ∈ s, Finsupp.single (g p) (1 : ZMod 2) q.val) =
        ((s.filter fun p => g p = q.val).card : ZMod 2) := by
    simp only [Finsupp.single_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [hVEnds', Finsupp.sub_apply, Finset.sum_sub_distrib, hCount]
  rw [← ncard_coe_finset, ← ncard_coe_finset, hP₁, hP₀]
  exact hParity

end MinMax.FlatTorus.AffineTorusAction
