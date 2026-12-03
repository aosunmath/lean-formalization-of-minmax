import MinMax.FlatTorus.QuotientConePoints
import MinMax.FlatTorus.QuotientRelativeEndpointMass
import MinMax.FlatTorus.TorusEndpointPreservingArcApproximation
import MinMax.VolumeSpectrum.FiniteEndpointCuts

/-! # Separation of finite endpoints on an affine quotient -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set Topology UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- An isolated relative endpoint in a ball away from mirrors gives
a lower bound on the mass of any oriented torus chain projecting to it. -/
theorem le_polyhedral_mass_of_isolated_relative_endpoint :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (U : torusPolyhedralOneChains basis) (a : A.QuotientInteriorOrbit) {r : ℝ},
      let d := A.quotientRelativeEndpointOfPolyhedralLift (torusPolyhedralOneChainModTwo basis U)
      ball a.val r ⊆ A.quotientMirrorLocusᶜ → d a ≠ 0 →
      (∀ b : A.QuotientInteriorOrbit, b ≠ a → dist b.val a.val < r → d b = 0) →
      r ≤ U.val.variation.real univ := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro U a r d hBall ha hOther
  let π := torusOrbitProjection G basis
  let δ := torusPolyhedralEndpoint basis U
  let D := Finsupp.mapDomain π δ
  have hCoeff (b : A.QuotientInteriorOrbit) : (D b.val : ZMod 2) = d b := by
    let M := Int.castAddHom (ZMod 2)
    change (Finsupp.mapRange M M.map_zero D) b.val =
      (Finsupp.mapDomain π (torusPolyhedralEndpointModTwo basis (torusPolyhedralOneChainModTwo basis U))) b.val
    rw [torusPolyhedralEndpointModTwo_mk]
    exact congrArg (fun e : TorusOrbit G basis →₀ ZMod 2 => e b.val)
      (Finsupp.mapDomain_mapRange π δ M M.map_zero M.map_add).symm
  have hU : HasTorusFiniteOrientedBoundary U.val δ := torusPolyhedralEndpoint_spec U
  obtain ⟨n, p, q, hd⟩ := exists_pairedEndpoints_of_degree_zero δ hU.degree_eq_zero
  obtain ⟨σ, f, hf, hCost⟩ := exists_perm_lipschitzWith_one_sum_dist_eq_sum_sub p q
  have hMass := hU.pairing_cost_le_variation hd σ f hf hCost
  apply le_of_not_gt
  intro hSmall
  have hQuot : (∑ i, dist (π (p i)) (π (q (σ i)))) < r := by
    apply lt_of_le_of_lt _ (hMass.trans_lt hSmall)
    exact Finset.sum_le_sum fun i _ => by
      have hπ : LipschitzWith 1 π := A.lipschitzWith_orbitProjection
      exact (hπ.dist_le_mul (p i) (q (σ i))).trans_eq (by simp)
  obtain ⟨t, ht, hSide⟩ := exists_ball_radius_avoiding_pairs (π ∘ p) (π ∘ q ∘ σ) a.val hQuot
  let g (b : TorusOrbit G basis) : ZMod 2 := if dist b a.val < t then 1 else 0
  let E : (TorusOrbit G basis →₀ ℤ) →+ ZMod 2 := Finsupp.liftAddHom fun b =>
    { toFun := fun k => k • g b, map_zero' := zero_zsmul _, map_add' := fun i j => add_zsmul _ i j }
  have hSingle (b : TorusOrbit G basis) : E (Finsupp.single b 1) = g b := by
    change Finsupp.liftAddHom _ (Finsupp.single b (1 : ℤ)) = g b
    rw [Finsupp.liftAddHom_apply_single]
    exact one_zsmul (g b)
  have hD : D = ∑ i, (Finsupp.single (π (q i)) 1 - Finsupp.single (π (p i)) 1) := by
    change Finsupp.mapDomain.addMonoidHom π δ = _
    rw [hd, map_sum]
    simp only [map_sub, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  have hPair (i : Fin n) : g (π (q (σ i))) = g (π (p i)) := by
    simpa only [g, Function.comp_apply] using if_congr (hSide i).symm rfl rfl
  have hZero : E D = 0 := by
    rw [hD, map_sum]
    simp only [map_sub, hSingle, Finset.sum_sub_distrib]
    have hQ : (∑ i, g (π (q (σ i)))) = ∑ i, g (π (q i)) := Fintype.sum_equiv σ _ _ fun _ => rfl
    rw [← hQ]
    simp only [hPair, sub_self]
  change (∑ b ∈ D.support, D b • g b) = 0 at hZero
  have hOne : g a.val = 1 := by simp [g, ht.1]
  rw [Finset.sum_eq_single a.val ?_ ?_, hOne, zsmul_eq_mul, mul_one, hCoeff a] at hZero
  · exact ha hZero
  · intro b _ hba
    by_cases hb : dist b a.val < t
    · have hInside : dist b a.val < r := hb.trans ht.2
      let b' : A.QuotientInteriorOrbit := ⟨b, hBall hInside⟩
      rw [show g b = 1 by simp [g, hb], zsmul_eq_mul, mul_one, show (D b : ZMod 2) = d b' from hCoeff b']
      exact hOther b' (fun h => hba (congrArg Subtype.val h)) hInside
    · simp [g, hb]
  · intro hb
    rw [Finsupp.notMem_support_iff.mp hb, zero_zsmul]

/-- A nonzero finite relative endpoint has positive endpoint norm. This
includes an odd endpoint at an interior cone. -/
theorem norm_relativePolyhedralEndpoint_pos_of_boundary_ne_zero :
    letI := A.torusMulAction
    ∀ x : A.RelativePolyhedralOneChains, A.relativePolyhedralBoundaryOne x ≠ 0 →
      0 < ‖A.relativePolyhedralEndpointNormed x‖ := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro x hx
  let d := A.relativePolyhedralBoundaryOne x
  obtain ⟨a, ha⟩ : ∃ a, d a ≠ 0 := by
    by_contra! h
    apply hx
    ext a
    exact h a
  let S : Set (TorusOrbit G basis) := ↑((d.support.erase a).image Subtype.val)
  have hS : IsClosed S := ((d.support.erase a).image Subtype.val).finite_toSet.isClosed
  have haS : a.val ∉ S := by
    intro ha'
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp (show a.val ∈ (d.support.erase a).image Subtype.val from ha')
    exact (Finset.mem_erase.mp hb).1 (Subtype.ext he)
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp ((A.isClosed_quotientMirrorLocus.union hS).isOpen_compl)
    a.val (fun ha' => ha'.elim a.property haS)
  refine hr.trans_le ?_
  rw [A.norm_relativePolyhedralEndpointGroup_eq_sInf_mass]
  have hNE : (A.relativePolyhedralEndpointMassCosts (A.relativePolyhedralEndpointNormed x)).Nonempty := by
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective v
    exact ⟨_, U, rfl, rfl⟩
  apply le_csInf hNE
  rintro _ ⟨U, hEq, rfl⟩
  have hD : A.quotientRelativeEndpointOfPolyhedralLift (torusPolyhedralOneChainModTwo basis U) = d := by
    rw [← A.relativePolyhedralBoundaryOne_project]
    exact (A.relativePolyhedralEndpointNormed_eq_iff _ _).mp hEq
  apply A.le_polyhedral_mass_of_isolated_relative_endpoint U a (fun _ hb hm => hBall hb (Or.inl hm))
  · rwa [hD]
  · intro b hba hb
    rw [hD]
    apply Finsupp.notMem_support_iff.mp
    exact fun hd => hBall hb (Or.inr (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hd⟩, rfl⟩))

/-- On finite relative chains, the continuous endpoint vanishes exactly
when all finite interior endpoint coefficients vanish. -/
theorem relativeEndpointCompletion_polyhedral_eq_zero_iff :
    letI := A.torusMulAction
    ∀ x : A.RelativePolyhedralOneChains,
      A.relativeEndpointCompletion (x : Completion A.RelativePolyhedralOneChains) = 0 ↔
        A.relativePolyhedralBoundaryOne x = 0 := by
  let _ := A.torusMulAction
  intro x
  rw [A.relativeEndpointCompletion_coe]
  constructor
  · intro h
    by_contra hne
    have hPos := A.norm_relativePolyhedralEndpoint_pos_of_boundary_ne_zero x hne
    have hNorm : ‖(A.relativePolyhedralEndpointNormed x : Completion A.RelativePolyhedralEndpointGroup)‖ = 0 := by
      rw [h, norm_zero]
    rw [Completion.norm_coe] at hNorm
    exact hPos.ne' hNorm
  · intro h
    have h0 : A.relativePolyhedralEndpointNormed x = 0 :=
      (A.relativePolyhedralEndpointNormed_eq_iff x 0).mpr (by simpa only [map_zero] using h)
    rw [h0, Completion.coe_zero]

/-- The projection of a rectifiable torus chain with finite signed endpoint
is a completed relative cycle exactly when the interior projected endpoint
counts are even. This includes all interior cone orbits. -/
theorem relativeEndpointCompletion_project_rectifiable_eq_zero_iff
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) :
    letI := A.torusMulAction
    A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion R.modTwoClass) = 0 ↔
      A.projectRelativeEndpoints (d.mapRange (Int.castAddHom (ZMod 2)) (map_zero _)) = 0 := by
  let _ := A.torusMulAction
  obtain ⟨P, hP, _⟩ := hR.exists_polyhedral_correction
  let x := torusPolyhedralOneChainModTwo basis P
  have hEq : A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion R.modTwoClass) =
      A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion (x : TorusAmbientFlatChains basis)) := by
    rw [A.relativeEndpointCompletion_project, A.relativeEndpointCompletion_project,
      torusAmbientEndpoint_rectifiable_eq_of_exact_boundary R d hR P hP]
  rw [hEq, A.projectRelativePolyhedralOneCompletion_coe, A.relativeEndpointCompletion_polyhedral_eq_zero_iff,
    A.relativePolyhedralBoundaryOne_project]
  change A.projectRelativeEndpoints (torusPolyhedralEndpointModTwo basis x) = 0 ↔ _
  rw [show x = torusPolyhedralOneChainModTwo basis P from rfl, torusPolyhedralEndpointModTwo_mk, hP]
  rfl

end MinMax.FlatTorus.AffineTorusAction
