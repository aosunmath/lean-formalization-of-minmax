import MinMax.FlatTorus.TorusEndpointMatching
import MinMax.FlatTorus.TorusPolyhedralEndpointMass
import MinMax.VolumeSpectrum.FiniteEndpointCuts

/-! # Separation of a finite mod-two endpoint from zero -/

namespace MinMax.FlatTorus

open MeasureTheory Metric Set Topology UniformSpace
open scoped ENNReal

variable {basis : LatticeBasis}

/-- If a finite distributional endpoint has one odd atom in a ball, its
radius is a lower bound for the variation of the original measure. -/
theorem HasTorusFiniteOrientedBoundary.le_variation_of_isolated_odd_atom
    {U : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation] {d : Torus basis →₀ ℤ}
    (hU : HasTorusFiniteOrientedBoundary U d) (a : Torus basis) {r : ℝ}
    (ha : (d a : ZMod 2) ≠ 0)
    (hOther : ∀ b, b ≠ a → dist b a < r → (d b : ZMod 2) = 0) :
    r ≤ U.variation.real univ := by
  classical
  obtain ⟨n, p, q, hd⟩ := exists_pairedEndpoints_of_degree_zero d hU.degree_eq_zero
  obtain ⟨σ, f, hf, hCost⟩ := exists_perm_lipschitzWith_one_sum_dist_eq_sum_sub p q
  have hMass := hU.pairing_cost_le_variation hd σ f hf hCost
  apply le_of_not_gt
  intro hSmall
  obtain ⟨t, ht, hSide⟩ := exists_ball_radius_avoiding_pairs p (fun i => q (σ i)) a (hMass.trans_lt hSmall)
  let g (b : Torus basis) : ZMod 2 := if dist b a < t then 1 else 0
  have hPair (i : Fin n) : g (q (σ i)) = g (p i) := by
    simp only [g, hSide i]
  have hZero : endpointEval g d = 0 := by
    rw [hd, map_sum]
    simp only [map_sub, endpointEval_single, one_zsmul, Finset.sum_sub_distrib]
    have hQ : (∑ i, g (q (σ i))) = ∑ i, g (q i) :=
      Fintype.sum_equiv σ _ _ fun _ => rfl
    rw [← hQ]
    simp only [hPair, sub_self]
  change (∑ b ∈ d.support, d b • g b) = 0 at hZero
  have haOne : g a = 1 := by simp [g, ht.1]
  rw [Finset.sum_eq_single a ?_ ?_, haOne, zsmul_eq_mul, mul_one] at hZero
  · exact ha hZero
  · intro b _ hba
    by_cases hb : dist b a < t
    · rw [show g b = 1 by simp [g, hb], zsmul_eq_mul, mul_one]
      exact hOther b hba (hb.trans ht.2)
    · rw [show g b = 0 by simp [g, hb], zsmul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, zero_zsmul]

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A finite endpoint chain with a nonzero mod-two coefficient has positive
endpoint flat norm. -/
theorem norm_torusPolyhedralEndpointGroup_pos_of_endpointModTwo_ne_zero
    (x : TorusPolyhedralOneChainsModTwo basis) (hx : torusPolyhedralEndpointModTwo basis x ≠ 0) :
    0 < ‖torusPolyhedralEndpointQuotientNormed basis x‖ := by
  classical
  let d := torusPolyhedralEndpointModTwo basis x
  obtain ⟨a, ha⟩ : ∃ a, d a ≠ 0 := by
    by_contra h
    apply hx
    ext a
    exact not_not.mp fun ha => h ⟨a, ha⟩
  let S : Set (Torus basis) := ↑(d.support.erase a)
  have hS : IsClosed S := (d.support.erase a).finite_toSet.isClosed
  have haS : a ∈ Sᶜ := by simp [S]
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hS.isOpen_compl a haS
  have hOther (b : Torus basis) (hba : b ≠ a) (hb : dist b a < r) : d b = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro h
    exact hBall hb (Finset.mem_erase.mpr ⟨hba, h⟩)
  refine hr.trans_le ?_
  rw [norm_torusPolyhedralEndpointGroup_eq_inf_mass]
  have hNE : (torusPolyhedralEndpointMassCosts (torusPolyhedralEndpointQuotientNormed basis x)).Nonempty := by
    obtain ⟨P, hP⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨_, P, congrArg (torusPolyhedralEndpointQuotientNormed basis) hP, rfl⟩
  apply le_csInf hNE
  rintro _ ⟨P, hP, rfl⟩
  have hEq : torusPolyhedralEndpointModTwo basis (torusPolyhedralOneChainModTwo basis P) = d :=
    (torusPolyhedralEndpointQuotient_eq_iff _ _).mp hP
  have hCoeff (b : Torus basis) : (torusPolyhedralEndpoint basis P b : ZMod 2) = d b := by
    exact congrArg (fun u : Torus basis →₀ ZMod 2 => u b) hEq
  have hSpec : HasTorusFiniteOrientedBoundary P.val (torusPolyhedralEndpoint basis P) := torusPolyhedralEndpoint_spec P
  refine hSpec.le_variation_of_isolated_odd_atom a ?_ ?_
  · rwa [hCoeff a]
  · intro b hba hb
    rw [hCoeff b, hOther b hba hb]

/-- The completed endpoint of a polyhedral chain vanishes exactly when its
finite endpoint coefficients vanish modulo two. -/
theorem torusAmbientEndpoint_polyhedral_eq_zero_iff (x : TorusPolyhedralOneChainsModTwo basis) :
    torusAmbientEndpoint basis (x : TorusAmbientFlatChains basis) = 0 ↔
      torusPolyhedralEndpointModTwo basis x = 0 := by
  change (torusPolyhedralEndpointQuotientNormed basis).completion (x : TorusAmbientFlatChains basis) = 0 ↔ _
  rw [NormedAddGroupHom.completion_coe]
  constructor
  · intro h
    by_contra hx
    have hNorm := norm_torusPolyhedralEndpointGroup_pos_of_endpointModTwo_ne_zero x hx
    rw [← Completion.norm_coe, h, norm_zero] at hNorm
    exact (lt_irrefl 0 hNorm).elim
  · intro h
    have he : torusPolyhedralEndpointQuotientNormed basis x = torusPolyhedralEndpointQuotientNormed basis 0 :=
      (torusPolyhedralEndpointQuotient_eq_iff _ _).mpr (by rw [h, map_zero])
    rw [he, map_zero, Completion.coe_zero]

end MinMax.FlatTorus
