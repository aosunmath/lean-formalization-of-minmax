import MinMax.FlatTorus.TorusEndpointMatching
import MinMax.FlatTorus.TorusPolyhedralEndpointMass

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
  let J (i : Fin n) := uIcc (dist (p i) a) (dist (q (σ i)) a)
  have hJ (i : Fin n) : (volume : Measure ℝ) (J i) ≤ ENNReal.ofReal (dist (p i) (q (σ i))) := by
    change volume (Icc (min (dist (p i) a) (dist (q (σ i)) a))
      (max (dist (p i) a) (dist (q (σ i)) a))) ≤ _
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    have h := abs_dist_sub_le (p i) (q (σ i)) a
    rcases le_total (dist (p i) a) (dist (q (σ i)) a) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)] at *
      linarith only [h]
    · rwa [max_eq_left hle, min_eq_right hle, ← abs_of_nonneg (sub_nonneg.mpr hle)]
  have hCover : ¬ Ioo (0 : ℝ) r ⊆ ⋃ i, J i := by
    intro hSub
    have hLe := (measure_mono (μ := (volume : Measure ℝ)) hSub).trans (measure_iUnion_le _)
    rw [Real.volume_Ioo, sub_zero, tsum_fintype] at hLe
    have h := hLe.trans (Finset.sum_le_sum fun i _ => hJ i)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)] at h
    have hSum : 0 ≤ ∑ i, dist (p i) (q (σ i)) := Finset.sum_nonneg fun _ _ => dist_nonneg
    have hR := (ENNReal.ofReal_le_ofReal_iff hSum).mp h
    exact (not_le_of_gt (hMass.trans_lt hSmall)) hR
  obtain ⟨t, ht, htOff⟩ := not_subset.mp hCover
  let g (b : Torus basis) : ZMod 2 := if dist b a < t then 1 else 0
  have hPair (i : Fin n) : g (q (σ i)) = g (p i) := by
    have hNo : t ∉ J i := fun h => htOff (mem_iUnion.mpr ⟨i, h⟩)
    have hSide : dist (q (σ i)) a < t ↔ dist (p i) a < t := by
      constructor
      · intro h
        by_contra h'
        apply hNo
        exact ⟨(min_le_right _ _).trans h.le, (le_of_not_gt h').trans (le_max_left _ _)⟩
      · intro h
        by_contra h'
        apply hNo
        exact ⟨(min_le_left _ _).trans h.le, (le_of_not_gt h').trans (le_max_right _ _)⟩
    simp only [g, hSide]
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
