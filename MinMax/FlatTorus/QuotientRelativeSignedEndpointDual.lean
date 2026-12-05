import MinMax.FlatTorus.QuotientRelativeEndpointCollapsedCost
import MinMax.VolumeSpectrum.FlatCurrentAtomicTests

/-!
# Finite signed endpoint dual bounds

This module composes finite matching calibration with the relative endpoint
pair estimate.  The input families list the negative and positive atoms of a
degree-zero signed endpoint chain, with repetitions.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Metric Set

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem sum_pair_comp_perm {X : Type*} [DecidableEq X] {n : ℕ}
    (p q : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    (∑ i, (Finsupp.single (q (σ i)) (1 : ZMod 2) -
      Finsupp.single (p i) (1 : ZMod 2))) =
    ∑ i, (Finsupp.single (q i) (1 : ZMod 2) -
      Finsupp.single (p i) (1 : ZMod 2)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  simpa only [Function.comp_apply] using
    Equiv.sum_comp σ (fun i => Finsupp.single (q i) (1 : ZMod 2))

private theorem norm_relativePolyhedralEndpoint_le_sum_pairCosts :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ {n : ℕ} (p q : Fin n → TorusOrbit G basis) (c : Fin n → ℝ)
      (u : A.RelativePolyhedralOneChains),
      (∀ i (v : A.RelativePolyhedralOneChains),
        (∀ y : A.QuotientInteriorOrbit, A.relativePolyhedralBoundaryOne v y =
          (Finsupp.single (q i) (1 : ZMod 2) -
            Finsupp.single (p i) (1 : ZMod 2)) y.val) →
        ‖A.relativePolyhedralEndpointNormed v‖ ≤ c i) →
      (∀ y : A.QuotientInteriorOrbit, A.relativePolyhedralBoundaryOne u y =
        (∑ i, (Finsupp.single (q i) (1 : ZMod 2) -
          Finsupp.single (p i) (1 : ZMod 2))) y.val) →
      ‖A.relativePolyhedralEndpointNormed u‖ ≤ ∑ i, c i := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  intro n p q c u hPair hu
  choose U _ hU using fun i => A.exists_relativePolyhedralLift_between (p i) (q i)
  let v (i : Fin n) :=
    A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis (U i))
  have hv (i : Fin n) : ∀ y : A.QuotientInteriorOrbit,
      A.relativePolyhedralBoundaryOne (v i) y =
        (Finsupp.single (q i) (1 : ZMod 2) -
          Finsupp.single (p i) (1 : ZMod 2)) y.val := hU i
  have hagree : A.relativePolyhedralEndpointNormed u =
      A.relativePolyhedralEndpointNormed (∑ i, v i) := by
    apply (A.relativePolyhedralEndpointNormed_eq_iff u (∑ i, v i)).mpr
    ext y
    rw [map_sum, hu]
    change (Finsupp.applyAddHom y.val)
        (∑ i, (Finsupp.single (q i) (1 : ZMod 2) -
          Finsupp.single (p i) (1 : ZMod 2))) =
      (Finsupp.applyAddHom y) (∑ i, A.relativePolyhedralBoundaryOne (v i))
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (hv i y).symm
  calc
    ‖A.relativePolyhedralEndpointNormed u‖ =
        ‖A.relativePolyhedralEndpointNormed (∑ i, v i)‖ := congrArg norm hagree
    _ = ‖∑ i, A.relativePolyhedralEndpointNormed (v i)‖ := by rw [map_sum]
    _ ≤ ∑ i, ‖A.relativePolyhedralEndpointNormed (v i)‖ := by
      simpa only [Finset.sum_const_zero, add_zero] using
        norm_sum_le Finset.univ (fun i => A.relativePolyhedralEndpointNormed (v i))
    _ ≤ ∑ i, c i := Finset.sum_le_sum fun i _ => hPair i (v i) (hv i)

/-- A finite list of negative and positive atoms controls the relative
endpoint norm by testing its signed evaluation on all unit-Lipschitz
mirror-zero functions.  The theorem treats empty and nonempty mirror loci. -/
theorem norm_relativePolyhedralEndpoint_le_of_signedAtomFamilies :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ {n : ℕ} (p q : Fin n → TorusOrbit G basis)
      (u : A.RelativePolyhedralOneChains) (C : ℝ),
      (∀ y : A.QuotientInteriorOrbit, A.relativePolyhedralBoundaryOne u y =
        (∑ i, (Finsupp.single (q i) (1 : ZMod 2) -
          Finsupp.single (p i) (1 : ZMod 2))) y.val) →
      (∀ f : TorusOrbit G basis → ℝ, LipschitzWith 1 f →
        (∀ x ∈ A.quotientMirrorLocus, f x = 0) →
        (∑ i, (f (q i) - f (p i))) ≤ C) →
      ‖A.relativePolyhedralEndpointNormed u‖ ≤ C := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  intro n p q u C hu hC
  by_cases hM : A.quotientMirrorLocus.Nonempty
  · obtain ⟨σ, f, hf, hfM, hcal⟩ :=
      MinMax.exists_perm_mirrorZero_lipschitzWith_one_sum_mirrorCollapsedDist_eq_sum_sub
        hM p q
    have huσ : ∀ y : A.QuotientInteriorOrbit, A.relativePolyhedralBoundaryOne u y =
        (∑ i, (Finsupp.single (q (σ i)) (1 : ZMod 2) -
          Finsupp.single (p i) (1 : ZMod 2))) y.val := by
      intro y
      rw [sum_pair_comp_perm p q σ]
      exact hu y
    have hnorm := A.norm_relativePolyhedralEndpoint_le_sum_pairCosts
      p (q ∘ σ) (fun i => MinMax.mirrorCollapsedDist A.quotientMirrorLocus (p i) (q (σ i)))
      u (fun i v hv =>
        A.norm_relativePolyhedralEndpoint_le_mirrorCollapsedDist_of_pair hM (p i) (q (σ i)) v hv)
      huσ
    apply hnorm.trans
    calc
      (∑ i, MinMax.mirrorCollapsedDist A.quotientMirrorLocus (p i) (q (σ i))) =
          ∑ i, (f (q i) - f (p i)) := hcal
      _ ≤ C := hC f hf hfM
  · have hMempty : A.quotientMirrorLocus = ∅ := not_nonempty_iff_eq_empty.mp hM
    obtain ⟨σ, f, hf, hcal⟩ :=
      MinMax.exists_perm_lipschitzWith_one_sum_dist_eq_sum_sub p q
    have huσ : ∀ y : A.QuotientInteriorOrbit, A.relativePolyhedralBoundaryOne u y =
        (∑ i, (Finsupp.single (q (σ i)) (1 : ZMod 2) -
          Finsupp.single (p i) (1 : ZMod 2))) y.val := by
      intro y
      rw [sum_pair_comp_perm p q σ]
      exact hu y
    have hnorm := A.norm_relativePolyhedralEndpoint_le_sum_pairCosts
      p (q ∘ σ) (fun i => dist (p i) (q (σ i))) u
      (fun i v hv => A.norm_relativePolyhedralEndpoint_le_dist_of_pair (p i) (q (σ i)) v hv)
      huσ
    apply hnorm.trans
    rw [hcal]
    exact hC f hf (by simp [hMempty])

/-- The relative endpoint norm of a finite chain is bounded by every common
upper bound for the evaluations of its degree-zero signed endpoint chain on
unit-Lipschitz tests vanishing on the mirror locus. -/
theorem norm_relativePolyhedralEndpoint_le_of_finiteSignedAtom :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (d : TorusOrbit G basis →₀ ℤ),
      d.sum (fun _ k => k) = 0 →
      ∀ (u : A.RelativePolyhedralOneChains) (C : ℝ),
      (∀ y : A.QuotientInteriorOrbit, A.relativePolyhedralBoundaryOne u y =
        (d y.val : ZMod 2)) →
      (∀ f : TorusOrbit G basis → ℝ, LipschitzWith 1 f →
        (∀ x ∈ A.quotientMirrorLocus, f x = 0) →
        MinMax.flatCurrentAtomEval f d ≤ C) →
      ‖A.relativePolyhedralEndpointNormed u‖ ≤ C := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  intro d hd u C hu hC
  have hdDegree : MinMax.finiteAtomicDegree d = 0 := by
    change d.sum (fun _ k => (AddMonoidHom.id ℤ) k) = 0
    simpa using hd
  obtain ⟨n, p, q, hdPair⟩ := MinMax.exists_pairedAtoms_of_degree_zero d hdDegree
  apply A.norm_relativePolyhedralEndpoint_le_of_signedAtomFamilies p q u C
  · intro y
    rw [hu y]
    have hpoint := congrArg (fun e : TorusOrbit G basis →₀ ℤ => (e y.val : ZMod 2)) hdPair
    simpa [Finsupp.single_apply] using hpoint
  · intro f hf hfM
    have hEval : (∑ i, (f (q i) - f (p i))) = MinMax.flatCurrentAtomEval f d := by
      rw [hdPair, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sub]
      simp [MinMax.flatCurrentAtomEval]
    rw [hEval]
    exact hC f hf hfM

end MinMax.FlatTorus.AffineTorusAction
