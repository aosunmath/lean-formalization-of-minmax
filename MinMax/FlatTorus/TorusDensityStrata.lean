import MinMax.FlatTorus.TorusDensityClosedGraph
import MinMax.FlatTorus.HomologyStrata

/-!
# Realized half-label strata in the torus density model

A uniform mass bound gives a finite common set of realized labels.
The density closed-graph theorem then gives the closed loci and the
relative closedness on each cardinality layer.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Reversing a representative preserves its mass and density parity class. -/
theorem IsTorusDensityRepresentative.neg {U : VectorMeasure (Torus basis) Plane}
    {σ : IndicatorFilling.ComplementQuotient (latticeArea basis)} {m : ℝ}
    (h : IsTorusDensityRepresentative U σ m) : IsTorusDensityRepresentative (-U) σ m := by
  let := h.finiteVariation
  have hFin : IsFiniteMeasure (-U).variation := by
    rw [VectorMeasure.variation_neg]
    infer_instance
  obtain ⟨z, hz⟩ := h.evenLabel
  obtain ⟨u, hu, hσ⟩ := h.parity
  have hInt : ∀ᵐ q ∂latticeArea basis, ∃ j : ℤ, (-u) q = j := by
    filter_upwards [Lp.coeFn_neg u, hu.1] with q hq ⟨j, hj⟩
    exact ⟨-j, by rw [hq, Pi.neg_apply, hj, Int.cast_neg]⟩
  have hRelative : HasTorusRelativeDensity (-U) (-u) := by
    refine ⟨hInt, fun ω hω => ?_⟩
    rw [map_neg, hu.2 ω hω, vectorMeasureOneFormEval_neg, neg_apply]
    simp only [latticeReferenceEval, map_neg, Finsupp.neg_apply, neg_mul]
    ring
  refine ⟨hFin, ⟨-z, ?_⟩, ⟨-u, hRelative, ?_⟩, ?_⟩
  · rw [neg_apply, hz]
    exact (smul_neg _ _).symm
  · rw [← hσ]
    apply (densityParityFilling_project_eq_iff_even_areaDensityBoundary (-u) u hInt hu.1).mpr
    refine ⟨-u, hInt, fun ω hω => ?_⟩
    rw [map_neg]
    ring
  · rw [VectorMeasure.variation_neg, h.mass]

/-- The half-label of a density representative has length at most half its mass. -/
theorem IsTorusDensityRepresentative.two_mul_norm_halfLabel_le
    {U : VectorMeasure (Torus basis) Plane} {σ : IndicatorFilling.ComplementQuotient (latticeArea basis)}
    {m : ℝ} (h : IsTorusDensityRepresentative U σ m) {z : lattice basis}
    (hz : U univ = (2 : ℝ) • (z : Plane)) : 2 * ‖(z : Plane)‖ ≤ m := by
  let := h.finiteVariation
  have hNorm := U.enorm_measure_le_variation univ
  rw [← ofReal_norm, hz, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hNorm
  have hb := ENNReal.toReal_mono (measure_ne_top U.variation univ) hNorm
  rwa [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (norm_nonneg _)), ← measureReal_def, h.mass] at hb

/-- A prescribed half-label is realized on a closed locus in a continuous
family of finite indicator boundaries and boundary masses. -/
theorem isClosed_realizes_torusDensity_halfLabel {X : Type*} [TopologicalSpace X] [SequentialSpace X]
    (f : X → IndicatorFilling (latticeArea basis)) (W : X → VectorMeasure (Torus basis) Plane)
    [∀ x, IsFiniteMeasure (W x).variation]
    (hW : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (W x) ω.val)
    (hClass : Continuous (fun x => IndicatorFilling.project (latticeArea basis) (f x)))
    (hMass : Continuous (fun x => (W x).variation.real univ)) (z : lattice basis) :
    IsClosed {x | ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) (f x))
        ((W x).variation.real univ) ∧ U univ = (2 : ℝ) • (z : Plane)} := by
  apply isSeqClosed_iff_isClosed.mp
  intro x y hx hxy
  choose U hU hLabel using hx
  obtain ⟨V, k, _, _, hV, hL, _, _, _, _⟩ :=
    exists_subseq_torusDensityRepresentatives_of_mass_limit U
      (fun n => IndicatorFilling.project (latticeArea basis) (f (x n)))
      (fun n => (W (x n)).variation.real univ) hU (f y) (W y) (hW y)
      ((hClass.tendsto y).comp hxy) ((hMass.tendsto y).comp hxy)
  exact ⟨V, hV, (hL 0).symm.trans (hLabel (k 0))⟩

set_option maxHeartbeats 1000000 in
/-- The nonzero half-label sets for a bounded family of density boundaries
have a common finite bound, are stable under negation, and satisfy the three
closedness conclusions of the homology strata. -/
theorem exists_torusDensity_homologyStrata {X : Type*} [TopologicalSpace X] [SequentialSpace X]
    (f : X → IndicatorFilling (latticeArea basis)) (W : X → VectorMeasure (Torus basis) Plane)
    [∀ x, IsFiniteMeasure (W x).variation]
    (hW : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (W x) ω.val)
    (hClass : Continuous (fun x => IndicatorFilling.project (latticeArea basis) (f x)))
    (hMass : Continuous (fun x => (W x).variation.real univ))
    {B : ℝ} (hB : ∀ x, (W x).variation.real univ ≤ B) :
    ∃ (classes : X → Finset (lattice basis)) (all : Finset (lattice basis)),
      (∀ x, classes x ⊆ all) ∧ (∀ x, 0 ∉ classes x) ∧
      (∀ x z, z ∈ classes x → -z ∈ classes x) ∧
      (∀ x z, z ∈ classes x ↔ z ≠ 0 ∧ ∃ U : VectorMeasure (Torus basis) Plane,
        IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) (f x))
          ((W x).variation.real univ) ∧ U univ = (2 : ℝ) • (z : Plane)) ∧
      (∀ z, IsClosed {x | z ∈ classes x}) ∧
      (∀ S, IsClosed {x | S ⊆ classes x}) ∧
      (∀ k, IsClosed {x | ∃ j ≥ k, (classes x).card = 2 * j}) ∧
      ∀ S k, S.card = 2 * k →
        IsClosed {x : {x : X // (classes x).card = 2 * k} | classes x.val = S} := by
  classical
  let μ := latticeArea basis
  let realizes (x : X) (z : lattice basis) :=
    ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (IndicatorFilling.project μ (f x)) ((W x).variation.real univ) ∧
        U univ = (2 : ℝ) • (z : Plane)
  let S := Metric.closedBall (0 : Plane) (B / 2)
  let hS := finite_lattice_inter basis (s := S) Metric.isBounded_closedBall
  let all := hS.toFinset
  let classes (x : X) := all.filter (fun z => z ≠ 0 ∧ realizes x z)
  have hBound (x : X) (z : lattice basis) (hz : realizes x z) : z ∈ all := by
    obtain ⟨U, hU, hLabel⟩ := hz
    apply hS.mem_toFinset.mpr
    change (z : Plane) ∈ S
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith only [hU.two_mul_norm_halfLabel_le hLabel, hB x]
  have hMem (x : X) (z : lattice basis) : z ∈ classes x ↔ z ≠ 0 ∧ realizes x z := by
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hBound x z h.2, h⟩⟩
  have hz (x : X) : 0 ∉ classes x := fun h => ((hMem x 0).mp h).1 rfl
  have hn (x : X) (z : lattice basis) (h : z ∈ classes x) : -z ∈ classes x := by
    obtain ⟨hz', U, hU, hLabel⟩ := (hMem x z).mp h
    refine (hMem x (-z)).mpr ⟨neg_ne_zero.mpr hz', -U, hU.neg, ?_⟩
    rw [neg_apply, hLabel]
    exact (smul_neg _ _).symm
  have hSub (x : X) : classes x ⊆ all := Finset.filter_subset _ _
  have hClosed (z : lattice basis) : IsClosed {x | z ∈ classes x} := by
    by_cases h : z = 0
    · subst z
      simp only [Set.ofPred_false, hz, isClosed_empty]
    · have he : {x | z ∈ classes x} = {x | realizes x z} :=
        Set.ext fun x => (hMem x z).trans (and_iff_right h)
      rw [he]
      exact isClosed_realizes_torusDensity_halfLabel f W hW hClass hMass z
  refine ⟨classes, all, hSub, hz, hn, hMem, hClosed,
    HomologyStrata.isClosed_realizes_all classes hClosed, ?_, ?_⟩
  · exact HomologyStrata.isClosed_evenLayers_ge classes hClosed all hSub
      (fun x => LatticePolygon.card_eq_two_mul_of_neg_mem (classes x) (hz x) (hn x))
  · exact fun S k hS => HomologyStrata.isClosed_exact_on_cardLayer classes hClosed S (2 * k) hS

end MinMax.FlatTorus
