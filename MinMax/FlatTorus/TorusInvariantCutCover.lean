import MinMax.FlatTorus.AffinePerimeterSymmetry
import MinMax.FlatTorus.TorusCutCover
import MinMax.FlatTorus.TorusLevelNullCuts

/-!
# Invariant cut regions for a finite affine quotient

Averaging a differentiable cutoff over the affine group preserves its
plateaus on invariant sets. Its middle levels give cut regions supported
in inverse images of small quotient balls.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology

/-- A fixed finite covering net, chosen using the radius alone. -/
private theorem exists_torusCutCoverCenters (basis : LatticeBasis) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset (Torus basis), (univ : Set (Torus basis)) ⊆ ⋃ x ∈ s, ball x (r / 2) :=
  isCompact_univ.elim_finite_subcover (fun x : Torus basis => ball x (r / 2))
    (fun _ => isOpen_ball) fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (half_pos hr)⟩

/-- The centers used by the small invariant cut construction. -/
noncomputable def torusCutCoverCenters (basis : LatticeBasis) {r : ℝ} (hr : 0 < r) :
    Finset (Torus basis) :=
  (exists_torusCutCoverCenters basis hr).choose

theorem iUnion_ball_torusCutCoverCenters (basis : LatticeBasis) {r : ℝ} (hr : 0 < r) :
    (⋃ x ∈ torusCutCoverCenters basis hr, ball x (r / 2)) = univ :=
  eq_univ_of_univ_subset (exists_torusCutCoverCenters basis hr).choose_spec

theorem torusCutCoverCenters_card_pos (basis : LatticeBasis) {r : ℝ} (hr : 0 < r) :
    0 < (torusCutCoverCenters basis hr).card := by
  have h : (0 : Torus basis) ∈ ⋃ x ∈ torusCutCoverCenters basis hr, ball x (r / 2) :=
    (iUnion_ball_torusCutCoverCenters basis hr).symm ▸ mem_univ _
  obtain ⟨x, hx⟩ := mem_iUnion.mp h
  exact Finset.card_pos.mpr ⟨x, (mem_iUnion.mp hx).choose⟩

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

omit [Finite G] in
private theorem comp_smulHomeomorph_mem_differentiableTestAlgebra
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) (g : G) :
    ψ.comp (A.smulHomeomorph g : C(Torus basis, Torus basis)) ∈ differentiableTestAlgebra basis := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  change ContDiff ℝ 1 (fun p : Plane => ψ (A.smulHomeomorph g (p : Torus basis)))
  simp_rw [A.smul_homeomorph_lift g t ht]
  exact (show ContDiff ℝ 1 (fun p : Plane => ψ (p : Torus basis)) from hψ).comp
    ((A.linear g).toContinuousLinearEquiv.contDiff.add contDiff_const)

private theorem exists_invariant_cutoff {K U : Set (Torus basis)}
    (hK : IsCompact K) (hU : IsOpen U) (hSub : K ⊆ U)
    (hKInv : letI := A.torusMulAction; ∀ (g : G) (p : Torus basis), g • p ∈ K ↔ p ∈ K)
    (hUInv : letI := A.torusMulAction; ∀ (g : G) (p : Torus basis), g • p ∈ U ↔ p ∈ U) :
    letI := A.torusMulAction
    ∃ χ : C(Torus basis, ℝ), χ ∈ differentiableTestAlgebra basis ∧
      (∀ (g : G) (p : Torus basis), χ (g • p) = χ p) ∧
      (∀ p ∈ K, χ p = 1) ∧ (∀ p ∉ U, χ p = 0) := by
  classical
  let _ := A.torusMulAction
  let _ := Fintype.ofFinite G
  obtain ⟨ψ, hψ, hψSupp, hψOne, _⟩ := exists_differentiableCutoff hK hU hSub
  let T (g : G) : C(Torus basis, ℝ) := ψ.comp (A.smulHomeomorph g : C(Torus basis, Torus basis))
  let d : ℝ := Fintype.card G
  have hd : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast Fintype.card_ne_zero
  let χ := d⁻¹ • ∑ g : G, T g
  have hEval (p : Torus basis) : χ p = d⁻¹ * ∑ g : G, ψ (g • p) := by
    simp only [χ, ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul]
    rfl
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · apply (differentiableTestAlgebra basis).toSubmodule.smul_mem
    exact Subalgebra.sum_mem _ (fun g _ => A.comp_smulHomeomorph_mem_differentiableTestAlgebra ψ hψ g)
  · intro g p
    simp only [hEval, ← mul_smul]
    exact congrArg (d⁻¹ * ·) (Equiv.sum_comp (Equiv.mulRight g) (fun k : G => ψ (k • p)))
  · intro p hp
    have h (g : G) : ψ (g • p) = 1 := hψOne ((hKInv g p).mpr hp)
    simp_rw [hEval, h]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hd
  · intro p hp
    have h (g : G) : ψ (g • p) = 0 := by
      by_contra! hh
      exact hp ((hUInv g p).mp (hψSupp (subset_tsupport _ hh)))
    simp [hEval, h]

/-- At the fixed covering centers, the cuts can avoid the frontier masses
of any countable family of finite measures. -/
theorem exists_finite_invariant_torusCutCover_null_frontiers_at_centers
    {J : Type*} [Countable J] (ν : J → Measure (Torus basis)) [∀ j, IsFiniteMeasure (ν j)]
    {r : ℝ} (hr : 0 < r) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let s := torusCutCoverCenters basis hr
    ∃ C : Torus basis → ℝ,
      (∀ x ∈ s, 0 ≤ C x) ∧
      ∀ (w : Torus basis → ℝ) (_ : Integrable w (latticeArea basis)) (_ : ∀ x, 0 ≤ w x)
        (B : ℝ) (_ : 0 < B) (_ : (∫ x, w x ∂latticeArea basis) < B / 2),
      ∃ S : Torus basis → Set (Torus basis),
        (∀ x ∈ s, ball x (r / 2) ⊆ S x ∧
          S x ⊆ torusOrbitProjection G basis ⁻¹' ball (torusOrbitProjection G basis x) r ∧
          MeasurableSet (S x) ∧ HasTorusSpliceCutoffs w (S x) (C x * B) ∧
          (∀ (g : G) (p : Torus basis), g • p ∈ S x ↔ p ∈ S x) ∧
          (∀ j, (ν j) (frontier (S x)) = 0)) ∧
        (⋃ x ∈ s, S x) = univ := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let s := torusCutCoverCenters basis hr
  let π := torusOrbitProjection G basis
  have hπ : Continuous π := continuous_torusOrbitProjection G basis
  have hAction (g : G) (p : Torus basis) : π (g • p) = π p := Quotient.sound ⟨g, rfl⟩
  let K (x : Torus basis) := π ⁻¹' closedBall (π x) (r / 2)
  let U (x : Torus basis) := π ⁻¹' ball (π x) r
  have hCompact (x : Torus basis) : IsCompact (K x) := (isClosed_closedBall.preimage hπ).isCompact
  have hOpen (x : Torus basis) : IsOpen (U x) := isOpen_ball.preimage hπ
  have hSub (x : Torus basis) : K x ⊆ U x := preimage_mono (closedBall_subset_ball (half_lt_self hr))
  have hBall (x : Torus basis) : ball x (r / 2) ⊆ K x := by
    intro p hp
    change π p ∈ closedBall (π x) (r / 2)
    apply ball_subset_closedBall
    change p ∈ (orbitQuotientProjection G (Torus basis)) ⁻¹'
      ball (orbitQuotientProjection G (Torus basis) x) (r / 2)
    rw [preimage_orbitQuotientProjection_ball G (Torus basis) A.isometry_smul]
    exact mem_iUnion.mpr ⟨1, by simpa only [one_smul] using hp⟩
  have hs : (univ : Set (Torus basis)) ⊆ ⋃ x ∈ s, ball x (r / 2) :=
    (iUnion_ball_torusCutCoverCenters basis hr).ge
  have hPre (x : Torus basis) := A.exists_invariant_cutoff (hCompact x) (hOpen x) (hSub x)
    (fun g p => by
      change π (g • p) ∈ closedBall (π x) (r / 2) ↔ π p ∈ closedBall (π x) (r / 2)
      rw [hAction])
    (fun g p => by
      change π (g • p) ∈ ball (π x) r ↔ π p ∈ ball (π x) r
      rw [hAction])
  choose ψ hψ hψInv hψOne hψZero using hPre
  choose C hC hCutConstant using fun x => exists_torus_middleLevelCut_constant_null_frontiers ν (ψ x) (hψ x)
  refine ⟨C, fun x _ => hC x, ?_⟩
  intro w hw hw₀ B hB hMass
  choose t ht hNull hCut using fun x => hCutConstant x w hw hw₀ B hB hMass
  let S (x : Torus basis) := {p | t x < ψ x p}
  have hInner (x : Torus basis) : ball x (r / 2) ⊆ S x := by
    intro p hp
    change t x < ψ x p
    rw [hψOne x p (hBall x hp)]
    exact (ht x).2.trans_lt (by norm_num)
  refine ⟨S, fun x _ => ⟨hInner x, ?_, measurableSet_lt measurable_const (ψ x).continuous.measurable,
    hCut x, (fun g p => by change t x < ψ x (g • p) ↔ t x < ψ x p; rw [hψInv]), hNull x⟩,
    eq_univ_of_univ_subset ?_⟩
  · intro p hp
    change p ∈ U x
    by_contra hOff
    change t x < ψ x p at hp
    rw [hψZero x p hOff] at hp
    linarith [(ht x).1]
  · intro p hp
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hs hp)
    obtain ⟨hxs, hxp⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxs, hInner x hxp⟩⟩

/-- The invariant cut cover can also avoid the frontier masses of any
countable family of finite measures. -/
theorem exists_finite_invariant_torusCutCover_null_frontiers
    {J : Type*} [Countable J] (ν : J → Measure (Torus basis)) [∀ j, IsFiniteMeasure (ν j)]
    {r : ℝ} (hr : 0 < r) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ (s : Finset (Torus basis)) (C : Torus basis → ℝ),
      (∀ x ∈ s, 0 ≤ C x) ∧
      ∀ (w : Torus basis → ℝ) (_ : Integrable w (latticeArea basis)) (_ : ∀ x, 0 ≤ w x)
        (B : ℝ) (_ : 0 < B) (_ : (∫ x, w x ∂latticeArea basis) < B / 2),
      ∃ S : Torus basis → Set (Torus basis),
        (∀ x ∈ s, ball x (r / 2) ⊆ S x ∧
          S x ⊆ torusOrbitProjection G basis ⁻¹' ball (torusOrbitProjection G basis x) r ∧
          MeasurableSet (S x) ∧ HasTorusSpliceCutoffs w (S x) (C x * B) ∧
          (∀ (g : G) (p : Torus basis), g • p ∈ S x ↔ p ∈ S x) ∧
          (∀ j, (ν j) (frontier (S x)) = 0)) ∧
        (⋃ x ∈ s, S x) = univ := by
  obtain ⟨C, hC, hCut⟩ := A.exists_finite_invariant_torusCutCover_null_frontiers_at_centers ν hr
  exact ⟨torusCutCoverCenters basis hr, C, hC, hCut⟩

/-- At a fixed quotient radius, there is a finite cover by invariant cuts,
with a uniform bound on their weighted interface costs. -/
theorem exists_finite_invariant_torusCutCover {r : ℝ} (hr : 0 < r) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ (s : Finset (Torus basis)) (C : Torus basis → ℝ),
      (∀ x ∈ s, 0 ≤ C x) ∧
      ∀ (w : Torus basis → ℝ) (_ : Integrable w (latticeArea basis)) (_ : ∀ x, 0 ≤ w x)
        (B : ℝ) (_ : 0 < B) (_ : (∫ x, w x ∂latticeArea basis) < B / 2),
      ∃ S : Torus basis → Set (Torus basis),
        (∀ x ∈ s, ball x (r / 2) ⊆ S x ∧
          S x ⊆ torusOrbitProjection G basis ⁻¹' ball (torusOrbitProjection G basis x) r ∧
          MeasurableSet (S x) ∧ HasTorusSpliceCutoffs w (S x) (C x * B) ∧
          ∀ (g : G) (p : Torus basis), g • p ∈ S x ↔ p ∈ S x) ∧
        (⋃ x ∈ s, S x) = univ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let ν : Unit → Measure (Torus basis) := fun _ => 0
  let _ (j : Unit) : IsFiniteMeasure (ν j) :=
    inferInstanceAs (IsFiniteMeasure (0 : Measure (Torus basis)))
  obtain ⟨s, C, hC, hCut⟩ := A.exists_finite_invariant_torusCutCover_null_frontiers ν hr
  refine ⟨s, C, hC, fun w hw hw₀ B hB hMass => ?_⟩
  obtain ⟨S, hS, hAll⟩ := hCut w hw hw₀ B hB hMass
  refine ⟨S, fun x hx => ?_, hAll⟩
  obtain ⟨hInner, hOuter, hMeas, hWeight, hInv, _⟩ := hS x hx
  exact ⟨hInner, hOuter, hMeas, hWeight, hInv⟩

end MinMax.FlatTorus.AffineTorusAction
