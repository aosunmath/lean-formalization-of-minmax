import MinMax.FlatTorus.QuotientRegularCovering
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Lipschitz lifts to the endpoints of quotient arcs -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Metric Set Topology unitInterval
open scoped NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem lipschitzWith_of_local_dist_le_on_Ioo {Y : Type*} [MetricSpace Y]
    {a b : ℝ} {K : ℝ≥0} {f : Ioo a b → Y}
    (h : ∀ x : Ioo a b, ∃ U : Set (Ioo a b), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, dist (f y) (f z) ≤ K * dist y z) : LipschitzWith K f := by
  classical
  choose U hOpen hMem hLocal using h
  apply LipschitzWith.of_dist_le_mul
  suffices hOrdered : ∀ x y : Ioo a b, x ≤ y → dist (f x) (f y) ≤ K * dist x y by
    intro x y
    rcases le_total x y with hxy | hyx
    · exact hOrdered x y hxy
    · rw [dist_comm (f x), dist_comm x]
      exact hOrdered y x hyx
  intro x y hxy
  let j (t : Icc (x : ℝ) (y : ℝ)) : Ioo a b :=
    ⟨t, x.property.1.trans_le t.property.1, t.property.2.trans_lt y.property.2⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  obtain ⟨t, ht₀, htMono, ⟨N, htN⟩, htPiece⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc (show (x : ℝ) ≤ y from hxy)
      (c := fun z => j ⁻¹' U z) (fun z => (hOpen z).preimage hj)
      (fun s _ => mem_iUnion.mpr ⟨j s, hMem (j s)⟩)
  have hStart : j (t 0) = x := Subtype.ext ht₀
  have hEnd : j (t N) = y := Subtype.ext (htN N le_rfl)
  calc
    dist (f x) (f y) ≤ ∑ i ∈ Finset.range N, dist (f (j (t i))) (f (j (t (i + 1)))) := by
      simpa only [hStart, hEnd] using dist_le_range_sum_dist (fun n => f (j (t n))) N
    _ ≤ ∑ i ∈ Finset.range N, (K : ℝ) * ((t (i + 1) : ℝ) - (t i : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨z, hz⟩ := htPiece i
      have hi := htMono (Nat.le_succ i)
      have hh := hLocal z (j (t i)) (hz ⟨le_rfl, hi⟩) (j (t (i + 1))) (hz ⟨hi, le_rfl⟩)
      have hi' : (t i : ℝ) ≤ (t (i + 1) : ℝ) := hi
      change dist (f (j (t i))) (f (j (t (i + 1)))) ≤
        (K : ℝ) * dist (t i : ℝ) (t (i + 1) : ℝ) at hh
      rw [dist_comm (t i : ℝ), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi')] at hh
      exact hh
    _ = K * dist x y := by
      have hxy' : (x : ℝ) ≤ (y : ℝ) := hxy
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun n => (t n : ℝ)), ht₀, htN N le_rfl,
        Subtype.dist_eq, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy')]

/-- A Lipschitz quotient arc with regular interior lifts to a Lipschitz torus arc
on the closed interval with the same Lipschitz bound. Its endpoints may be singular. -/
theorem exists_lipschitz_lift_of_regularOrbitArc : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (γ : C(I, TorusOrbit G basis)) (t₀ : Ioo (0 : ℝ) 1) (x : Torus basis) {K : ℝ≥0},
      LipschitzWith K γ → (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
      torusOrbitProjection G basis x = γ ⟨t₀, Ioo_subset_Icc_self t₀.property⟩ →
      ∃ Γ : C(I, Torus basis), LipschitzWith K Γ ∧
        Γ ⟨t₀, Ioo_subset_Icc_self t₀.property⟩ = x ∧
        ∀ t, torusOrbitProjection G basis (Γ t) = γ t := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro γ t₀ x K hLip hγ hx
  let q := torusOrbitProjection G basis
  let j (t : Ioo (0 : ℝ) 1) : I := ⟨t, Ioo_subset_Icc_self t.property⟩
  obtain ⟨F, ⟨hF₀, hF⟩, _⟩ := A.existsUnique_lift_of_regularOrbitArcInterior γ t₀ x hγ hx
  have hFLip : LipschitzWith K F := by
    apply lipschitzWith_of_local_dist_le_on_Ioo
    intro t
    obtain ⟨r, hr, hIso⟩ := A.exists_isometry_projection_ball_of_regularOrbit (F t) (by
      rw [hF t]
      exact hγ (j t) t.property)
    refine ⟨F ⁻¹' ball (F t) r, isOpen_ball.preimage F.continuous, mem_ball_self hr,
      fun y hy z hz => ?_⟩
    have he := hIso.dist_eq ⟨F y, hy⟩ ⟨F z, hz⟩
    change dist (q (F y)) (q (F z)) = dist (F y) (F z) at he
    rw [← he, show q (F y) = γ (j y) from hF y, show q (F z) = γ (j z) from hF z]
    exact hLip.dist_le_mul (j y) (j z)
  let D := Ioo (0 : I) 1
  have hClosure : closure D = (univ : Set I) := by
    rw [show D = Ioo (0 : I) 1 from rfl, closure_Ioo zero_ne_one]
    exact eq_univ_of_forall fun t => t.property
  have hDense : Dense D := dense_iff_closure_eq.mpr hClosure
  let f (t : D) : Torus basis := F ⟨t.val.val, t.property⟩
  have hf (t : D) : q (f t) = γ t := hF ⟨t.val.val, t.property⟩
  have hfLip : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    exact hFLip.dist_le_mul ⟨y.val.val, y.property⟩ ⟨z.val.val, z.property⟩
  let Γ : C(I, Torus basis) := ⟨hDense.extend f,
    (hDense.uniformContinuous_extend hfLip.uniformContinuous).continuous⟩
  have hΓ (t : D) : Γ t = f t := hDense.extend_of_ind hfLip.uniformContinuous t
  have hΓLipOn : LipschitzOnWith K Γ D := by
    intro y hy z hz
    rw [show Γ y = f ⟨y, hy⟩ from hΓ ⟨y, hy⟩, show Γ z = f ⟨z, hz⟩ from hΓ ⟨z, hz⟩]
    exact hfLip ⟨y, hy⟩ ⟨z, hz⟩
  have hΓLip := hΓLipOn.closure Γ.continuous.continuousOn
  rw [hClosure, lipschitzOnWith_univ] at hΓLip
  refine ⟨Γ, hΓLip, (hΓ ⟨j t₀, t₀.property⟩).trans hF₀, ?_⟩
  have hClosed : IsClosed {t | q (Γ t) = γ t} :=
    isClosed_eq ((continuous_torusOrbitProjection G basis).comp Γ.continuous) γ.continuous
  have hSub : D ⊆ {t | q (Γ t) = γ t} := fun t ht => (congrArg q (hΓ ⟨t, ht⟩)).trans (hf ⟨t, ht⟩)
  exact fun t => (hClosure ▸ closure_minimal hSub hClosed) (mem_univ t)

end MinMax.FlatTorus.AffineTorusAction
