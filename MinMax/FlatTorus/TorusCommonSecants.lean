import MinMax.FlatTorus.ProjectedParallelogram
import MinMax.FlatTorus.Winding
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset

/-!
# Tangents at accumulating intersections on the flat torus

Common projected secants lift to identical displacements once they are
shorter than the injectivity radius. Their two difference quotients have
zero determinant, and this passes to the derivatives.
-/

namespace MinMax.FlatTorus

open Filter Metric Set Topology

variable {basis : LatticeBasis}

/-- Distinct common projected points approaching two points of
differentiability force the two lifted tangent vectors to be collinear. -/
theorem parallelogramDet_eq_zero_of_common_projected_secants
    {F G : ℝ → Plane} {a b : ℝ} {v w : Plane}
    (hF : HasDerivAt F v a) (hG : HasDerivAt G w b)
    (hStart : (F a : Torus basis) = (G b : Torus basis))
    (s t : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 a)) (ht : Tendsto t atTop (𝓝 b))
    (hsa : ∀ᶠ n in atTop, s n ≠ a) (htb : ∀ᶠ n in atTop, t n ≠ b)
    (hPoints : ∀ᶠ n in atTop, (F (s n) : Torus basis) = (G (t n) : Torus basis)) :
    parallelogramDet v w = 0 := by
  obtain ⟨r, hr, hProject⟩ := exists_torusProjection_edist_eq_of_lt basis
  let A (n : ℕ) := F (s n) - F a
  let B (n : ℕ) := G (t n) - G b
  have hA : Tendsto A atTop (𝓝 0) := by
    simpa only [A, Function.comp_def, sub_self] using
      (hF.continuousAt.tendsto.comp hs).sub (tendsto_const_nhds (x := F a))
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [B, Function.comp_def, sub_self] using
      (hG.continuousAt.tendsto.comp ht).sub (tendsto_const_nhds (x := G b))
  have hSmall : ∀ᶠ n in atTop, dist (A n) (B n) < r :=
    (hA.dist hB).eventually (Iio_mem_nhds (by simpa only [dist_self] using hr))
  have hSame : ∀ᶠ n in atTop, A n = B n := by
    filter_upwards [hSmall, hPoints] with n hSize hPoint
    have hProj : (A n : Torus basis) = (B n : Torus basis) := by
      simp only [A, B, QuotientAddGroup.mk_sub, hPoint, hStart]
    have hEq := hProject (A n) (B n) hSize
    rw [hProj, edist_self] at hEq
    exact edist_eq_zero.mp hEq.symm
  have hs' : Tendsto s atTop (𝓝[≠] a) := tendsto_nhdsWithin_iff.mpr ⟨hs, hsa⟩
  have ht' : Tendsto t atTop (𝓝[≠] b) := tendsto_nhdsWithin_iff.mpr ⟨ht, htb⟩
  have hSlopes := ((hasDerivAt_iff_tendsto_slope.mp hF).comp hs').prodMk_nhds
    ((hasDerivAt_iff_tendsto_slope.mp hG).comp ht')
  have hDet : Continuous (fun x : Plane × Plane => parallelogramDet x.1 x.2) := by
    let c (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (((c 0).comp continuous_fst).mul ((c 1).comp continuous_snd)).sub
      (((c 1).comp continuous_fst).mul ((c 0).comp continuous_snd))
  have hLim : Tendsto (fun n => parallelogramDet (slope F a (s n)) (slope G b (t n))) atTop
      (𝓝 (parallelogramDet v w)) := hDet.continuousAt.tendsto.comp hSlopes
  have hZero : ∀ᶠ n in atTop, parallelogramDet (slope F a (s n)) (slope G b (t n)) = 0 := by
    filter_upwards [hSame] with n hn
    simp only [slope_def_module, ← show A n = F (s n) - F a from rfl, ← show B n = G (t n) - G b from rfl, hn,
      parallelogramDet, PiLp.smul_apply, smul_eq_mul]
    ring
  exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr' (hZero.mono fun _ hn => hn.symm))

private theorem tendsto_parameter_of_unique_preimage {Q : ℝ → Torus basis} {a : ℝ}
    (hQ : ContinuousOn Q (Icc 0 1)) (hUnique : ∀ u ∈ Icc (0 : ℝ) 1, Q u = Q a → u = a)
    {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc (0 : ℝ) 1) (hImage : Tendsto (fun n => Q (s n)) atTop (𝓝 (Q a))) :
    Tendsto s atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D := Icc (0 : ℝ) 1 ∩ (ball a ε)ᶜ
  have hD : IsCompact D := isCompact_Icc.inter_right isOpen_ball.isClosed_compl
  have hClosed : IsClosed (Q '' D) := (hD.image_of_continuousOn (hQ.mono inter_subset_left)).isClosed
  have hNot : Q a ∉ Q '' D := by
    rintro ⟨u, hu, hu'⟩
    have he := hUnique u hu.1 hu'
    subst u
    exact hu.2 (mem_ball_self hε)
  have hNear : ∀ᶠ n in atTop, Q (s n) ∈ (Q '' D)ᶜ := hImage.eventually (hClosed.isOpen_compl.mem_nhds hNot)
  filter_upwards [hNear] with n hn
  by_contra! he
  exact hn ⟨s n, ⟨hs n, fun hb => he.not_gt (mem_ball.mp hb)⟩, rfl⟩

/-- At an accumulating intersection of projected compact arcs, unique
preimages allow common secants to be used at both tangent points. -/
theorem parallelogramDet_eq_zero_of_accumulating_projected_arc_intersection
    {F G : ℝ → Plane} {a b : ℝ} {v w : Plane}
    (hF : HasDerivAt F v a) (hG : HasDerivAt G w b)
    (hContF : ContinuousOn F (Icc 0 1)) (hContG : ContinuousOn G (Icc 0 1))
    (hPoint : (F a : Torus basis) = (G b : Torus basis))
    (hUniqueF : ∀ u ∈ Icc (0 : ℝ) 1, (F u : Torus basis) = (F a : Torus basis) → u = a)
    (hUniqueG : ∀ u ∈ Icc (0 : ℝ) 1, (G u : Torus basis) = (G b : Torus basis) → u = b)
    (hAccum : (F a : Torus basis) ∈ closure (((fun u : ℝ => (F u : Torus basis)) '' Icc 0 1 ∩
      (fun u : ℝ => (G u : Torus basis)) '' Icc 0 1) \ {(F a : Torus basis)})) :
    parallelogramDet v w = 0 := by
  obtain ⟨x, hx, hLimit⟩ := mem_closure_iff_seq_limit.mp hAccum
  have hExF (n : ℕ) := (hx n).1.1
  have hExG (n : ℕ) := (hx n).1.2
  choose s hs hSF using hExF
  choose t ht hTG using hExG
  have hCont : Continuous (fun p : Plane => (p : Torus basis)) := QuotientAddGroup.continuous_mk
  have hFS := tendsto_parameter_of_unique_preimage (hCont.comp_continuousOn hContF) hUniqueF hs
    (hLimit.congr fun n => (hSF n).symm)
  have hLimit' : Tendsto x atTop (𝓝 (G b : Torus basis)) := hPoint ▸ hLimit
  have hGT := tendsto_parameter_of_unique_preimage (hCont.comp_continuousOn hContG) hUniqueG ht
    (hLimit'.congr fun n => (hTG n).symm)
  apply parallelogramDet_eq_zero_of_common_projected_secants hF hG hPoint s t hFS hGT
  · exact Eventually.of_forall fun n he => (hx n).2 (by rw [← hSF n, he]; exact mem_singleton _)
  · exact Eventually.of_forall fun n he => (hx n).2 (by
      rw [← hTG n, he]
      exact mem_singleton_iff.mpr hPoint.symm)
  · exact Eventually.of_forall fun n => (hSF n).trans (hTG n).symm

private theorem countable_isolated_projected_points (S : Set (Torus basis)) :
    {x ∈ S | x ∉ closure (S \ {x})}.Countable := by
  let E := {x ∈ S | x ∉ closure (S \ {x})}
  have hDiscrete : IsDiscrete E := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    refine ⟨(closure (S \ {x}))ᶜ, isClosed_closure.isOpen_compl, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyE⟩
      apply mem_singleton_iff.mpr
      by_contra hn
      exact hy (subset_closure ⟨hyE.1, hn⟩)
    · rintro rfl
      exact ⟨hx.2, hx⟩
  exact IsLindelof.of_coe.countable_of_isDiscrete hDiscrete

private theorem unique_preimage_of_simple_closed_arc {Q : ℝ → Torus basis}
    (hClosed : Q 1 = Q 0) (hSimple : InjOn Q (Ioo (0 : ℝ) 1)) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hPoint : Q a ≠ Q 0) : ∀ u ∈ Icc (0 : ℝ) 1, Q u = Q a → u = a := by
  intro u hu he
  have hu₀ : u ≠ 0 := fun h => hPoint (h ▸ he.symm)
  have hu₁ : u ≠ 1 := fun h => hPoint ((h ▸ he.symm).trans hClosed)
  exact hSimple ⟨lt_of_le_of_ne hu.1 hu₀.symm, lt_of_le_of_ne hu.2 hu₁⟩ ha he

/-- Away from a countable set, two simple projected loops have collinear
tangents at every common point where their lifts are differentiable. -/
theorem exists_countable_exceptional_intersections_of_simple_projected_loops
    {F G : ℝ → Plane} (hContF : ContinuousOn F (Icc 0 1)) (hContG : ContinuousOn G (Icc 0 1))
    (hClosedF : (F 1 : Torus basis) = (F 0 : Torus basis))
    (hClosedG : (G 1 : Torus basis) = (G 0 : Torus basis))
    (hSimpleF : InjOn (fun u : ℝ => (F u : Torus basis)) (Ioo 0 1))
    (hSimpleG : InjOn (fun u : ℝ => (G u : Torus basis)) (Ioo 0 1)) :
    ∃ E : Set (Torus basis), E.Countable ∧
      ∀ {a b : ℝ} {v w : Plane}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 →
        (F a : Torus basis) = (G b : Torus basis) → (F a : Torus basis) ∉ E →
        HasDerivAt F v a → HasDerivAt G w b → parallelogramDet v w = 0 := by
  let S := ((fun u : ℝ => (F u : Torus basis)) '' Icc 0 1) ∩ ((fun u : ℝ => (G u : Torus basis)) '' Icc 0 1)
  let E := {x ∈ S | x ∉ closure (S \ {x})} ∪ ({(F 0 : Torus basis)} ∪ {(G 0 : Torus basis)})
  refine ⟨E, (countable_isolated_projected_points S).union ((countable_singleton _).union (countable_singleton _)), ?_⟩
  intro a b v w ha hb hab hOff hF hG
  have hF₀ : (F a : Torus basis) ≠ (F 0 : Torus basis) :=
    fun h => hOff (Or.inr (Or.inl (mem_singleton_iff.mpr h)))
  have hG₀ : (G b : Torus basis) ≠ (G 0 : Torus basis) :=
    fun h => hOff (Or.inr (Or.inr (mem_singleton_iff.mpr (hab.trans h))))
  have hIn : (F a : Torus basis) ∈ S :=
    ⟨⟨a, Ioo_subset_Icc_self ha, rfl⟩, ⟨b, Ioo_subset_Icc_self hb, hab.symm⟩⟩
  have hAccum : (F a : Torus basis) ∈ closure (S \ {(F a : Torus basis)}) := by
    by_contra hn
    exact hOff (Or.inl ⟨hIn, hn⟩)
  exact parallelogramDet_eq_zero_of_accumulating_projected_arc_intersection hF hG hContF hContG hab
    (unique_preimage_of_simple_closed_arc hClosedF hSimpleF ha hF₀)
    (unique_preimage_of_simple_closed_arc hClosedG hSimpleG hb hG₀) hAccum

end MinMax.FlatTorus
