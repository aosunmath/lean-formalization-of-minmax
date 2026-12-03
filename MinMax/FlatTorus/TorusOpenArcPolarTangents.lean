import MinMax.FlatTorus.TorusCommonSecants
import MinMax.FlatTorus.TorusLoopCurrent

/-!
# Polar tangents of intersecting embedded arcs

On the common part of two Lipschitz torus paths that are injective on their
open parameter intervals, their densities with respect to arc length are
collinear almost everywhere for Hausdorff length.  The endpoints of either
path may coincide with one another or with points of the other path.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology unitInterval
open scoped NNReal

variable {basis : LatticeBasis}

private theorem countable_isolated_projected_arc_points (S : Set (Torus basis)) :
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

private theorem unique_preimage_of_simple_projected_arc {Q : ℝ → Torus basis}
    (hSimple : InjOn Q (Ioo (0 : ℝ) 1)) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hPoint₀ : Q a ≠ Q 0) (hPoint₁ : Q a ≠ Q 1) :
    ∀ u ∈ Icc (0 : ℝ) 1, Q u = Q a → u = a := by
  intro u hu he
  have hu₀ : u ≠ 0 := fun h => hPoint₀ (h ▸ he.symm)
  have hu₁ : u ≠ 1 := fun h => hPoint₁ (h ▸ he.symm)
  exact hSimple ⟨lt_of_le_of_ne hu.1 hu₀.symm, lt_of_le_of_ne hu.2 hu₁⟩ ha he

/-- Away from a countable set, two simple projected compact arcs have
collinear tangents at every common point where their lifts are differentiable.
No relation between the endpoint values is required. -/
theorem exists_countable_exceptional_intersections_of_simple_projected_arcs
    {F G : ℝ → Plane} (hContF : ContinuousOn F (Icc 0 1)) (hContG : ContinuousOn G (Icc 0 1))
    (hSimpleF : InjOn (fun u : ℝ => (F u : Torus basis)) (Ioo 0 1))
    (hSimpleG : InjOn (fun u : ℝ => (G u : Torus basis)) (Ioo 0 1)) :
    ∃ E : Set (Torus basis), E.Countable ∧
      ∀ {a b : ℝ} {v w : Plane}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 →
        (F a : Torus basis) = (G b : Torus basis) → (F a : Torus basis) ∉ E →
        HasDerivAt F v a → HasDerivAt G w b → parallelogramDet v w = 0 := by
  let S := ((fun u : ℝ => (F u : Torus basis)) '' Icc 0 1) ∩
    ((fun u : ℝ => (G u : Torus basis)) '' Icc 0 1)
  let P : Set (Torus basis) :=
    {(F 0 : Torus basis), (F 1 : Torus basis), (G 0 : Torus basis), (G 1 : Torus basis)}
  let E := {x ∈ S | x ∉ closure (S \ {x})} ∪ P
  have hP : P.Finite := by simp [P]
  refine ⟨E, (countable_isolated_projected_arc_points S).union hP.countable, ?_⟩
  intro a b v w ha hb hab hOff hF hG
  have hF₀ : (F a : Torus basis) ≠ (F 0 : Torus basis) := fun h =>
    hOff (Or.inr (by simp [P, h]))
  have hF₁ : (F a : Torus basis) ≠ (F 1 : Torus basis) := fun h =>
    hOff (Or.inr (by simp [P, h]))
  have hG₀ : (G b : Torus basis) ≠ (G 0 : Torus basis) := fun h =>
    hOff (Or.inr (by simp [P, hab.trans h]))
  have hG₁ : (G b : Torus basis) ≠ (G 1 : Torus basis) := fun h =>
    hOff (Or.inr (by simp [P, hab.trans h]))
  have hIn : (F a : Torus basis) ∈ S :=
    ⟨⟨a, Ioo_subset_Icc_self ha, rfl⟩, ⟨b, Ioo_subset_Icc_self hb, hab.symm⟩⟩
  have hAccum : (F a : Torus basis) ∈ closure (S \ {(F a : Torus basis)}) := by
    by_contra hn
    exact hOff (Or.inl ⟨hIn, hn⟩)
  exact parallelogramDet_eq_zero_of_accumulating_projected_arc_intersection hF hG hContF hContG hab
    (unique_preimage_of_simple_projected_arc hSimpleF ha hF₀ hF₁)
    (unique_preimage_of_simple_projected_arc hSimpleG hb hG₀ hG₁) hAccum

/-- The polar tangents of two simple Lipschitz torus paths are collinear almost
everywhere on their common image, without any hypothesis on their endpoints. -/
theorem ae_parallelogramDet_polar_eq_zero_on_common_torusPaths
    (x y : Plane) {a a' b b' : Torus basis} (γ : Path a a') (η : Path b b')
    (hx : (x : Torus basis) = a) (hy : (y : Torus basis) = b) {K L : ℝ≥0}
    (hγ : LipschitzWith K γ) (hη : LipschitzWith L η)
    (hγInj : InjOn γ {t : I | 0 < t.val ∧ t.val < 1})
    (hηInj : InjOn η {t : I | 0 < t.val ∧ t.val < 1})
    {g h : Torus basis → Plane}
    (hg : Integrable g (torusPathVectorMeasure x γ hx).variation)
    (hh : Integrable h (torusPathVectorMeasure y η hy).variation)
    (hgPolar : (torusPathVectorMeasure x γ hx).variation.withDensityᵥ g =
      torusPathVectorMeasure x γ hx)
    (hhPolar : (torusPathVectorMeasure y η hy).variation.withDensityᵥ h =
      torusPathVectorMeasure y η hy) :
    ∀ᵐ z ∂(μH[1] : Measure (Torus basis)).restrict (range γ ∩ range η),
      parallelogramDet (g z) (h z) = 0 := by
  let F := pathExtension (liftTorusPath basis x γ hx)
  let G := pathExtension (liftTorusPath basis y η hy)
  have hF : ∀ t, (F t : Torus basis) = γ.extend t := fun t =>
    congrFun (liftTorusPath_lifts basis x γ hx) (projIcc 0 1 zero_le_one t)
  have hG : ∀ t, (G t : Torus basis) = η.extend t := fun t =>
    congrFun (liftTorusPath_lifts basis y η hy) (projIcc 0 1 zero_le_one t)
  have hCF : Continuous F :=
    (lipschitzWith_pathExtension (lipschitzWith_liftTorusPath basis x γ hx hγ)).continuous
  have hCG : Continuous G :=
    (lipschitzWith_pathExtension (lipschitzWith_liftTorusPath basis y η hy hη)).continuous
  have hSI {c d : Torus basis} (p : Path c d)
      (hp : InjOn p {t : I | 0 < t.val ∧ t.val < 1}) :
      InjOn p.extend (Ioo 0 1) := by
    intro s hs t ht he
    have hEq := hp (show (⟨s, Ioo_subset_Icc_self hs⟩ : I) ∈ _ from hs)
      (show (⟨t, Ioo_subset_Icc_self ht⟩ : I) ∈ _ from ht)
      (by simpa only [← Path.extend_extends'] using he)
    exact congrArg Subtype.val hEq
  have hSIF : InjOn (fun u : ℝ => (F u : Torus basis)) (Ioo 0 1) := by
    intro s hs t ht he
    exact hSI γ hγInj hs ht ((hF s).symm.trans (he.trans (hF t)))
  have hSIG : InjOn (fun u : ℝ => (G u : Torus basis)) (Ioo 0 1) := by
    intro s hs t ht he
    exact hSI η hηInj hs ht ((hG s).symm.trans (he.trans (hG t)))
  obtain ⟨E, hE, hTan⟩ := exists_countable_exceptional_intersections_of_simple_projected_arcs
    hCF.continuousOn hCG.continuousOn hSIF hSIG
  have hgAE := ae_exists_torusPath_derivative_of_polar x γ hx hγ hγInj hg hgPolar
  have hhAE := ae_exists_torusPath_derivative_of_polar y η hy hη hηInj hh hhPolar
  rw [variation_torusPathVectorMeasure_eq_hausdorffMeasure x γ hx hγ hγInj] at hgAE
  rw [variation_torusPathVectorMeasure_eq_hausdorffMeasure y η hy hη hηInj] at hhAE
  let : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
    Measure.nullSingletonClass_hausdorff (Torus basis) one_pos
  filter_upwards [ae_mono (Measure.restrict_mono inter_subset_left (le_refl _)) hgAE,
    ae_mono (Measure.restrict_mono inter_subset_right (le_refl _)) hhAE,
    ae_mono Measure.restrict_le_self (hE.ae_notMem (μH[1] : Measure (Torus basis)))]
    with z hzγ hzη hzE
  obtain ⟨s, hs, hsz, r, hr, hDerF⟩ := hzγ
  obtain ⟨t, ht, htz, q, hq, hDerG⟩ := hzη
  have hFs : (F s : Torus basis) = z := (hF s).trans hsz
  have hGt : (G t : Torus basis) = z := (hG t).trans htz
  have he : parallelogramDet (r • g z) (q • h z) = 0 :=
    hTan hs ht (hFs.trans hGt.symm) (hFs ▸ hzE) hDerF hDerG
  suffices hScale : parallelogramDet (r • g z) (q • h z) =
      (r * q) * parallelogramDet (g z) (h z) by
    rw [hScale] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_pos hr hq).ne'
  simp only [parallelogramDet, PiLp.smul_apply, smul_eq_mul]
  ring

end MinMax.FlatTorus
