import MinMax.FlatTorus.TorusCommonSecants
import MinMax.FlatTorus.TorusLoopCurrent

/-!
# Polar tangents of intersecting loops

On the common part of two simple torus loops, their densities with respect
to arc length are collinear almost everywhere for Hausdorff length.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology unitInterval
open scoped NNReal

variable {basis : LatticeBasis}

/-- The polar tangents of two simple Lipschitz loops are collinear almost
everywhere on their common image. -/
theorem ae_parallelogramDet_polar_eq_zero_on_common_torusLoops
    (x y : Plane) {a b : Torus basis} (γ : Path a a) (η : Path b b)
    (hx : (x : Torus basis) = a) (hy : (y : Torus basis) = b) {K L : ℝ≥0}
    (hγ : LipschitzWith K γ) (hη : LipschitzWith L η)
    (hγInj : InjOn γ {t : I | 0 < t.val ∧ t.val < 1})
    (hηInj : InjOn η {t : I | 0 < t.val ∧ t.val < 1})
    {g h : Torus basis → Plane}
    (hg : Integrable g (torusPathVectorMeasure x γ hx).variation)
    (hh : Integrable h (torusPathVectorMeasure y η hy).variation)
    (hgPolar : (torusPathVectorMeasure x γ hx).variation.withDensityᵥ g = torusPathVectorMeasure x γ hx)
    (hhPolar : (torusPathVectorMeasure y η hy).variation.withDensityᵥ h = torusPathVectorMeasure y η hy) :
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
  have hSI {a : Torus basis} (p : Path a a) (hp : InjOn p {t : I | 0 < t.val ∧ t.val < 1}) :
      InjOn p.extend (Ioo 0 1) := by
    intro s hs t ht he
    have hEq := hp (show (⟨s, Ioo_subset_Icc_self hs⟩ : I) ∈ _ from hs)
      (show (⟨t, Ioo_subset_Icc_self ht⟩ : I) ∈ _ from ht)
      (by simpa only [← Path.extend_extends'] using he)
    exact congrArg Subtype.val hEq
  have hClosedF : (F 1 : Torus basis) = (F 0 : Torus basis) := by simp [hF]
  have hClosedG : (G 1 : Torus basis) = (G 0 : Torus basis) := by simp [hG]
  obtain ⟨E, hE, hTan⟩ := exists_countable_exceptional_intersections_of_simple_projected_loops
    hCF.continuousOn hCG.continuousOn hClosedF hClosedG
    (by simpa only [hF] using hSI γ hγInj) (by simpa only [hG] using hSI η hηInj)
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
