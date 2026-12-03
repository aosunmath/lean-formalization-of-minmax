import MinMax.FlatTorus.TorusArcCarrierEstimates
import MinMax.FlatTorus.TorusRectifiableLipschitzCover
import MinMax.FlatTorus.TorusRectifiableCarrierMass
import MinMax.FlatTorus.TorusRectifiableSegmentCompatibility

/-! # Carrier comparison for paths that are embedded on their interiors -/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set unitInterval
open scoped ENNReal symmDiff

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A Lipschitz path that is injective on its interior represents the
mod-two carrier of its full trace, including for simple closed loops. -/
theorem hasTorusRectifiableCarrierClass_of_simple_torusPath
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : InjOn γ (Ioo (0 : I) 1))
    (U : torusArcGeneratedOneChains basis) (hU : U.val = torusPathVectorMeasure x γ hx) :
    HasTorusRectifiableCarrierClass (range γ) (torusArcGeneratedInAmbientCompletion basis U) := by
  let μ := (μH[1] : Measure (Torus basis))
  let S := range γ
  let A := torusArcGeneratedInAmbientCompletion basis
  let lift := liftTorusPath basis x γ hx
  let H := congrFun (liftTorusPath_lifts basis x γ hx)
  have hSm : MeasurableSet S := (isCompact_range γ.continuous).isClosed.measurableSet
  have hSL : μ S < ∞ := by
    let _ : IsFiniteMeasure (torusPathVectorMeasure x γ hx).variation :=
      isFiniteMeasure_variation_torusPathVectorMeasure x γ hx hγ
    change (μH[1] : Measure (Torus basis)) S < ∞
    rw [← Measure.restrict_apply_univ, ← variation_torusPathVectorMeasure_eq_hausdorffMeasure x γ hx hγ hInj]
    exact measure_lt_top _ _
  obtain ⟨w, hw, _⟩ := (torusArcRectifiableCarrier_range_of_lipschitzPath γ hγ).exists_hasTorusRectifiableCarrierClass hSm hSL
  suffices hEqual : A U = w from by rwa [hEqual]
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_lt_add
  intro ε hε
  let C := (K : ℝ) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  let δ := min (1 / 4 : ℝ) ((ε / 8) / C)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by positivity) hC)
  have hδ₁ : δ ≤ 1 / 4 := min_le_left _ _
  have hBudget : (K : ℝ) * δ < ε / 8 := by
    have hSmall : δ ≤ (ε / 8) / C := min_le_right _ _
    exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hδ).trans_le
      ((le_div_iff₀' hC).mp hSmall)
  let s : I := ⟨δ, ⟨hδ.le, by linarith⟩⟩
  let t : I := ⟨1 - δ, ⟨by linarith, by linarith⟩⟩
  have hs : 0 < s := hδ
  have ht : t < 1 := by
    change (1 - δ : ℝ) < 1
    linarith
  have hst : s < t := by
    change δ < (1 - δ : ℝ)
    linarith
  have hLeftDist : dist (0 : I) s = δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(0 : ℝ) - δ| = δ
    rw [zero_sub, abs_neg, abs_of_pos hδ]
  have hRightDist : dist t (1 : I) = δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |1 - δ - 1| = δ
    rw [show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ]
  let η (p q : I) := torusPathSubarc γ p q
  let V (p q : I) (hpq : p < q) : torusArcGeneratedOneChains basis :=
    ⟨torusPathVectorMeasure (lift p) (η p q) (H p), .arc (lift p) (H p)
      (lipschitzWith_torusPathSubarc hγ p q) (injOn_torusPathSubarc hInj hpq) (subset_univ _)⟩
  let L := V 0 s hs
  let M := V s t hst
  let R := V t 1 ht
  have hSum : U = L + (M + R) := by
    apply Subtype.ext
    change U.val = L.val + (M.val + R.val)
    calc
      U.val = torusPathVectorMeasure (lift 0) (η 0 1) (H 0) :=
        hU.trans (torusPathVectorMeasure_subarc_unitInterval x γ hx).symm
      _ = L.val + torusPathVectorMeasure (lift s) (η s 1) (H s) :=
        torusPathVectorMeasure_subarc_add x γ hx hγ 0 s 1
      _ = L.val + (M.val + R.val) := congrArg (L.val + ·) (torusPathVectorMeasure_subarc_add x γ hx hγ s t 1)
  have hNorm (p q : I) (hpq : p < q) : ‖A (V p q hpq)‖ ≤ (K : ℝ) * dist p q :=
    (norm_le_of_hasTorusAmbientMassBound _ (hasTorusAmbientMassBound_torusArcGeneratedInAmbientCompletion_arc
      (lift p) (η p q) (H p) (lipschitzWith_torusPathSubarc hγ p q) (V p q hpq).property)).trans
        (eVariationOn_torusPathSubarc_toReal_le x γ hx hγ p q)
  have hNear₁ : dist (A U) (A M) ≤ (K : ℝ) * δ + (K : ℝ) * δ := by
    rw [dist_eq_norm, hSum, A.map_add, A.map_add,
      show A L + (A M + A R) - A M = A L + A R by abel]
    have hL := hNorm 0 s hs
    have hR := hNorm t 1 ht
    rw [hLeftDist] at hL
    rw [hRightDist] at hR
    exact (norm_add_le _ _).trans (add_le_add hL hR)
  let T := range (η s t)
  let e : EmbeddedTorusArc basis := ⟨γ s, γ t, η s t, lift s, H s, K,
    lipschitzWith_torusPathSubarc hγ s t, injective_torusPathSubarc_of_interior hInj hs hst ht⟩
  have hMClass : HasTorusRectifiableCarrierClass T (A M) := e.hasCarrierClass_range_of_arcGenerated M rfl
  have hTm : MeasurableSet T := (isCompact_range (η s t).continuous).isClosed.measurableSet
  have hTS : T ⊆ S := by
    change range (torusPathSubarc γ s t) ⊆ S
    rw [range_torusPathSubarc γ hst.le]
    exact image_subset_range _ _
  have hTL : μ T < ∞ := (measure_mono hTS).trans_lt hSL
  have hMiss : S \ T ⊆ range (η 0 s) ∪ range (η t 1) := by
    rintro _ ⟨⟨p, rfl⟩, hp⟩
    by_cases hp₀ : p ≤ s
    · left
      change γ p ∈ range (torusPathSubarc γ 0 s)
      rw [range_torusPathSubarc γ hs.le]
      exact mem_image_of_mem _ ⟨bot_le, hp₀⟩
    · right
      have hp₁ : t ≤ p := by
        by_contra hn
        apply hp
        change γ p ∈ range (torusPathSubarc γ s t)
        rw [range_torusPathSubarc γ hst.le]
        exact mem_image_of_mem _ ⟨(lt_of_not_ge hp₀).le, (lt_of_not_ge hn).le⟩
      change γ p ∈ range (torusPathSubarc γ t 1)
      rw [range_torusPathSubarc γ ht.le]
      exact mem_image_of_mem _ ⟨hp₁, le_top⟩
  have hNonneg : 0 ≤ (K : ℝ) * δ := mul_nonneg K.coe_nonneg hδ.le
  have hLength : μ (S \ T) ≤ ENNReal.ofReal ((K : ℝ) * δ + (K : ℝ) * δ) := by
    have hL := hausdorffMeasure_range_torusPathSubarc_le x γ hx hγ hInj hs
    have hR := hausdorffMeasure_range_torusPathSubarc_le x γ hx hγ hInj ht
    rw [hLeftDist] at hL
    rw [hRightDist] at hR
    rw [ENNReal.ofReal_add hNonneg hNonneg]
    exact (measure_mono hMiss).trans ((measure_union_le _ _).trans (add_le_add hL hR))
  have hNear₂ : dist (A M) w ≤ (K : ℝ) * δ + (K : ℝ) * δ := by
    have h := dist_torusRectifiableCarrierClasses_le hTm hSm hTL hSL hMClass hw
    rw [symmDiff_comm T S, symmDiff_of_ge hTS, measureReal_def] at h
    exact h.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hLength).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg hNonneg hNonneg)))
  have hTriangle := dist_triangle (A U) (A M) w
  linarith only [hTriangle, hNear₁, hNear₂, hBudget, hε]

end MinMax.FlatTorus
