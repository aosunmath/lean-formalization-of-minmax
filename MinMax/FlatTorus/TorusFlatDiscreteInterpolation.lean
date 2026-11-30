import MinMax.FlatTorus.TorusDiscreteInterpolation
import MinMax.FlatTorus.TorusParityFlatComparison

/-!
# Discrete interpolation from flat closeness

Flat-close complement classes have nearby oriented fillings. The
discrete construction applies to those choices and stays close to
the first filling.
-/

namespace MinMax.FlatTorus

open MeasureTheory Metric Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- At a fixed no-concentration scale, sufficiently flat-close indicator
classes can be joined by small perimeter jumps after choosing the
orientation of the second filling. -/
theorem exists_indicatorSpliceChain_of_small_flatCost {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ η R : ℝ, 0 < η ∧ 0 < R ∧
      ∀ (f g : IndicatorFilling (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
        vectorMeasureOneFormEval U ω.val) →
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
        vectorMeasureOneFormEval V ω.val) →
      (∀ x, U.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
      (∀ x, V.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
      torusFillingFlatCost f g < η →
      ∃ g' : IndicatorFilling (latticeArea basis),
        IndicatorFilling.project (latticeArea basis) g' = IndicatorFilling.project (latticeArea basis) g ∧
        Relation.ReflTransGen (fun p q : IndicatorFilling (latticeArea basis) =>
          torusAreaDensityPerimeter p.val ≤ ENNReal.ofReal
            (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
          torusAreaDensityPerimeter q.val ≤ ENNReal.ofReal
            (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
          torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ ENNReal.ofReal ε ∧
          ‖p.val - f.val‖ < R ∧ ‖q.val - f.val‖ < R) f g' := by
  obtain ⟨R, hR, hSplice⟩ := exists_indicatorSpliceChain_of_small_mismatch (basis := basis) hr hε
  let K := max 1 (torusFillingPoincareConstant basis)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R / K, R, div_pos hR hK, hR, ?_⟩
  intro f g U V hUf hVf hU hV hUBall hVBall hFlat
  have hNear : torusFillingDistance f g < R :=
    (torusFillingFlatCost_comparison f g).2.trans_lt
      ((mul_comm K (torusFillingFlatCost f g)).trans_lt ((lt_div_iff₀ hK).mp hFlat))
  have hInt (v : IndicatorFilling (latticeArea basis)) (h : ‖f.val - v.val‖ < R) :
      (∫ x, |v.val x - f.val x| ∂latticeArea basis) < R := by
    have hAe : (fun x => ‖(v.val - f.val) x‖) =ᵐ[latticeArea basis] fun x => |v.val x - f.val x| :=
      (Lp.coeFn_sub v.val f.val).mono fun x hx => by
        change ‖(v.val - f.val) x‖ = |v.val x - f.val x|
        rw [hx, Pi.sub_apply, Real.norm_eq_abs]
    have hNorm := (L1.norm_eq_integral_norm (v.val - f.val)).trans
      (integral_congr_ae hAe)
    rwa [← hNorm, norm_sub_rev]
  rcases min_lt_iff.mp hNear with h | h
  · exact ⟨g, rfl, hSplice f g U V hU hV hUBall hVBall (hInt g h)⟩
  · let g' := IndicatorFilling.complement (latticeArea basis) g
    let _ : IsFiniteMeasure (-V).variation := by rw [VectorMeasure.variation_neg]; infer_instance
    have hV' (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property g'.val =
        vectorMeasureOneFormEval (-V) ω.val := by
      rw [areaDensityBoundary_complement, vectorMeasureOneFormEval_neg, hV ω]
    have hBall' (x : Torus basis) : (-V).variation (ball x r) ≤ ENNReal.ofReal (ε / 4) := by
      rw [VectorMeasure.variation_neg]
      exact hVBall x
    refine ⟨g', (IndicatorFilling.project_eq_iff (latticeArea basis)).mpr (Or.inr rfl), ?_⟩
    have hChain := hSplice f g' U (-V) hU hV' hUBall hBall' (hInt g' h)
    simpa only [VectorMeasure.variation_neg] using hChain

end MinMax.FlatTorus
