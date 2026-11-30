import MinMax.FlatTorus.QuotientDiscreteInterpolation
import MinMax.FlatTorus.QuotientFillingDescent

/-!
# Discrete interpolation between flat-close quotient fillings

Flat closeness selects an orientation for the second filling. The
invariant cell replacements then descend to quotient fillings, with
perimeter and jump bounds measured by their lifts.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- At a fixed quotient no-concentration scale, sufficiently flat-close
quotient classes admit a discrete interpolation through quotient indicators.
The mass and `L¹` bounds use the torus normalization. -/
theorem exists_quotientIndicatorSpliceChain_of_small_liftedFlatDist_bounded
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    let ν := torusOrbitArea G basis
    let L := liftTorusOrbitFilling (G := G) (basis := basis)
    ∃ η R : ℝ, 0 < η ∧ 0 < R ∧ R ≤ ε ∧
      ∀ (f g : IndicatorFilling ν) (U V : VectorMeasure (Torus basis) Plane)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (L f).val =
        vectorMeasureOneFormEval U ω.val) →
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (L g).val =
        vectorMeasureOneFormEval V ω.val) →
      (∀ x, U.variation (π ⁻¹' ball (π x) r) ≤ ENNReal.ofReal (ε / 4)) →
      (∀ x, V.variation (π ⁻¹' ball (π x) r) ≤ ENNReal.ofReal (ε / 4)) →
      quotientLiftedIndicatorFlatDist (IndicatorFilling.project ν f) (IndicatorFilling.project ν g) < η →
      ∃ g' : IndicatorFilling ν, IndicatorFilling.project ν g' = IndicatorFilling.project ν g ∧
        Relation.ReflTransGen (fun p q : IndicatorFilling ν =>
          torusAreaDensityPerimeter (L p).val ≤ ENNReal.ofReal
            (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
          torusAreaDensityPerimeter (L q).val ≤ ENNReal.ofReal
            (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
          torusAreaDensityPerimeter (densityParity ((L q).val - (L p).val)) ≤ ENNReal.ofReal ε ∧
          ‖(L p).val - (L f).val‖ < R ∧ ‖(L q).val - (L f).val‖ < R) f g' := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let π := torusOrbitProjection G basis
  let μ := latticeArea basis
  let ν := torusOrbitArea G basis
  let L := liftTorusOrbitFilling (G := G) (basis := basis)
  obtain ⟨R, hR, hRLe, hSplice⟩ := A.exists_invariantIndicatorSpliceChain_of_small_mismatch_bounded hr hε
  let K := max 1 (torusFillingPoincareConstant basis)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let d : ℝ := Nat.card G
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Nat.card_pos (α := G)
  refine ⟨R / (K * d), R, div_pos hR (mul_pos hK hd), hR, hRLe, ?_⟩
  intro f g U V hUf hVf hU hV hUBall hVBall hFlat
  have hNear : torusFillingDistance (L f) (L g) < R := by
    change torusFillingFlatCost (L f) (L g) / d < R / (K * d) at hFlat
    have hFlat' : torusFillingFlatCost (L f) (L g) < R / K := by
      rw [← div_div] at hFlat
      exact (div_lt_div_iff_of_pos_right hd).mp hFlat
    exact (torusFillingFlatCost_comparison (L f) (L g)).2.trans_lt
      ((mul_comm K _).trans_lt ((lt_div_iff₀ hK).mp hFlat'))
  let Inv (F : IndicatorFilling μ) := ∀ g : G, ∀ᵐ x ∂μ, F.val (g⁻¹ • x) = F.val x
  let E := A.quotientFillingHomeomorphInvariant
  let descend (F : IndicatorFilling μ) : IndicatorFilling ν := if h : Inv F then E.symm ⟨F, h⟩ else f
  have hLift (F : IndicatorFilling μ) (hF : Inv F) : L (descend F) = F := by
    rw [show descend F = E.symm ⟨F, hF⟩ from dite_eq_left hF]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨F, hF⟩)
  have hDesc (a : IndicatorFilling ν) : descend (L a) = a :=
    liftTorusOrbitFilling_injective (hLift _ fun k => A.ae_affineInvariant_liftTorusOrbitFilling k a)
  let Admissible (p q : IndicatorFilling μ) : Prop :=
    torusAreaDensityPerimeter p.val ≤ ENNReal.ofReal (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
    torusAreaDensityPerimeter q.val ≤ ENNReal.ofReal (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
    torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ ENNReal.ofReal ε ∧
    ‖p.val - (L f).val‖ < R ∧ ‖q.val - (L f).val‖ < R
  have hDescChain (a : IndicatorFilling ν)
      (h : Relation.ReflTransGen (fun p q => Admissible p q ∧ Inv p ∧ Inv q) (L f) (L a)) :
      Relation.ReflTransGen (fun p q => Admissible (L p) (L q)) f a := by
    have hMap := Relation.ReflTransGen.lift descend (r := fun p q => Admissible p q ∧ Inv p ∧ Inv q)
      (p := fun p q => Admissible (L p) (L q)) (fun p q ⟨hStep, hp, hq⟩ => by
        change Admissible (L (descend p)) (L (descend q))
        rwa [hLift p hp, hLift q hq]) _ _ h
    change Relation.ReflTransGen (fun p q => Admissible (L p) (L q)) (descend (L f)) (descend (L a)) at hMap
    rwa [hDesc, hDesc] at hMap
  have hInt (a : IndicatorFilling μ) (h : ‖(L f).val - a.val‖ < R) :
      (∫ x, |a.val x - (L f).val x| ∂μ) < R := by
    have hAe : (fun x => ‖(a.val - (L f).val) x‖) =ᵐ[μ] fun x => |a.val x - (L f).val x| :=
      (Lp.coeFn_sub a.val (L f).val).mono fun x hx => by
        change ‖(a.val - (L f).val) x‖ = |a.val x - (L f).val x|
        rw [hx, Pi.sub_apply, Real.norm_eq_abs]
    have hNorm := (L1.norm_eq_integral_norm (a.val - (L f).val)).trans (integral_congr_ae hAe)
    rwa [← hNorm, norm_sub_rev]
  have hInv (a : IndicatorFilling ν) : Inv (L a) :=
    fun k => A.ae_affineInvariant_liftTorusOrbitFilling k a
  rcases min_lt_iff.mp hNear with h | h
  · refine ⟨g, rfl, hDescChain g ?_⟩
    simpa only [Admissible, and_assoc] using
      hSplice (L f) (L g) U V (hInv f) (hInv g) hU hV hUBall hVBall (hInt (L g) h)
  · let g' := IndicatorFilling.complement ν g
    have hg' : L g' = IndicatorFilling.complement μ (L g) := liftTorusOrbitFilling_complement g
    let _ : IsFiniteMeasure (-V).variation := by rw [VectorMeasure.variation_neg]; infer_instance
    have hV' (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property (L g').val =
        vectorMeasureOneFormEval (-V) ω.val := by
      rw [hg', areaDensityBoundary_complement, vectorMeasureOneFormEval_neg, hV ω]
    have hBall' (x : Torus basis) : (-V).variation (π ⁻¹' ball (π x) r) ≤ ENNReal.ofReal (ε / 4) := by
      rw [VectorMeasure.variation_neg]
      exact hVBall x
    refine ⟨g', (IndicatorFilling.project_eq_iff ν).mpr (Or.inr rfl), hDescChain g' ?_⟩
    have hClose : ‖(L f).val - (L g').val‖ < R := by rwa [hg']
    have hChain := hSplice (L f) (L g') U (-V) (hInv f) (hInv g') hU hV' hUBall hBall' (hInt (L g') hClose)
    simpa only [VectorMeasure.variation_neg, Admissible, and_assoc] using hChain

/-- The finite splice chain between close quotient classes. -/
theorem exists_quotientIndicatorSpliceChain_of_small_liftedFlatDist
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    let ν := torusOrbitArea G basis
    let L := liftTorusOrbitFilling (G := G) (basis := basis)
    ∃ η R : ℝ, 0 < η ∧ 0 < R ∧
      ∀ (f g : IndicatorFilling ν) (U V : VectorMeasure (Torus basis) Plane)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (L f).val =
        vectorMeasureOneFormEval U ω.val) →
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (L g).val =
        vectorMeasureOneFormEval V ω.val) →
      (∀ x, U.variation (π ⁻¹' ball (π x) r) ≤ ENNReal.ofReal (ε / 4)) →
      (∀ x, V.variation (π ⁻¹' ball (π x) r) ≤ ENNReal.ofReal (ε / 4)) →
      quotientLiftedIndicatorFlatDist (IndicatorFilling.project ν f) (IndicatorFilling.project ν g) < η →
      ∃ g' : IndicatorFilling ν, IndicatorFilling.project ν g' = IndicatorFilling.project ν g ∧
        Relation.ReflTransGen (fun p q : IndicatorFilling ν =>
          torusAreaDensityPerimeter (L p).val ≤ ENNReal.ofReal
            (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
          torusAreaDensityPerimeter (L q).val ≤ ENNReal.ofReal
            (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
          torusAreaDensityPerimeter (densityParity ((L q).val - (L p).val)) ≤ ENNReal.ofReal ε ∧
          ‖(L p).val - (L f).val‖ < R ∧ ‖(L q).val - (L f).val‖ < R) f g' := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨η, R, hη, hR, _, h⟩ := A.exists_quotientIndicatorSpliceChain_of_small_liftedFlatDist_bounded hr hε
  exact ⟨η, R, hη, hR, h⟩

end MinMax.FlatTorus.AffineTorusAction
