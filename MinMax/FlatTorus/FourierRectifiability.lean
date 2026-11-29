import MinMax.FlatTorus.FourierNoConcentration
import MinMax.FlatTorus.FourierPolynomial
import MinMax.VolumeSpectrum.LipschitzZeroSets
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Lipschitz curve covers of Fourier nodal sets on the flat torus

The stereographic chart transfers the countable Lipschitz cover of a
polynomial zero set to the torus. The complement of the chart is covered
by two closed lattice lines. The linear ball bound also gives domination
of the Fourier perimeter measures by one-dimensional Hausdorff measure.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal NNReal

private noncomputable def rationalCircleCoordinate (a : ℝ) : UnitAddCircle :=
  ((Real.arctan a / Real.pi : ℝ) : UnitAddCircle)

private theorem rationalCircleCoordinate_toCircle (a : ℝ) :
    (AddCircle.toCircle (rationalCircleCoordinate a) : ℂ) = rationalCirclePoint a := by
  let θ := Real.arctan a
  have hc : Real.cos θ ≠ 0 := (Real.cos_arctan_pos a).ne'
  have hs : a * Real.cos θ = Real.sin θ := by
    have h := Real.tan_arctan a
    rw [Real.tan_eq_sin_div_cos] at h
    exact ((div_eq_iff hc).mp h).symm
  have hplus : (Real.cos θ : ℂ) * (1 + (a : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.add_re]
    · simp [Complex.mul_re, Complex.mul_im, Complex.add_im, mul_comm]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      exact hs
  have hminus : (Real.cos θ : ℂ) * (1 - (a : ℂ) * Complex.I) =
      Complex.exp ((-θ : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.sub_re]
    · simp [Complex.mul_re, Complex.mul_im, Complex.sub_im, mul_comm]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      exact hs
  have hangle : 2 * Real.pi / 1 * (Real.arctan a / Real.pi) = 2 * θ := by
    dsimp [θ]
    field_simp [Real.pi_ne_zero]
  rw [rationalCircleCoordinate, AddCircle.toCircle_apply_mk, Circle.coe_exp, hangle]
  calc
    _ = Complex.exp ((θ : ℂ) * Complex.I) / Complex.exp ((-θ : ℝ) * Complex.I) := by
      rw [← Complex.exp_sub]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [← hplus, ← hminus, rationalCirclePoint, mul_div_mul_left]
      exact_mod_cast hc

private theorem lipschitzWith_arctan : LipschitzWith 1 Real.arctan := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (Real.hasDerivAt_arctan x).differentiableAt)
  intro x
  change ‖deriv Real.arctan x‖ ≤ 1
  rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg x])

private noncomputable def rationalChartLinear (basis : LatticeBasis) : (ℝ × ℝ) →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Real.pi⁻¹ • basis 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Real.pi⁻¹ • basis 1)

/-- The map from the real stereographic coordinates to the flat quotient. -/
private noncomputable def torusRationalChart (basis : LatticeBasis) (a : ℝ × ℝ) : Torus basis :=
  ((rationalChartLinear basis (Real.arctan a.1, Real.arctan a.2) : Plane) : Torus basis)

private theorem torusRationalChart_eq (basis : LatticeBasis) (a : ℝ × ℝ) :
    torusRationalChart basis a =
      latticeCoordinates basis (rationalCircleCoordinate a.1, rationalCircleCoordinate a.2) := by
  change ((rationalChartLinear basis (Real.arctan a.1, Real.arctan a.2) : Plane) : Torus basis) =
    latticeLine basis (latticeBasisVector basis 0) (rationalCircleCoordinate a.1) +
      latticeLine basis (latticeBasisVector basis 1) (rationalCircleCoordinate a.2)
  rw [rationalCircleCoordinate, rationalCircleCoordinate, latticeLine_coe, latticeLine_coe,
    ← QuotientAddGroup.mk_add]
  congr 1
  simp [rationalChartLinear, latticeBasisVector, smul_smul, div_eq_mul_inv]

private theorem exists_lipschitzWith_torusRationalChart (basis : LatticeBasis) :
    ∃ K : ℝ≥0, LipschitzWith K (torusRationalChart basis) := by
  let q := (lattice basis).toAddSubgroup.normedMk
  have hpair := (lipschitzWith_arctan.comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))).prodMk
    (lipschitzWith_arctan.comp (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)))
  exact ⟨_, q.lipschitz.comp ((rationalChartLinear basis).lipschitzWith.comp hpair)⟩

private theorem halfPeriod_toCircle :
    (AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) = -1 := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, ← Complex.exp_pi_mul_I]
  have h : 2 * Real.pi / 1 * (1 / 2 : ℝ) = Real.pi := by ring
  rw [h]

private theorem exists_lipschitzWith_translate_latticeLine (basis : LatticeBasis)
    (w : lattice basis) (x : Torus basis) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun a : ℝ => x + latticeLine basis w (a : UnitAddCircle)) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (w : Plane)
  let q := (lattice basis).toAddSubgroup.normedMk
  have htranslate : Isometry (fun y : Torus basis => x + y) := by
    apply Isometry.of_dist_eq
    intro y z
    simp only [dist_eq_norm, add_sub_add_left_eq_sub]
  simpa only [Function.comp_def, latticeLine_coe] using
    ⟨_, htranslate.lipschitzWith.comp (q.lipschitz.comp L.lipschitzWith)⟩

private noncomputable def exceptionalCurve (basis : LatticeBasis) (i : Fin 2) (a : ℝ) :
    Torus basis :=
  if i = 0 then latticeCoordinates basis (((1 / 2 : ℝ) : UnitAddCircle), (a : UnitAddCircle))
  else latticeCoordinates basis ((a : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle))

private theorem exists_lipschitzWith_exceptionalCurve (basis : LatticeBasis) (i : Fin 2) :
    ∃ K : ℝ≥0, LipschitzWith K (exceptionalCurve basis i) := by
  fin_cases i
  · exact exists_lipschitzWith_translate_latticeLine basis (latticeBasisVector basis 1)
      (latticeLine basis (latticeBasisVector basis 0) ((1 / 2 : ℝ) : UnitAddCircle))
  · obtain ⟨K, hK⟩ := exists_lipschitzWith_translate_latticeLine basis (latticeBasisVector basis 0)
      (latticeLine basis (latticeBasisVector basis 1) ((1 / 2 : ℝ) : UnitAddCircle))
    refine ⟨K, fun x y => ?_⟩
    change edist (latticeCoordinates basis (↑x, ↑(1 / 2 : ℝ)))
      (latticeCoordinates basis (↑y, ↑(1 / 2 : ℝ))) ≤ _
    simpa only [latticeCoordinates, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      add_comm (latticeLine basis (latticeBasisVector basis 1) _)] using hK x y

/-- The nodal set of a nonzero torus Fourier polynomial sits in countably
many Lipschitz images of subsets of the real line. -/
theorem LatticePolygon.fourierNodal_hasCountableLipschitzCurveCover
    {basis : LatticeBasis} (P : LatticePolygon basis) {f : Torus basis → ℂ}
    (hf : f ∈ P.fourierSpace) (hf₀ : f ≠ 0) :
    HasCountableLipschitzCurveCover {x | f x = 0} := by
  obtain ⟨p, hp, hpEq⟩ := P.exists_real_nodalPolynomial_on_rationalChart hf hf₀
  obtain ⟨J, hJ, s, K, φ, hLip, hcover⟩ := polynomial_zeroSet_hasCountableLipschitzCurveCover p hp
  obtain ⟨A, hA⟩ := exists_lipschitzWith_torusRationalChart basis
  choose B hB using exists_lipschitzWith_exceptionalCurve basis
  let _ : Countable J := hJ
  refine ⟨J ⊕ Fin 2, inferInstance, Sum.elim s (fun _ => univ), Sum.elim (fun j => A * K j) B,
    Sum.elim (fun j => torusRationalChart basis ∘ φ j) (exceptionalCurve basis), ?_, ?_⟩
  · intro j
    cases j with
    | inl j => exact hA.comp_lipschitzOnWith (hLip j)
    | inr i => exact (hB i).lipschitzOnWith
  intro x hx
  obtain ⟨⟨u, v⟩, rfl⟩ := latticeCoordinates_surjective basis x
  have hinj := AddCircle.injective_toCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
  by_cases hu : (AddCircle.toCircle u : ℂ) = -1
  · have hu' : u = ((1 / 2 : ℝ) : UnitAddCircle) :=
      hinj (Subtype.ext (hu.trans halfPeriod_toCircle.symm))
    refine mem_iUnion.mpr ⟨Sum.inr 0, (AddCircle.equivIco 1 0 v : ℝ), mem_univ _, ?_⟩
    simp [exceptionalCurve, AddCircle.coe_equivIco, hu']
  by_cases hv : (AddCircle.toCircle v : ℂ) = -1
  · have hv' : v = ((1 / 2 : ℝ) : UnitAddCircle) :=
      hinj (Subtype.ext (hv.trans halfPeriod_toCircle.symm))
    refine mem_iUnion.mpr ⟨Sum.inr 1, (AddCircle.equivIco 1 0 u : ℝ), mem_univ _, ?_⟩
    simp [exceptionalCurve, AddCircle.coe_equivIco, hv']
  obtain ⟨a, ha⟩ := exists_rationalCirclePoint (Circle.norm_coe _) hu
  obtain ⟨b, hb⟩ := exists_rationalCirclePoint (Circle.norm_coe _) hv
  have hau : rationalCircleCoordinate a = u :=
    hinj (Subtype.ext ((rationalCircleCoordinate_toCircle a).trans ha))
  have hbv : rationalCircleCoordinate b = v :=
    hinj (Subtype.ext ((rationalCircleCoordinate_toCircle b).trans hb))
  have hparam (i : Fin 2) :
      rationalCirclePoint (![a, b] i) = (AddCircle.toCircle (![u, v] i) : ℂ) := by
    fin_cases i
    · exact ha
    · exact hb
  have hab : (a, b) ∈ {z : ℝ × ℝ | MvPolynomial.eval ![z.1, z.2] p = 0} :=
    (hpEq ![a, b] ![u, v] hparam).mpr hx
  obtain ⟨j, r, hr, hrEq⟩ := mem_iUnion.mp (hcover hab)
  refine mem_iUnion.mpr ⟨Sum.inl j, r, hr, ?_⟩
  change torusRationalChart basis (φ j r) = _
  rw [hrEq, torusRationalChart_eq, hau, hbv]

/-- The countable curve cover applies to the real Fourier space of the fillings. -/
theorem LatticePolygon.fourierRealNodal_hasCountableLipschitzCurveCover
    {basis : LatticeBasis} (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (hf : f ≠ 0) :
    HasCountableLipschitzCurveCover {x | f.val x = 0} := by
  obtain ⟨g, hg⟩ := f.property
  have hnonzero : g.val.val ≠ 0 := by
    intro hz
    apply hf
    apply Subtype.ext
    rw [← hg]
    ext x
    simp [P.toContinuousReal_apply, hz]
  have hset : {x | f.val x = 0} = {x | g.val.val x = 0} := by
    ext x
    simp only [mem_ofPred_eq, ← hg, P.toContinuousReal_apply]
    refine ⟨fun h => Complex.ext ?_ ?_, fun h => by rw [h, Complex.zero_re]⟩
    · simpa only [Complex.zero_re] using h
    · simpa only [Complex.zero_im] using (P.mem_realFourierSpace_iff g.val).mp g.property x
  rw [hset]
  exact P.fourierNodal_hasCountableLipschitzCurveCover g.val.property hnonzero

/-- A multiple of one-dimensional Hausdorff measure dominates the perimeter
measure, with one constant for the entire frequency space. -/
theorem LatticePolygon.exists_fourierPerimeterMeasure_le_hausdorffMeasure
    {basis : LatticeBasis} (P : LatticePolygon basis) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : P.continuousRealFourierSpace,
      P.fourierPerimeterMeasure f ≤ ENNReal.ofReal C • (μH[1] : Measure (Torus basis)) := by
  obtain ⟨B, hB, hball⟩ := P.exists_fourierPerimeterMeasure_closedBall_le
  let C := B + 1
  have hC : 0 < C := by dsimp [C]; linarith
  have hCzero : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  have hCtop : ENNReal.ofReal C ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨C, hC, fun f => ?_⟩
  let μ := P.fourierPerimeterMeasure f
  have hscaled : (ENNReal.ofReal C)⁻¹ • μ ≤ μH[1] := by
    refine Measure.le_hausdorffMeasure 1 _ 1 (by simp) fun s hs => ?_
    rw [ENNReal.rpow_one, Measure.smul_apply, smul_eq_mul]
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have hfinite : Metric.ediam s ≠ ∞ := ne_top_of_le_ne_top (by simp) hs
    have hsubset : s ⊆ Metric.closedBall x (Metric.ediam s).toReal := by
      intro y hy
      apply Metric.mem_closedBall.mpr
      rw [dist_edist]
      exact ENNReal.toReal_mono hfinite (Metric.edist_le_ediam_of_mem hy hx)
    calc
      _ ≤ (ENNReal.ofReal C)⁻¹ * ENNReal.ofReal (B * (Metric.ediam s).toReal) :=
        mul_le_mul_right ((measure_mono hsubset).trans (hball f x ENNReal.toReal_nonneg)) _
      _ ≤ (ENNReal.ofReal C)⁻¹ * ENNReal.ofReal (C * (Metric.ediam s).toReal) := by
        gcongr
        dsimp [C]
        linarith
      _ = _ := by
        rw [ENNReal.ofReal_mul hC.le, ← mul_assoc, ENNReal.inv_mul_cancel hCzero hCtop,
          one_mul, ENNReal.ofReal_toReal hfinite]
  calc
    μ = ENNReal.ofReal C • ((ENNReal.ofReal C)⁻¹ • μ) := by
      rw [smul_smul, ENNReal.mul_inv_cancel hCzero hCtop, one_smul]
    _ ≤ _ := by
      intro s
      simpa only [Measure.smul_apply, smul_eq_mul] using
        mul_le_mul_right (hscaled s) (ENNReal.ofReal C)

/-- Fourier perimeter measure is absolutely continuous with respect to length. -/
theorem LatticePolygon.fourierPerimeterMeasure_absolutelyContinuous_hausdorffMeasure
    {basis : LatticeBasis} (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) :
    P.fourierPerimeterMeasure f ≪ (μH[1] : Measure (Torus basis)) := by
  obtain ⟨C, _, hC⟩ := P.exists_fourierPerimeterMeasure_le_hausdorffMeasure
  intro s hs
  apply le_antisymm _ bot_le
  calc
    _ ≤ (ENNReal.ofReal C • (μH[1] : Measure (Torus basis))) s := hC f s
    _ = 0 := by simp [Measure.smul_apply, hs]

end MinMax.FlatTorus
