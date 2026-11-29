import MinMax.FlatTorus.FourierPerimeterSupport
import MinMax.FlatTorus.FourierPolynomial
import MinMax.VolumeSpectrum.LipschitzZeroSets
import MinMax.VolumeSpectrum.SmoothPolynomialZeros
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

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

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

/-- Product stereographic coordinates on the torus determined by the lattice basis. -/
noncomputable def torusRationalChart (basis : LatticeBasis) (a : ℝ × ℝ) : Torus basis :=
  ((rationalChartLinear basis (Real.arctan a.1, Real.arctan a.2) : Plane) : Torus basis)

theorem torusRationalChart_eq (basis : LatticeBasis) (a : ℝ × ℝ) :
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

/-- In stereographic coordinates, a nonzero Fourier nodal set has local
regular `C¹` defining equations away from finitely many points. -/
theorem LatticePolygon.fourierNodal_regularEquation_rationalChart
    {basis : LatticeBasis} (P : LatticePolygon basis) {f : Torus basis → ℂ}
    (hf : f ∈ P.fourierSpace) (hf₀ : f ≠ 0) :
    ∃ bad : Set (ℝ × ℝ), bad.Finite ∧ ∀ x ∉ bad, f (torusRationalChart basis x) = 0 →
      ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F ∧ F x = 0 ∧
        (fderiv ℝ F x (1, 0) ≠ 0 ∨ fderiv ℝ F x (0, 1) ≠ 0) ∧
        ∀ᶠ y in 𝓝 x, f (torusRationalChart basis y) = 0 ↔ F y = 0 := by
  obtain ⟨p, hp, hpEq⟩ := P.exists_real_nodalPolynomial_on_rationalChart hf hf₀
  have heval (z : ℝ × ℝ) : MvPolynomial.eval ![z.1, z.2] p = 0 ↔
      f (torusRationalChart basis z) = 0 := by
    rw [torusRationalChart_eq]
    apply hpEq ![z.1, z.2] ![rationalCircleCoordinate z.1, rationalCircleCoordinate z.2]
    intro i
    fin_cases i
    · exact (rationalCircleCoordinate_toCircle z.1).symm
    · exact (rationalCircleCoordinate_toCircle z.2).symm
  obtain ⟨bad, hbad, hlocal⟩ := exists_regularEquation_off_finite_mvPolynomialZeros p hp
  refine ⟨bad, hbad, fun x hx hz => ?_⟩
  obtain ⟨F, hF, hF₀, hderiv, hnear⟩ := hlocal x hx ((heval x).mpr hz)
  exact ⟨F, hF, hF₀, hderiv, hnear.mono fun y hy => (heval y).symm.trans hy⟩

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

private theorem sigmaFinite_hausdorffMeasure_restrict_of_curveCover
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {s : Set Y}
    (hs : MeasurableSet s) (hcover : HasCountableLipschitzCurveCover s) :
    SigmaFinite ((μH[1] : Measure Y).restrict s) := by
  obtain ⟨J, hJ, domain, K, curve, hLip, hsub⟩ := hcover
  let _ : Countable J := hJ
  let t : J × ℕ → Set Y := fun (j, n) => curve j '' (domain j ∩ Icc (-(n : ℝ)) (n : ℝ))
  refine Measure.sigmaFinite_of_countable (S := insert sᶜ (range t))
    ((countable_range t).insert _) ?_ ?_
  · rintro a (rfl | ⟨⟨j, n⟩, rfl⟩)
    · rw [Measure.restrict_apply (hs.compl), compl_inter_self, measure_empty]
      exact ENNReal.zero_lt_top
    refine (Measure.restrict_le_self (μ := (μH[1] : Measure Y)) (s := s) (t (j, n))).trans_lt ?_
    refine ((hLip j).mono inter_subset_left |>.hausdorffMeasure_image_le (d := 1)
      zero_le_one).trans_lt ?_
    rw [ENNReal.rpow_one, hausdorffMeasure_real]
    refine (mul_le_mul_right (measure_mono inter_subset_right) _).trans_lt ?_
    rw [Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨j, r, hdom, hr⟩ := mem_iUnion.mp (hsub hx)
      obtain ⟨n, hn⟩ := exists_nat_ge |r|
      have hinterval : r ∈ Icc (-(n : ℝ)) (n : ℝ) := abs_le.mp hn
      exact mem_sUnion.mpr ⟨t (j, n), mem_insert_of_mem _ ⟨(j, n), rfl⟩,
        r, ⟨hdom, hinterval⟩, hr⟩
    · exact mem_sUnion.mpr ⟨sᶜ, mem_insert _ _, hx⟩

/-- Hausdorff measure restricted to the Fourier nodal set is sigma finite. -/
theorem LatticePolygon.sigmaFinite_fourierNodal_hausdorffMeasure
    {basis : LatticeBasis} (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (hf : f ≠ 0) :
    SigmaFinite ((μH[1] : Measure (Torus basis)).restrict {x | f.val x = 0}) :=
  sigmaFinite_hausdorffMeasure_restrict_of_curveCover
    (measurableSet_eq_fun f.val.continuous.measurable measurable_const)
    (P.fourierRealNodal_hasCountableLipschitzCurveCover f hf)

/-- The Fourier perimeter admits a density with respect to length on the nodal set. -/
theorem LatticePolygon.exists_fourierPerimeterMeasure_nodal_density
    {basis : LatticeBasis} (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (hf : f ≠ 0) :
    ∃ ρ : Torus basis → ℝ≥0∞, Measurable ρ ∧
      P.fourierPerimeterMeasure f =
        ((μH[1] : Measure (Torus basis)).restrict {x | f.val x = 0}).withDensity ρ := by
  let s : Set (Torus basis) := {x | f.val x = 0}
  let μ := P.fourierPerimeterMeasure f
  let ν : Measure (Torus basis) := (μH[1] : Measure (Torus basis)).restrict s
  let _ : SigmaFinite ν := P.sigmaFinite_fourierNodal_hausdorffMeasure f hf
  have hμ : μ.restrict s = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (P.fourierPerimeterMeasure_nodal_compl f))
  have hν : μ ≪ ν := by
    rw [← hμ]
    exact (P.fourierPerimeterMeasure_absolutelyContinuous_hausdorffMeasure f).restrict s
  exact ⟨μ.rnDeriv ν, Measure.measurable_rnDeriv _ _, (Measure.withDensity_rnDeriv_eq _ _ hν).symm⟩

/-- The distributional gradient admits an integrable plane-valued density
with respect to length on the nodal set. -/
theorem LatticePolygon.exists_fourierGradientMeasure_nodal_density
    {basis : LatticeBasis} (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (hf : f ≠ 0) :
    ∃ V : Torus basis → Plane,
      Integrable V ((μH[1] : Measure (Torus basis)).restrict {x | f.val x = 0}) ∧
        P.fourierGradientMeasure f =
          ((μH[1] : Measure (Torus basis)).restrict {x | f.val x = 0}).withDensityᵥ V := by
  let ν : Measure (Torus basis) := (μH[1] : Measure (Torus basis)).restrict {x | f.val x = 0}
  obtain ⟨ρ, hρ, hμ⟩ := P.exists_fourierPerimeterMeasure_nodal_density f hf
  obtain ⟨N, hN, hnorm, hgrad⟩ := P.exists_fourierGradientMeasure_eq_withDensity_perimeter f
  have hNint : Integrable N (P.fourierPerimeterMeasure f) := by
    apply (integrable_const (1 : ℝ)).mono' hN.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => (hnorm x).le
  have hfinite : (∫⁻ x, ρ x ∂ν) ≠ ∞ := by
    rw [← Measure.restrict_univ (μ := ν), ← withDensity_apply _ MeasurableSet.univ, ← hμ]
    exact measure_ne_top _ _
  have htop : ∀ᵐ x ∂ν, ρ x < ∞ := ae_lt_top' hρ.aemeasurable hfinite
  have hV := (integrable_withDensity_iff_integrable_smul₀' hρ.aemeasurable htop).mp (hμ ▸ hNint)
  refine ⟨fun x => (ρ x).toReal • N x, hV, ?_⟩
  rw [withDensityᵥ_smul_eq_withDensityᵥ_withDensity' hρ.aemeasurable htop hV, ← hμ]
  exact hgrad

end MinMax.FlatTorus
